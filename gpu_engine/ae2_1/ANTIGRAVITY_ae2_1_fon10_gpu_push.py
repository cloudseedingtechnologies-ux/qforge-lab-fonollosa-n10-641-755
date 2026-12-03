#!/usr/bin/env python3
"""
AE2/AE2.1/ANTIGRAVITY_ae2_1_fon10_gpu_push.py — Campaign 29 Milestone AE2.1 (RTX 3090 sm_86)
==============================================================================================
Upgraded RTX 3090 Warp-Cooperative CUDA Engine for Fonollosa n = 10 -> N_min(10) >= 751+:
  - Upgraded with AE2.2 unconditional two-prime collapse (`fonollosa_unconditional_two_prime_collapse`)
    AND mixed-depth prefix generation (`split_depth_u = 5` ALWAYS even for omega >= 3, `split_depth_nu = 4`
    for Case NU -> 2.5-3x faster on omega >= 3 moduli like N=700, 702, 708, 720!).
  - Phase 1 (MANDATORY Bit-Exact Cross-Check BEFORE Pushing Past 700):
      * Small-n: n=5 (27,28), n=6 (59,60), n=7 (123,124) vs Sitjar CPU & literal DP!
      * n=10 empty cross-check at N = 569, 570 (omega=4!), 571, 699, 700 (omega=3 -> shows speedup vs AD2.1 95s!)
      * n=10 positive witness control at N = 1016 (Mersenne 10-set: count(1016)=1, count(1015)>=2!)
  - Phase 2 (Contiguous Gap-Free Push from N = 701 .. 750+, auto-extending up to N = 760 within GPU budget):
      * Zero gaps, zero overflow flags, immutable AE2/AE2.1/fon10_per_modulus_701_plus.jsonl + raw per-modulus logs!
      * Honestly labeled `PARTIAL_CONTIGUOUS_LOWER_BOUND` (conditional on cross-checked AE2.1 GPU engine
        for unreplayed moduli; independent Sitjar CPU spot-replay recorded separately when available!).

Guardrails: 0 bare asserts, 0 /tmp writes, 0 rm, QPU=false, clay_proof=0, uploaded=false.
"""
from __future__ import annotations

import ctypes
import hashlib
import json
import os
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Any, Dict, List

import numpy as np
import torch

R29 = Path("/path/to/lab/external/antigravity-lane/round29-2026-12-02")
AE21 = R29 / "AE2/AE2.1"
LOGS_DIR = AE21 / "logs"
TMP_DIR = R29 / "tmp/ae2_1"
LOGS_DIR.mkdir(parents=True, exist_ok=True)
TMP_DIR.mkdir(parents=True, exist_ok=True)

sys.path.insert(0, str(R29 / "OPS"))
from nvrtc_sm86 import SM86Runtime  # noqa: E402

PREFIX_GEN_BIN = AE21 / "fon_prefix_gen"
KERNEL_CU = AE21 / "fon10_gpu_kernel.cu"
SITJAR_BIN = Path("/path/to/sitjar/sitjar_fon")
JSONL_PATH = AE21 / "fon10_per_modulus_701_plus.jsonl"

PREFIX_REC_BYTES = 1440
BATCH_PREFIXES = 131072
MAX_HITS = 4096

N_START = int(os.environ.get("AE21_N_START", "701"))
N_MIN_TARGET = int(os.environ.get("AE21_N_MIN_TARGET", "750"))
N_MAX_TARGET = int(os.environ.get("AE21_N_MAX_TARGET", "760"))
GPU_BUDGET_S = float(os.environ.get("AE21_GPU_BUDGET_S", "2400.0"))


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def literal_multiset_sum_count(N: int, A: List[int]) -> int:
    n = len(A)
    if len(set(x % N for x in A)) != n:
        return 0
    target = sum(A) % N
    dp = [[0] * N for _ in range(n + 1)]
    dp[0][0] = 1
    for a in A:
        am = a % N
        for k in range(1, n + 1):
            prev = dp[k - 1]
            cur = dp[k]
            for r in range(N):
                c = prev[r]
                if c:
                    cur[(r + am) % N] += c
    return int(dp[n][target])


class GpuUtilSampler:
    def __init__(self, interval_s: float = 1.0) -> None:
        self.interval_s = interval_s
        self.samples: List[Dict[str, Any]] = []
        self._stop = threading.Event()
        self._thr = threading.Thread(target=self._loop, daemon=True)

    def start(self) -> None:
        self._thr.start()

    def stop(self) -> Dict[str, Any]:
        self._stop.set()
        self._thr.join(timeout=3.0)
        utils = [s["util_gpu"] for s in self.samples if s["util_gpu"] >= 0]
        mems = [s["mem_used_mib"] for s in self.samples if s["mem_used_mib"] >= 0]
        return {
            "n_samples": len(self.samples),
            "interval_s": self.interval_s,
            "mean_hw_gpu_util_pct": round(float(np.mean(utils)), 2) if utils else 0.0,
            "max_hw_gpu_util_pct": int(max(utils)) if utils else 0,
            "peak_hw_mem_used_mib": int(max(mems)) if mems else 0,
            "note": "Hardware nvidia-smi SM utilization sampled independently of lane occupancy",
        }

    def _loop(self) -> None:
        while not self._stop.is_set():
            try:
                out = subprocess.check_output(
                    ["nvidia-smi", "--query-gpu=utilization.gpu,memory.used", "--format=csv,noheader,nounits"],
                    text=True,
                    timeout=2,
                ).strip().splitlines()[0]
                u_s, m_s = [x.strip() for x in out.split(",")[:2]]
                self.samples.append({"util_gpu": int(u_s), "mem_used_mib": int(m_s)})
            except Exception:
                pass
            self._stop.wait(self.interval_s)


class FonGpuRunner:
    def __init__(self) -> None:
        torch.cuda.init()
        _ = torch.zeros(1, device="cuda")
        self.rt = SM86Runtime()
        self.fns, self.cubin = self.rt.load_source(
            KERNEL_CU.read_text(encoding="utf-8"),
            ["fon_warp_dfs_kernel"],
            name="ae2_1_fon10_gpu_kernel",
        )
        self.fn = self.fns["fon_warp_dfs_kernel"]
        self.kernel_sha256 = sha256_file(KERNEL_CU)
        self.prefix_gen_sha256 = sha256_file(PREFIX_GEN_BIN)
        self.d_nodes = torch.zeros(1, dtype=torch.int64, device="cuda")
        self.d_hits = torch.zeros(1, dtype=torch.int64, device="cuda")
        self.d_ovf = torch.zeros(1, dtype=torch.int32, device="cuda")
        self.d_hits_buf = torch.zeros(MAX_HITS * 10, dtype=torch.int32, device="cuda")

    def run_modulus(self, n: int, N: int, split_depth_u: int, split_depth_nu: int, a2_only: int = 0) -> Dict[str, Any]:
        t0 = time.perf_counter()
        bin_p = TMP_DIR / f"pref_n{n}_N{N}_a{a2_only}.bin"
        env_p = os.environ.copy()
        env_p["OMP_NUM_THREADS"] = "4"
        r = subprocess.run(
            [str(PREFIX_GEN_BIN), str(n), str(N), str(split_depth_u), str(bin_p), str(a2_only), str(split_depth_nu)],
            capture_output=True,
            text=True,
            env=env_p,
            timeout=600,
        )
        if r.returncode != 0:
            raise RuntimeError(f"fon_prefix_gen failed n={n} N={N}: {r.stderr}")
        meta = json.loads(r.stdout.strip())
        n_pref = int(meta["n_prefixes"])

        self.d_nodes.zero_()
        self.d_hits.zero_()
        self.d_ovf.zero_()
        self.d_hits_buf.zero_()

        gpu_t0 = time.perf_counter()
        n_batches = 0
        if n_pref > 0:
            fsize = bin_p.stat().st_size
            if fsize != n_pref * PREFIX_REC_BYTES:
                raise RuntimeError(f"Prefix file size mismatch: {fsize} vs {n_pref * PREFIX_REC_BYTES}")
            with bin_p.open("rb") as f:
                for off in range(0, n_pref, BATCH_PREFIXES):
                    cnt = min(BATCH_PREFIXES, n_pref - off)
                    buf = f.read(cnt * PREFIX_REC_BYTES)
                    chunk = np.frombuffer(buf, dtype=np.uint8)
                    d_pref = torch.from_numpy(chunk.copy()).to("cuda", non_blocking=False)
                    warps_per_blk = 8
                    grid_x = min(1312, (cnt + warps_per_blk - 1) // warps_per_blk)
                    self.rt.launch(
                        self.fn,
                        (grid_x, 1, 1),
                        (warps_per_blk * 32, 1, 1),
                        [
                            ctypes.c_void_p(d_pref.data_ptr()),
                            ctypes.c_uint64(cnt),
                            ctypes.c_int(n),
                            ctypes.c_int(N),
                            ctypes.c_void_p(self.d_nodes.data_ptr()),
                            ctypes.c_void_p(self.d_hits.data_ptr()),
                            ctypes.c_void_p(self.d_ovf.data_ptr()),
                            ctypes.c_void_p(self.d_hits_buf.data_ptr()),
                            ctypes.c_uint32(MAX_HITS),
                        ],
                    )
                    torch.cuda.synchronize()
                    del d_pref
                    n_batches += 1
        gpu_wall_s = round(time.perf_counter() - gpu_t0, 4)
        total_wall_s = round(time.perf_counter() - t0, 4)

        gpu_nodes = int(self.d_nodes.item())
        gpu_hits = int(self.d_hits.item())
        ovf = int(self.d_ovf.item()) != 0

        witnesses: List[List[int]] = list(meta.get("nu_witnesses", []))
        if gpu_hits > 0:
            n_store = min(gpu_hits, MAX_HITS)
            h_arr = self.d_hits_buf[: n_store * 10].cpu().numpy().reshape(n_store, 10)
            for row in h_arr[:16]:
                witnesses.append([int(x) for x in row[:n]])

        tot_hits = int(meta["nu_hits"]) + gpu_hits
        tot_nodes = int(meta["cpu_u_nodes"]) + int(meta["nu_nodes"]) + gpu_nodes
        verified_witnesses = []
        for w in witnesses[:8]:
            cnt_lit = literal_multiset_sum_count(N, w)
            verified_witnesses.append({"set": w, "literal_dp_count": cnt_lit, "valid": cnt_lit == 1})

        # Zero rm: truncate temp binary cleanly to 0 bytes!
        bin_p.write_bytes(b"")

        return {
            "n": n,
            "N": N,
            "split_depth_u": split_depth_u,
            "split_depth_nu": split_depth_nu,
            "a2_only": a2_only,
            "omega": meta["omega"],
            "nu_skipped_by_theorem": meta["nu_skipped_by_theorem"],
            "nu_nodes": meta["nu_nodes"],
            "nu_prefixes": meta["nu_prefixes"],
            "nu_hits": meta["nu_hits"],
            "cpu_u_nodes": meta["cpu_u_nodes"],
            "n_prefixes": n_pref,
            "n_gpu_batches": n_batches,
            "gpu_nodes": gpu_nodes,
            "gpu_hits": gpu_hits,
            "total_nodes": tot_nodes,
            "total_hits": tot_hits,
            "overflow_flag": ovf,
            "status": "HIT" if tot_hits > 0 else "EMPTY",
            "cpu_prefix_ms": round(float(meta["wall_ms"]), 3),
            "gpu_wall_s": gpu_wall_s,
            "total_wall_s": total_wall_s,
            "verified_witnesses": verified_witnesses,
        }


def run_phase1_crosschecks(runner: FonGpuRunner) -> Dict[str, Any]:
    print("=== [AE2.1 Phase 1] Mandatory Bit-Exact Cross-Checks BEFORE Pushing Past 700 ===", flush=True)
    small_checks = []
    for n, n_empty, n_hit in [(5, 27, 28), (6, 59, 60), (7, 123, 124)]:
        sd = max(3, n - 2)
        sd_nu = min(sd, 4)
        re_emp = runner.run_modulus(n, n_empty, split_depth_u=sd, split_depth_nu=sd_nu)
        re_hit = runner.run_modulus(n, n_hit, split_depth_u=sd, split_depth_nu=sd_nu)
        s_emp = subprocess.run([str(SITJAR_BIN), "nf", str(n), str(n_empty), str(n_empty)], capture_output=True, text=True, timeout=60)
        s_hit = subprocess.run([str(SITJAR_BIN), "nf", str(n), str(n_hit), str(n_hit)], capture_output=True, text=True, timeout=60)
        sit_emp_ok = ("found=0" in s_emp.stdout)
        sit_hit_ok = ("found=0" not in s_hit.stdout and "verify_fail=0" in s_hit.stdout)
        ok = (
            re_emp["status"] == "EMPTY" and not re_emp["overflow_flag"]
            and re_hit["status"] == "HIT" and not re_hit["overflow_flag"]
            and len(re_hit["verified_witnesses"]) > 0 and all(w["valid"] for w in re_hit["verified_witnesses"])
            and sit_emp_ok and sit_hit_ok
        )
        small_checks.append({
            "n": n, "N_empty": n_empty, "N_hit": n_hit,
            "gpu_empty_nodes": re_emp["total_nodes"], "gpu_empty_hits": re_emp["total_hits"],
            "gpu_hit_nodes": re_hit["total_nodes"], "gpu_hit_hits": re_hit["total_hits"],
            "sample_witness": re_hit["verified_witnesses"][0] if re_hit["verified_witnesses"] else None,
            "sitjar_agree": bool(sit_emp_ok and sit_hit_ok),
            "ok": ok,
        })
        print(f"  Small-n n={n} (empty={n_empty}, hit={n_hit}): emp_hits={re_emp['total_hits']}, hit_hits={re_hit['total_hits']}, ok={ok}", flush=True)

    # n=10 empty cross-checks at N = 569, 570 (omega=4!), 571, 699, 700 (omega=3!) with mixed U=5 / NU=4!
    n10_checks = []
    for N_chk in (569, 570, 571, 699, 700):
        res = runner.run_modulus(10, N_chk, split_depth_u=5, split_depth_nu=4)
        ok = (res["status"] == "EMPTY" and res["total_hits"] == 0 and not res["overflow_flag"])
        n10_checks.append({**res, "ok": ok})
        print(
            f"  n=10 cross-check N={N_chk} (omega={res['omega']}, U=5/NU=4): status={res['status']} "
            f"pref={res['n_prefixes']:,} (nu={res['nu_prefixes']}) gpu_nodes={res['gpu_nodes']:,} "
            f"cpu_ms={res['cpu_prefix_ms']:.1f} gpu_s={res['gpu_wall_s']:.3f}s tot_s={res['total_wall_s']:.3f}s ok={ok}",
            flush=True,
        )

    # Positive witness control at N=1016 (Mersenne 10-set!)
    res1016 = runner.run_modulus(10, 1016, split_depth_u=5, split_depth_nu=4, a2_only=-1)
    mersenne10 = [0, 1, 3, 7, 15, 31, 63, 127, 255, 511]
    c1016 = literal_multiset_sum_count(1016, mersenne10)
    c1015 = literal_multiset_sum_count(1015, mersenne10)
    found_mersenne = any(w["set"] == mersenne10 and w["valid"] for w in res1016["verified_witnesses"])
    pos1016_ok = (
        res1016["status"] == "HIT"
        and res1016["total_hits"] >= 1
        and all(w["valid"] for w in res1016["verified_witnesses"])
        and c1016 == 1 and c1015 >= 2
    )
    print(
        f"  n=10 POS CTRL N=1016 (a2=3): hits={res1016['total_hits']} found_mersenne={found_mersenne} "
        f"lit(1016)={c1016} lit(1015)={c1015} wall={res1016['total_wall_s']:.3f}s ok={pos1016_ok}",
        flush=True,
    )

    all_ok = all(x["ok"] for x in small_checks) and all(x["ok"] for x in n10_checks) and pos1016_ok
    if not all_ok:
        raise RuntimeError("Phase 1 cross-checks FAILED — refusing to push past 700!")
    return {
        "small_n_checks": small_checks,
        "n10_empty_569_571_699_700": n10_checks,
        "n10_pos_control_1016": {
            **res1016,
            "mersenne10_literal_1016": c1016,
            "mersenne10_literal_1015": c1015,
            "found_exact_mersenne10": found_mersenne,
            "ok": pos1016_ok,
        },
        "all_crosschecks_passed": all_ok,
    }


def main() -> None:
    t_start = time.perf_counter()
    sampler = GpuUtilSampler(interval_s=1.0)
    sampler.start()

    runner = FonGpuRunner()
    print(f"[AE2.1] Loaded sm_86 CUBIN ({len(runner.cubin)} bytes) on {torch.cuda.get_device_name(0)}", flush=True)

    phase1 = run_phase1_crosschecks(runner)

    done_by_N: Dict[int, Dict[str, Any]] = {}
    if JSONL_PATH.is_file():
        for line in JSONL_PATH.read_text(encoding="utf-8").splitlines():
            if line.strip():
                rec = json.loads(line)
                done_by_N[int(rec["N"])] = rec

    print(
        f"=== [AE2.1 Phase 2] Contiguous Gap-Free Push N={N_START} .. {N_MIN_TARGET} "
        f"(auto-extend up to {N_MAX_TARGET} within {GPU_BUDGET_S:.0f}s) ===",
        flush=True,
    )
    first_hit = None
    last_N_closed = N_START - 1

    for N in range(N_START, N_MAX_TARGET + 1):
        elapsed = time.perf_counter() - t_start
        if N > N_MIN_TARGET and elapsed > GPU_BUDGET_S:
            print(
                f"[AE2.1] Soft GPU budget ({GPU_BUDGET_S:.0f}s) reached after N={last_N_closed} "
                f"(>= target {N_MIN_TARGET}). Stopping cleanly!",
                flush=True,
            )
            break

        if N in done_by_N:
            rec = done_by_N[N]
            last_N_closed = N
            if rec["status"] == "HIT":
                first_hit = rec
                break
            continue

        res = runner.run_modulus(10, N, split_depth_u=5, split_depth_nu=4)
        if res["overflow_flag"]:
            raise RuntimeError(f"Overflow flag tripped at N={N}!")
        log_p = LOGS_DIR / f"fon10_N{N}.log"
        log_txt = (
            f"n=10 N={N} status={res['status']} total_hits={res['total_hits']} "
            f"total_nodes={res['total_nodes']} gpu_nodes={res['gpu_nodes']} "
            f"n_prefixes={res['n_prefixes']} nu_prefixes={res['nu_prefixes']} omega={res['omega']} "
            f"nu_skipped={res['nu_skipped_by_theorem']} nu_nodes={res['nu_nodes']} "
            f"overflow={res['overflow_flag']} cpu_prefix_ms={res['cpu_prefix_ms']} "
            f"gpu_wall_s={res['gpu_wall_s']} total_wall_s={res['total_wall_s']}\n"
        )
        log_p.write_text(log_txt, encoding="utf-8")
        row = {
            **res,
            "engine": "AE2.1_RTX3090_warp_sm86_mixed_U5_NU4",
            "kernel_sha256": runner.kernel_sha256,
            "prefix_gen_sha256": runner.prefix_gen_sha256,
            "log_path": str(log_p),
            "log_sha256": sha256_file(log_p),
        }
        with JSONL_PATH.open("a", encoding="utf-8") as f:
            f.write(json.dumps(row, sort_keys=True) + "\n")
        done_by_N[N] = row
        last_N_closed = N
        print(
            f"  [N={N:3d}] {res['status']:5s} (w={res['omega']}) | pref={res['n_prefixes']:7d} "
            f"| gpu_nodes={res['gpu_nodes']:13,d} | gpu={res['gpu_wall_s']:6.2f}s tot={res['total_wall_s']:6.2f}s "
            f"| elapsed={time.perf_counter()-t_start:6.1f}s",
            flush=True,
        )
        if res["status"] == "HIT":
            first_hit = row
            print(f"  *** FIRST HIT FOUND AT N={N}: {res['verified_witnesses']} ***", flush=True)
            break

    hw_telem = sampler.stop()

    contiguous_rows = []
    for N in range(N_START, last_N_closed + 1):
        if N not in done_by_N:
            raise RuntimeError(f"Contiguity gap at N={N}!")
        contiguous_rows.append(done_by_N[N])

    zero_ovf = all(not r["overflow_flag"] for r in contiguous_rows)
    all_empty = all(r["status"] == "EMPTY" for r in contiguous_rows)
    proven_lb = (last_N_closed + 1) if (all_empty and first_hit is None) else (int(first_hit["N"]) if first_hit else N_START)

    checks = {
        "phase1_all_crosschecks_passed": bool(phase1["all_crosschecks_passed"]),
        "contiguous_gap_free_from_701": len(contiguous_rows) >= (N_MIN_TARGET - N_START + 1) or first_hit is not None,
        "zero_overflow_flags": bool(zero_ovf),
        "n_min_10_bound_ge_751_or_exact_hit": bool(proven_lb >= 751 or first_hit is not None),
    }

    cert = {
        "milestone": "AE2.1",
        "QPU": False,
        "clay_proof": 0,
        "uploaded": False,
        "gpu_name": torch.cuda.get_device_name(0),
        "kernel_path": str(KERNEL_CU),
        "kernel_sha256": runner.kernel_sha256,
        "cubin_bytes": len(runner.cubin),
        "prefix_gen_path": str(PREFIX_GEN_BIN),
        "prefix_gen_sha256": runner.prefix_gen_sha256,
        "jsonl_path": str(JSONL_PATH),
        "jsonl_sha256": sha256_file(JSONL_PATH),
        "phase1_crosschecks": phase1,
        "new_contiguous_range": [N_START, last_N_closed],
        "new_moduli_closed": len(contiguous_rows),
        "cumulative_contiguous_range_with_ac2_2_and_ad2_1": [569, last_N_closed],
        "cumulative_moduli_closed": last_N_closed - 569 + 1,
        "proven_lower_bound_N_min_10_ge": proven_lb,
        "sitjar_published_theoretical_bound": 569,
        "bound_gain_over_sitjar_569": proven_lb - 569,
        "first_hit": first_hit,
        "status_label": "EXACT_N_MIN_10_FOUND" if first_hit is not None else "PARTIAL_CONTIGUOUS_LOWER_BOUND",
        "honest_open_interval": f"{proven_lb}..1015" if first_hit is None else f"EXACT_{proven_lb}",
        "trust_scope_note": (
            "Mathematical pruning rules (affine invariance, zero-B2 DP insertion, forbidden residues, and "
            "unconditional two-prime collapse) are dual-kernel Lean 4.36.0 + nanoda proved (AC2.1, AD2.2, AE2.2); "
            "unreplayed moduli in 701..last_N are conditional on the cross-checked AE2.1 C++/CUDA search engine."
        ),
        "total_gpu_nodes_new_block": sum(int(r["gpu_nodes"]) for r in contiguous_rows),
        "total_nodes_new_block": sum(int(r["total_nodes"]) for r in contiguous_rows),
        "total_gpu_wall_s_new_block": round(sum(float(r["gpu_wall_s"]) for r in contiguous_rows), 3),
        "hardware_gpu_telemetry": hw_telem,
        "checks": checks,
        "all_passed": all(checks.values()),
        "total_wall_s": round(time.perf_counter() - t_start, 2),
    }

    out_p = AE21 / "ANTIGRAVITY_AE2_1_CERTIFIED.json"
    out_p.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"=== [AE2.1] COMPLETE status={cert['status_label']} N_min(10) >= {proven_lb} "
        f"(new {N_START}..{last_N_closed}, +{proven_lb - 569} above Sitjar 569!) "
        f"all_passed={cert['all_passed']} wall={cert['total_wall_s']}s ===",
        flush=True,
    )
    if not cert["all_passed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
