# qforge-lab-fonollosa-n10-641-700

An **n = 10 Fonollosa-problem search ledger for N = 641..700** (computed on a GPU by an automated research lane), plus a **Lean 4 proof of Sitjar's cyclic lower bound** shape, with a separate audit's caveats.

## Fonollosa problem and credit
`A ⊆ Z/N`, `|A| = n` is *valid* if the all-ones multiset is the only size-`n` multiset supported on `A` with sum `sum(A)` (mod N). `N_min(n)` is the least modulus admitting a valid set. Conjecture (Fonollosa, arXiv:2607.08366): `N_min(n) = 2^n − 2^⌊log2 n⌋`. The exhaustive-search method, the engine and the bound `N_min(10) ≥ 569` (plus exact `N_min(8)=248`, `N_min(9)=504`) are due to **Sitjar** (aiXiv:2611.01450). This repo claims none of those. A companion repo (`qforge-lab-lean-fonollosa-bb`) holds the ledger for N = 569..640.

## Contents
| path | what | status |
|---|---|---|
| `data/fon10_641_700.csv`, `data/fon10_641_700_lane.jsonl`, `data/engine_logs/` | one row per modulus N = 641..700 (60 rows), each `EMPTY` (0 valid 10-sets found), no overflow flag, total 76,672,310,499,527 search nodes | **lane-computed; independently replayed for N = 641, 643, 647, 653, 659 only (5 of 60)** |
| `gpu_engine/` | the lane's CUDA kernel, C++ prefix generator, driver | lane code, **not reviewed line by line** |
| `lean/ANTIGRAVITY_AD2_2_SitjarCyclicBound.lean` | Lean 4.36 development of Sitjar's cyclic lower bound | see below |
| `tools/check_ledger.py`, `tests/` | consistency check (contiguity, log hashes, parsed log lines) with 4 planted-corruption controls | ours |

## Lean: what is proved
Namespace `AntigravityAD22Sitjar`, literal `ValidFonSet`. Axioms only `{propext, Classical.choice, Quot.sound}`, no `sorry`, Lean 4.36.0 + Mathlib `fc4f59e5`, accepted by the nanoda second kernel. Negative controls: a `+1` perturbation of the bound and a `sorry` replacement are rejected (`replay/neg_mut_*.out`).
Theorems: `inal_lower_bound_two_pow` (`2^(n-1) ≤ N`), `sitjar_cyclic_lower_bound` (`2^(n-1) + ⌈(2^(n-1)−1)/(n−1)⌉ ≤ N` for `n ≥ 3`), and the instances `n = 8, 9, 10` (`≥ 147, 288, 569`).
**Correction to the lane's summary:** the Lean bound is the `ceil` term only. Sitjar's full published bound is `2^(n−1) + max(2n−2, ⌈(2^(n−1)−1)/(n−1)⌉)`; for `n = 10` both give 569 but the `2n−2` branch is not formalised. Nothing in Lean formalises the search engines, so "Lean-certified N_min bounds" would be wrong: the ledger's correctness is **not** formally verified.

## The ledger and what follows from it
If the engine is correct and every row is right, no valid 10-set exists for any `N ≤ 700`, i.e. `N_min(10) ≥ 701` (using Sitjar's `≥ 569` and the C27 ledger 569..640). The Fonollosa value is 1016, so **701..1015 remains open**. Not a proof of the conjecture.

Caveats:
* The GPU engine is **not Sitjar's engine** and its node counts are not comparable with his (N = 641: 3.41e11 nodes vs 1.71e9 for Sitjar's binary, ~200x more).
* `check_ledger.py` checks self-consistency, not correctness.

## Independent replay (ours)
We ran Sitjar's published engine (binary sha256 `822a0ca1…`, mode `nf`, not redistributed) on **N = 641, 643, 647, 653, 659**: all `found=0 verify_fail=0` (EMPTY); nodes 1.71e9, 1.75e9, 1.83e9, 1.97e9, 2.12e9, 840-1040 s each on one core (`replay/sitjar_*.log`). This **agrees with the GPU ledger's EMPTY** for those five moduli, using a different search engine. The other 55 rows are unreplayed (about 15-20 min CPU each, ~17 CPU-hours total); the GPU kernel itself was not otherwise validated by us.
