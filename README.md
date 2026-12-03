# qforge-lab-fonollosa-n10-641-755

An **n = 10 Fonollosa-problem search ledger for N = 641..755** (115 moduli, computed on a GPU by an automated research lane over two campaigns), plus **Lean 4 proofs** of Sitjar's cyclic lower bound and of the two reduction lemmas the search relies on, plus a separate audit's independent replays and caveats.

## Fonollosa problem and credit
`A ⊆ Z/N`, `|A| = n` is *valid* if the all-ones multiset is the only size-`n` multiset supported on `A` with sum `sum(A)` (mod N). `N_min(n)` is the least modulus admitting a valid set. Conjecture (Fonollosa, arXiv:2607.08366): `N_min(n) = 2^n − 2^⌊log2 n⌋` (1016 for n = 10). The exhaustive-search method, the CPU engine and the bound `N_min(10) ≥ 569` (plus exact `N_min(8)=248`, `N_min(9)=504`) are due to **Sitjar** (aiXiv:2611.01450). This repo claims none of those. The companion repo `qforge-lab-lean-fonollosa-bb` holds the N = 569..640 ledger.

## Contents
| path | what | status |
|---|---|---|
| `data/fon10_641_755.csv` (+ `data/fon10_641_700_lane.jsonl`, `data/fon10_701_755_lane.jsonl`, `data/engine_logs/`) | one row per modulus N = 641..755, each `EMPTY` (0 valid 10-sets), no overflow flag; 191,186,350,446,473 search nodes in total | GPU-engine computed; **8 moduli independently replayed** (below) |
| `gpu_engine/` (C28) and `gpu_engine/ae2_1/` (C29) | the lane's CUDA kernel, C++ prefix generator, driver | lane code, not reviewed line by line |
| `lean/ANTIGRAVITY_AD2_2_SitjarCyclicBound.lean` | Sitjar's cyclic bound, ceil branch | see below |
| `lean/ANTIGRAVITY_AE2_2_FonollosaCompleteCollapse.lean` | arbitrary-coset descent; two-prime collapse for N = p^a q^b | see below |
| `tools/check_ledger.py`, `tests/` | consistency check (contiguity 641..755, log hashes, parsed log lines) with 4 planted-corruption controls | ours |

## Lean: what is proved (literal `ValidFonSet`, no extra hypotheses unless stated)
All files: Lean 4.36.0 + Mathlib `fc4f59e5`, axioms only `{propext, Classical.choice, Quot.sound}`, no `sorry`, accepted by the nanoda second kernel (non-vacuous exports).
* `SitjarCyclicBound` (7,541 decls): `2^(n-1) + ⌈(2^(n-1)−1)/(n−1)⌉ ≤ N` for `n ≥ 3`; instances n = 8, 9, 10 give 147, 288, 569. Only the ceil branch of Sitjar's `max(2n−2, ⌈…⌉)` is formalised (it dominates for n ≥ 8).
* `FonollosaCompleteCollapse` (4,895 decls):
  - `fonollosa_arbitrary_coset_descent`: if `p ∣ N`, `0 < p`, and all pairwise differences of a valid `n`-set `A ⊆ Z/N` are divisible by `p` (i.e. `A` lies in **any** single coset of `pZ/N`), then a valid `n`-set exists in `Z/(N/p)`.
  - `fonollosa_unconditional_two_prime_collapse`: for `N = p^a q^b` (`p, q` prime), `n ≥ 1`, a valid `A` with **no unit difference** yields a valid `n`-set in `Z/(N/p)` or `Z/(N/q)`. No divisibility hypothesis is assumed.
  These close the two gaps noted in our C27 review (zero-coset-only descent; assumed p-or-q divisibility). Our mutants (drop the coset hypothesis; drop the no-unit hypothesis) fail to compile.
* How they are used: both GPU runs skip the no-unit-difference branch (`nu_skipped_by_theorem = True`) exactly for the moduli with at most two distinct prime factors: 38 of 641..700 and 35 of 701..755 (we recomputed ω(N) for every row: 0 skips with ω ≥ 3, 0 omissions with ω ≤ 2). The 641..700 run used this skip before the collapse theorem was proved (C28); it is justified retroactively by the C29 Lean file. For those N the theorem sends any such valid set to a modulus ≤ 755/2 < 569, contradicting Sitjar's bound. The theorem is applied by hand-written engine logic; nothing formally connects the binary to the Lean statement.

## The ledger and what follows
If the GPU engine is correct, there is no valid 10-set for any N ≤ 755, so `N_min(10) ≥ 756` (using Sitjar's `≥ 569` and the companion 569..640 ledger). **756..1015 remains open.** Not a proof of Fonollosa's conjecture, and "proven lower bound" would be an overstatement: the claim is conditional on the engine for every unreplayed modulus.

## Independent replays (Sitjar's CPU engine, sha256 `822a0ca1…`, mode `nf`, not redistributed; a different search engine)
| N | who | result | Sitjar nodes | wall |
|---|---|---|---|---|
| 641, 643, 647, 653, 659 | us (C28 review) | found=0, verify_fail=0 | see `replay/sitjar_6*.log` | — |
| 701 | lane (C29) | found=0, verify_fail=0 | 3,412,177,784 | 931 s |
| 709 | lane (C29) | found=0, verify_fail=0 | 3,721,525,602 | 1048 s |
| 701 | us (C29 review) | found=0, verify_fail=0 (node and per-level counts identical to the lane's) | 3,412,177,784 | 1736 s |
| 729 | us (C29 review) | found=0, verify_fail=0 | 6,809,690,781 | 3121 s |
| 714 | us (C29 review) | **not completed** (stopped at our 67-min time cap; no result claimed) | — | — |

Logs: `replay/sitjar_6*.log` (C28) and `replay/c29/` (C29). All 641..755 moduli except 641, 643, 647, 653, 659, 701, 709, 729 rest on the GPU engine alone.
Node counts are not comparable between engines (the GPU engine counts about 200x more nodes).

## Re-checking
See `CHECKING.md`. MIT licensed. `PROVENANCE_SHA256.txt` lists original hashes of path-redacted files.
