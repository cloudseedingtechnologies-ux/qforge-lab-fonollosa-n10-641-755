# Re-checking
1. Ledger consistency: `python3 tools/check_ledger.py` (exit 0) and `python3 -B -m unittest discover -s tests` (5 tests, 4 planted corruptions rejected).
2. Lean: Lean 4.36.0 + Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; `lake env lean lean/ANTIGRAVITY_AD2_2_SitjarCyclicBound.lean`. Expect warnings only; the last lines `#print axioms` list only `propext, Classical.choice, Quot.sound`. Second kernel (nanoda) accepted the export with fully-qualified declaration names (check the export is not vacuous).
3. Engine replay: needs Sitjar's `sitjar_fon` binary (not included): `sitjar_fon nf 10 N N` should print `found=0 verify_fail=0` for N in 641..700 if the ledger is right.
