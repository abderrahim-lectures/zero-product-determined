# P134 exact finite checks and certificates

Exact finite checks for the P134 Lean report on `zpd-nullstellensatz-m2` v3
(the report itself is not part of this repository). They verify the
transposition-distance formula and one finite row-space census. They are
finite evidence only; they are not a proof of `PartitionLemma`, of the general
row-space cut identity, or of `thm:source`, and they claim no counterexample
to any of them.

## Dependencies

Python 3 standard library only. No Lean, SymPy or third-party packages are
needed.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then:
- `p134_cycle_distance_s4_check.py` checks all 24 permutations of `S4`: the
  breadth-first minimum number of transpositions equals
  `support - card cycleType`;
- `p134_cycle_distance_s6_check.py` checks the same formula on all 24, 120 and
  720 permutations of `S4`, `S5` and `S6`;
- `p134_rowspace_census.py` reruns all 16,383 nontrivial cuts of the `F2`
  row-space cut census at `m = 6`, `d = 5`, `u = 4`, through
  `p104_nullstellensatz_checks.py`, and reports 0 failures. The script takes a
  few minutes and prints
  `m=6 d=5 u=4 cuts=16383 bad=0 total_max_sets=15 N=720` before
  `P134 ROWSPACE CENSUS OK`.

This check is a standalone archive and is not part of the Lean library in `lean/`.
