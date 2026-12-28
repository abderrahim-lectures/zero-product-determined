# P131 pattern census and depth-three nonvacuity certificates

Exact finite certificates for the P131 Lean report on `zpd-nullstellensatz-m2` v3
(the report itself is not part of this repository). They are limitation and
nonvacuity certificates: they are not a proof of `PartitionLemma` or `thm:source`
and claim no counterexample to either.

## Dependencies

Python 3 (standard library only: `itertools`). No Lean, SymPy or third-party
packages are needed.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then:
- `p131_pattern_census.py` exhausts the 35 normalized one-block patterns with
  run cost seven, no odd gaps and split-two intersection with the alternating
  five-set; 102 ordered disjoint two-block pairs remain and 78 survive the
  cross-intersection bounds (every possible cross intersection has size two).
  This excludes a contradiction from run-cover and intersection arithmetic
  alone;
- `p111_middle_counterexample.py` verifies the 52-word `F_2` depth-three
  vector on `S_8` with twelve detected triples, 42 detected middle vertices
  and one middle component `[42]` (active graph 48 vertices). This shows the
  lower case is nonvacuous and connected on that example.

This check is a standalone archive and is not part of the Lean library in `lean/`.
