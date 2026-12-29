# P144 exact finite checks

Exact finite checks for the P144 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify the three-cycle vertex-budget arithmetic, the six-code four-cube
template census, the three-cube triple-cover graph probes, and the complete
166-declaration axiom audit. They are finite evidence only. They do not prove
`TargetMinimalFourExclusion`, the `q = 6` tripartite exclusion,
`PartitionLemma`, `paper_thm_source_statement` or any other open source
statement.

## Dependencies

Python 3 standard library, a C++17 compiler (`g++`) and `sha256sum`. No
third-party Python package is needed. The archived Lean file
`p144_axioms.lean` and the thirteen canonical modules require Lean 4.37.0 and
Mathlib v4.37.0 to rebuild, but `run_checks.sh` only parses the exact audit
output `p144_axioms.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `three_cycle_budget.py`: 149,083 strong-budget cases and 19,965 three-odd
  cases, and 1,327 non-odd literal-range obstructions, first
  `(4, 4, 4, d=8, terminal=8)`;
- `four_cube_template_census.py`: all 13,327 valid six-code templates with
  histogram `{0: 5023, 1: 4992, 2: 2688, 4: 576, 8: 48}`;
- `three_cube_triple_cover_probe.cpp`: all 420 matchings and 12,259,940
  triples at `(q, t) = (4, 3)`, with 12,008,360 common-cover triples,
  252,420 pair-private failures, and 0 disconnected certainly-detected
  graphs;
- `three_cube_triple_cover_sample.cpp`: samples of 20,000 at `(5, 4)` and
  10,000 at `(6, 5)` with 0 graph failures;
- `p144_check_axioms.py`: the exact tally of `p144_axioms.audit.txt`: 166
  declarations, 156 with `[propext, Classical.choice, Quot.sound]`, 1 with
  `[propext, Quot.sound]` and 9 axiom-free, with no `sorryAx`.

The certificate data are `p144_axioms.lean` and `p144_axioms.audit.txt`, all
listed in `SHA256SUMS`. This check is a standalone archive and is not part of
the Lean library in `lean/`.
