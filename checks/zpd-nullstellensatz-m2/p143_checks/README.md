# P143 exact finite checks

Exact finite checks for the P143 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify the `q = 6` equality arithmetic, the odd depth-five ratio-fiber
thresholds, the fixed-tail two-cycle source range, the Plücker scalar-switch
pattern census, cube-support rigidity, the 396 run-feasible survivors, the
explicit four-cube higher long-lower grid, and the complete 216-declaration
axiom audit. They are finite evidence only. They do not prove
`TargetMinimalFourExclusion`, `PartitionLemma`, `paper_thm_source_statement`
or any other open source statement.

## Dependencies

Python 3 standard library, a C++17 compiler (`g++`) and `sha256sum`. No
third-party Python package is needed. The archived Lean file `p143_axioms.lean`
and the eleven canonical modules require Lean 4.37.0 and Mathlib v4.37.0 to
rebuild, but `run_checks.sh` only parses the exact audit output
`p143_axioms.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `q6_equality.py`: all 495 four-sets and 122,760 pairs with repetition, with
  105,435 meeting pairs, the 1,716 non-four complement cases and the three-fiber
  support threshold 24;
- `global_ratio_thresholds.py`: the odd depth-five ratio criterion for
  `N = 0..999` and `|F| = 2..16`, with first failures `64`, `48` and `43` for
  `|F| = 2, 3, 4`;
- `two_cycle_tail_source.py`: all 761,646 small parity and dimension cases of
  the source-range budget;
- `normalized_switch_probe.py`: 13,728 refined assignments and 4,576 distinct
  `A/B/C` patterns;
- `check_cube_support_rigidity.py`: 5,544 cubes and 4,158 support pairs;
- `run_survivor_check.cpp`: all 396 third-class survivor configurations, with
  no eliminated configuration;
- `long_cube_checks.py`: all 4,096 retained sets, with 972 detected sets (the
  five-pair covers), 32 minimal detected five-sets, support 32, and recursive
  privacy on all 972 covers;
- `p143_check_axioms.py`: the exact tally of `p143_axioms.audit.txt`:
  216 declarations, 194 with `[propext, Classical.choice, Quot.sound]`,
  3 with `[propext, Quot.sound]`, 5 with `[propext]` and 14 axiom-free,
  with no `sorryAx`.

The certificate data are `p143_axioms.lean` and `p143_axioms.audit.txt`, all
listed in `SHA256SUMS`. This check is a standalone archive and is not part of
the Lean library in `lean/`.
