# P142 exact finite checks

Exact finite checks for the P142 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify the finite-field support thresholds, the two-fixed-label gadget,
the three-cube private-position alternative, the joined two-cycle evaluations,
the canonical target-four third-class strata, and the complete 213-declaration
axiom audit. They are finite evidence only; they do not prove
`TargetMinimalFourExclusion`, `PartitionLemma`, `paper_thm_source_statement` or
any other open source statement.

## Dependencies

Python 3 standard library and `sha256sum`. No third-party Python package or C++
compiler is needed. The archived Lean files `p142_axioms.lean` and the eight
canonical modules require Lean 4.37.0 and Mathlib v4.37.0 to rebuild, but
`run_checks.sh` only parses the exact audit output `p142_axioms.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p142_check_thresholds.py`: the integer counting condition for `N=0..64` and
  `q=2..16`, including the first failing boundaries `N=32/q=2`, `N=24/q=3`
  and `N=22/q=4`;
- `p142_check_fixed_tail.py`: the exact finite checks for the two-fixed-label
  gadget over `F2` and `F3` for `k=0,d=3` and `k=1,d=4`, including endpoint
  distances `k+2`;
- `p142_check_three_cube_private.py`: 1001 domino triples and, at `q=4`, all
  295240 cube triples (280840 with pairwise-distinct cubes) with 120 explicit
  cube-support families;
- `p142_check_two_cycle.py`: all 720 words at `(3,3,5)`, the nine aligned
  evaluations, and the identity scalar 1 and full scalar 6;
- `p142_check_target_four_stratum.py`: the nine self-dual geometries, 27
  candidate incidences and pairs, the three canonical third-class candidates,
  and the 54/54/24 set-level survivor counts;
- `p142_check_axioms.py`: the exact tally of `p142_axioms.audit.txt`:
  213 declarations, 185 with `[propext, Classical.choice, Quot.sound]`,
  15 with `[propext, Quot.sound]`, 2 with `[propext]` and 11 axiom-free,
  with no `sorryAx`.

The certificate data are `p142_axioms.lean` and `p142_axioms.audit.txt`, all
listed in `SHA256SUMS`. `p142_check_axioms.py` is the OMM checker with the
audit path pointed at the sibling file. This check is a standalone archive
and is not part of the Lean library in `lean/`.
