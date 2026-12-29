# P148 exact checks

Certificate checks for the P148 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify the complete 160-declaration axiom audit, the P147 strict
token-scan self-test and three exact finite censuses (balanced color patterns,
the `q = 4` external-flip pair census and the `q = 5` middle-graph search).
They are finite and formal evidence only. They do not prove
`TargetMinimalFourExclusion` at `(7,10)`, the `q = 6` tripartite exclusion,
`PartitionLemma`, `paper_thm_source_statement` or any other open source
statement.

## Dependencies

Python 3 standard library and `sha256sum`. No third-party Python package is
needed. The archived Lean file `p148_axioms.lean` and the eight canonical
modules require Lean 4.37.0 and Mathlib v4.37.0 to rebuild, but `run_checks.sh`
only parses the exact audit output `p148_axioms.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p148_check_axioms.py`: the exact tally of `p148_axioms.audit.txt`: 160
  declarations, 120 with `[propext, Classical.choice, Quot.sound]`, 30 with
  `[propext]`, 2 with `[propext, Quot.sound]` and 8 axiom-free, with no
  `sorryAx` and no Lean errors;
- `p147_tokenscan.py --self-test`: the strict nested-`by` and forbidden
  closing-tactic self-test (including `norm_num`, `field_simp`, comments,
  continuation-line `by`, type-ascripted inline forms and forbidden
  declarations);
- `color_geometry_census.py`: all 34,650 balanced 12-letter color words; 16
  survivors with root gaps `[1,2,2,2,1]` and the witness `102102102102`;
- `four_cube_q4_census.py`: 96 bases, 12 support cosets, 28 middle covers, all
  30 higher-detected four-distinct-support configurations split into two
  external-flip pairs, and signed minimum-cover shadow rank 6 over `Q`;
- `four_cube_q5_middle_census.py same 11000`: the explicit non-two-external-flip
  configuration `(0,1,2,5)` and all 10,626 four-support choices in the first
  paired-geometry class with connected nonempty detected middle graphs.

The certificate data are `p148_axioms.lean` and `p148_axioms.audit.txt`, all
listed in `SHA256SUMS`. This check is a standalone archive and is not part of
the Lean library in `lean/`.
