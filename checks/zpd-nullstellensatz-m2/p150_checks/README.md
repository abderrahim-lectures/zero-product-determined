# P150 exact checks

Certificate checks for the P150 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify the complete 176-declaration axiom audit, the canonical finite
target-four geometry configuration and the strict token-scan self-tests. They
are finite and formal evidence only. They do not prove
`TargetMinimalFourExclusion` at `(7,10)`, the `q = 6` tripartite exclusion,
`PartitionLemma`, `paper_thm_source_statement` or any other open source
statement.

## Dependencies

Python 3 standard library and `sha256sum`. No third-party Python package is
needed. The archived Lean file `p150_axioms.lean` and the eight canonical
modules require Lean 4.37.0 and Mathlib v4.37.0 to rebuild, but `run_checks.sh`
only parses the exact audit output `p150_axioms.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p150_check_axioms.py`: the exact tally of `p150_axioms.audit.txt`: 176
  declarations, 145 with `[propext, Classical.choice, Quot.sound]`, 11 with
  `[propext, Quot.sound]`, 6 with `[propext, Classical.choice]`, 2 with
  `[propext]`, 4 with `[Quot.sound]` and 8 axiom-free, with no `sorryAx` and no
  Lean errors;
- `target_four_five_geometry.py`: the finite canonical geometry check (3 third
  profiles, 54 A/C split-two five-sets, 0 saturated survivors), compared with
  its expected output `target_four_five_geometry.expected.txt`;
- `p150_tokenscan.py --self-test` and the inherited P143–P149 strict nested-`by`,
  enclosing-indentation, type-ascription and forbidden-token self-tests.

The certificate data are `p150_axioms.lean`, `p150_axioms.audit.txt` and
`target_four_five_geometry.expected.txt`, all listed in `SHA256SUMS`. This check is a
standalone archive and is not part of the Lean library in `lean/`.
