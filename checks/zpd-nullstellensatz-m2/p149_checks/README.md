# P149 exact checks

Certificate checks for the P149 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify the complete 196-declaration axiom audit and run the strict
token-scan self-tests. They are finite and formal evidence only. They do not
prove `TargetMinimalFourExclusion` at `(7,10)`, the `q = 6` tripartite
exclusion, `PartitionLemma`, `paper_thm_source_statement` or any other open
source statement.

## Dependencies

Python 3 standard library and `sha256sum`. No third-party Python package is
needed. The archived Lean file `p149_axioms.lean` and the eight canonical
modules require Lean 4.37.0 and Mathlib v4.37.0 to rebuild, but `run_checks.sh`
only parses the exact audit output `p149_axioms.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p149_check_axioms.py`: the exact tally of `p149_axioms.audit.txt`: 196
  declarations, 174 with `[propext, Classical.choice, Quot.sound]`, 12 with
  `[propext]`, 1 with `[propext, Quot.sound]` and 9 axiom-free, with no
  `sorryAx` and no Lean errors;
- `p149_tokenscan.py --self-test` and the inherited P143–P147 strict
  nested-`by`, enclosing-indentation, type-ascription and forbidden-token
  self-tests.

The certificate data are `p149_axioms.lean` and `p149_axioms.audit.txt`, all
listed in `SHA256SUMS`. This check is a standalone archive and is not part of
the Lean library in `lean/`.
