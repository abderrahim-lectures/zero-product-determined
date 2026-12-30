# P153 exact checks

Certificate checks for the P153 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify the complete 119-declaration axiom audit and the strict token-scan
self-tests. They are finite and formal evidence only. They do not prove
`TargetMinimalFourExclusion` at `(7,10)`, unrestricted `PartitionLemma`,
`paper_thm_source_statement` or any other open source statement.

## Dependencies

Python 3 standard library and `sha256sum`. No third-party Python package is
needed. The archived Lean file `p153_axioms.lean` and the nine canonical
modules require Lean 4.37.0 and Mathlib v4.37.0 to rebuild, but `run_checks.sh`
only parses the exact audit output `p153_axioms.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p153_check_axioms.py`: the exact tally of `p153_axioms.audit.txt`: 119
  declarations, 109 with `[propext, Classical.choice, Quot.sound]`, 9 with
  `[propext, Quot.sound]` and 1 with `[Quot.sound]`, with no `sorryAx` and no
  Lean errors;
- `p153_tokenscan.py --self-test` and the inherited P143–P152 strict nested-`by`,
  enclosing-indentation, type-ascription and forbidden-token self-tests.

The certificate data are `p153_axioms.lean`, `p153_axioms.audit.txt` and
`p153_axioms.expected.json`, all listed in `SHA256SUMS`. This check is a
standalone archive and is not part of the Lean library in `lean/`.
