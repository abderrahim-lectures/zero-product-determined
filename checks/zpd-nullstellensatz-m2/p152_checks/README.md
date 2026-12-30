# P152 exact checks

Certificate checks for the P152 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify the complete 218-declaration axiom audit and the strict token-scan
self-tests. They are finite and formal evidence only. They do not prove
`TargetMinimalFourExclusion` at `(7,10)`, the `q = 6` tripartite exclusion,
`PartitionLemma`, `paper_thm_source_statement` or any other open source
statement.

## Dependencies

Python 3 standard library and `sha256sum`. No third-party Python package is
needed. The archived Lean file `p152_axioms.lean` and the nine canonical
modules require Lean 4.37.0 and Mathlib v4.37.0 to rebuild, but `run_checks.sh`
only parses the exact audit output `p152_axioms.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p152_check_axioms.py`: the exact tally of `p152_axioms.audit.txt`: 218
  declarations, 191 with `[propext, Classical.choice, Quot.sound]`, 13 with
  `[propext, Quot.sound]`, 5 with `[Quot.sound]`, 4 with `[propext]` and 5
  axiom-free declarations, with no `sorryAx` and no Lean errors;
- `p152_tokenscan.py --self-test` and the inherited P143–P151 strict nested-`by`,
  enclosing-indentation, type-ascription and forbidden-token self-tests.

The certificate data are `p152_axioms.lean`, `p152_axioms.audit.txt` and
`p152_axioms.expected.json`, all listed in `SHA256SUMS`. This check is a
standalone archive and is not part of the Lean library in `lean/`.
