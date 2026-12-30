# P154 exact checks

Certificate checks for the P154 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify the complete 121-declaration axiom audit, the strict token-scan
self-tests and the independent exact census of the ten-condition complement
residual package. They are finite and formal evidence only. They do not prove
`TargetMinimalFourExclusion` at `(7,10)`, unrestricted `PartitionLemma`, the
corrected source theorem, `paper_thm_source_statement` or any other open
source statement.

## Dependencies

Python 3 standard library and `sha256sum`. No third-party Python package is
needed. The archived Lean file `p154_axioms.lean` and the eight canonical
modules require Lean 4.37.0 and Mathlib v4.37.0 to rebuild, but `run_checks.sh`
only parses the exact audit output `p154_axioms.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p154_check_axioms.py`: the exact tally of `p154_axioms.audit.txt`: 121
  declarations, 120 with `[propext, Classical.choice, Quot.sound]` and 1 with
  `[Quot.sound]`, with no `sorryAx` and no Lean errors;
- `p154_tokenscan.py --self-test` and the inherited P143–P153 strict nested-`by`,
  enclosing-indentation, continuation, type-ascription and forbidden-token
  self-tests;
- `p154_third_residual_census.py`: the exact external census of all `10!`
  permutation words: 44,928 third-package survivors, 0 full ten-condition
  survivors and 2,368 one-sided survivors of each kind (a computation, not a
  Lean proof).

The certificate data are `p154_axioms.lean`, `p154_axioms.audit.txt`,
`p154_axioms.expected.json` and `p154_modules.tsv`, all listed in
`SHA256SUMS`. This check is a standalone archive and is not part of the Lean
library in `lean/`.
