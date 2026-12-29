# P147 exact checks

Certificate checks for the P147 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify the complete 185-declaration axiom audit and the P147 strict
token-scan self-test. They are finite and formal evidence only. They do not
prove `TargetMinimalFourExclusion` at `(7,10)`, the `q = 6` tripartite
exclusion, `PartitionLemma`, `paper_thm_source_statement` or any other open
source statement.

## Dependencies

Python 3 standard library and `sha256sum`. No third-party Python package is
needed. The archived Lean file `p147_axioms.lean` and the nine canonical
modules require Lean 4.37.0 and Mathlib v4.37.0 to rebuild, but `run_checks.sh`
only parses the exact audit output `p147_axioms.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p147_check_axioms.py`: the exact tally of `p147_axioms.audit.txt`: 185
  declarations, 167 with `[propext, Classical.choice, Quot.sound]`, 6 with
  `[propext]`, 5 with `[propext, Quot.sound]` and 7 axiom-free, with no
  `sorryAx` and no Lean errors;
- `p147_tokenscan.py --self-test`: the P147 strict nested-`by` and forbidden
  closing-tactic self-test (including `norm_num`, `field_simp`, comments,
  continuation-line `by`, type-ascripted inline forms and forbidden
  declarations).

The certificate data are `p147_axioms.lean` and `p147_axioms.audit.txt`, all
listed in `SHA256SUMS`. This check is a standalone archive and is not part of
the Lean library in `lean/`.
