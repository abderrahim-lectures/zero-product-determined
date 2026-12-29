# P146 exact finite checks

Certificate checks for the P146 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify the complete 99-declaration axiom audit, the P146 strict
token-scan self-test, the finite nondegenerate shift census and the ordered
two-pair certificate census. They are finite evidence only. They do not prove
`TargetMinimalFourExclusion`, the `q = 6` tripartite exclusion,
`PartitionLemma`, `paper_thm_source_statement` or any other open source
statement.

## Dependencies

Python 3 standard library and `sha256sum`. No third-party Python package is
needed. The archived Lean file `p146_axioms.lean` and the ten canonical
modules require Lean 4.37.0 and Mathlib v4.37.0 to rebuild, but `run_checks.sh`
only parses the exact audit output `p146_axioms.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p146_check_axioms.py`: the exact tally of `p146_axioms.audit.txt`: 99
  declarations, 97 with `[propext, Classical.choice, Quot.sound]`, 2 with
  `[propext]` and 0 axiom-free, with no `sorryAx` and no Lean errors;
- `p146_tokenscan.py --self-test`: the P146 strict nested-`by` and forbidden
  closing-tactic self-test (including `norm_num`, `field_simp`, comments and
  the type-ascripted inline form);
- `finite_nondegenerate_checks.py`: 9,683 exact scalar shifts over `F2`, `F3`
  and `F5` with 0 failures and the zero-source exceptional-set edge;
- `search_two_pair.py`: all 20,112 ordered second-matching/base
  configurations at `q = 4` over `F2`, with 1,856 common-cover cross-matching
  cancellations and 0 disconnected detected middle graphs.

The certificate data are `p146_axioms.lean` and `p146_axioms.audit.txt`, all
listed in `SHA256SUMS`. This check is a standalone archive and is not part of
the Lean library in `lean/`.
