# P155 recovery and P156 exact checks

Certificate checks for the P155 and P156 Lean modules on `zpd-nullstellensatz-m2`
v3. P155 stalled without a report; P156 verified its seven canonical modules
with a complete `p155_repro.sh` run and then added eight canonical modules of
its own. This directory holds the complete axiom audits, the strict token-scan
self-tests and the finite arithmetic check of the P156 mixed-parity budget.
They are finite and formal evidence only. They do not prove
`TargetMinimalFourExclusion`, `ZeroFourFiveScalarSync`,
`DepthFourPartitionProperty`, `HigherLongLowerDepthThreeMiddleConnected`, the
unrestricted `PartitionLemma`, the corrected source theorem,
`paper_thm_source_statement` or any other open source statement.

## Dependencies

Python 3 standard library and `sha256sum`. No third-party Python package is
needed. The archived Lean files `p155_axioms.lean` and `p156_axioms.lean` and
the fifteen canonical modules require Lean 4.37.0 and Mathlib v4.37.0 to
rebuild; `run_checks.sh` only parses the exact audit outputs
`p155_axioms.audit.txt` and `p156_axioms.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p155_check_axioms.py`: the exact tally of `p155_axioms.audit.txt`: 98
  declarations, 95 with `[propext, Classical.choice, Quot.sound]` and 3
  axiom-free, with no `sorryAx` and no Lean errors;
- `p156_check_axioms.py`: the exact tally of `p156_axioms.audit.txt`: 67
  declarations, 64 with `[propext, Classical.choice, Quot.sound]` and 3 with
  `[propext]`, with no `sorryAx` and no Lean errors;
- `p156_tokenscan.py --self-test` and the inherited P143–P155 strict
  nested-`by`, enclosing-indentation, continuation, type-ascription and
  forbidden-token self-tests;
- `p156_exact_checks.py`: the exact finite check of the mixed-parity four-cycle
  budget over 656,100 natural-number instances, including the
  critical-dimension equivalence (a computation, not a Lean proof).

The certificate data are `p155_axioms.lean`, `p155_axioms.audit.txt`,
`p155_axioms.expected.json`, `p155_modules.tsv`, `p156_axioms.lean`,
`p156_axioms.audit.txt`, `p156_axioms.expected.json` and `p156_modules.tsv`,
all listed in `SHA256SUMS`. This check is a standalone archive and is not part
of the Lean library in `lean/`.
