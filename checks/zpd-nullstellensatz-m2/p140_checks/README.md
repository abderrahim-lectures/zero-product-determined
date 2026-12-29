# P140 exact finite checks

Exact finite checks for the P140 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify two P140 certificates (the nonconstant auxiliary mixed-sum
certificate and the staircase relation-space rank computation), the
exhaustive low-run separator search over all 15 matchings, all 3,628,800
words and all 9,072,000 eligible matching-word pairs, the same-target-set
complement obstruction, and the complete 185-declaration axiom audit. They
are finite evidence only; they do not prove `TargetMinimalFourExclusion`,
`PartitionLemma`, `paper_thm_source_statement` or any other open source
statement.

## Dependencies

Python 3 standard library, a C++ compiler (`g++` with C++17) and `sha256sum`.
No SymPy or third-party Python packages are needed. The archived Lean files
`p140_axioms.lean` and the seven canonical modules require Lean 4.37.0 and
Mathlib v4.37.0 to rebuild, but `run_checks.sh` only parses the exact audit
output `p140_axioms.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p140_mixed_sum_aux_certificate.py`: the `F2` certificate at `m = d = 3`
  with a nonconstant mixed total (`E01` in the reversed word order) and a
  nonzero zero-total source vector satisfying both source premises;
- `p140_partition_relation_checks.py`: the five-cube `F2` source of P138 with
  support 32, 1631 checked lower zero blocks, 15066 staircase relation rows of
  rank 31 and restricted target nullity one (only the scalar line);
- `p140_check_axioms.py`: the exact tally of `p140_axioms.audit.txt`:
  185 declarations, 160 with `[propext, Classical.choice, Quot.sound]`,
  11 with `[propext]`, 3 with `[propext, Quot.sound]`, 1 with `[Quot.sound]`
  and 10 axiom-free, with no `sorryAx`;
- `lowrun_separator.cpp`: the exhaustive search over all 15 adjacent
  four-edge matchings: every one of the 9,072,000 eligible matching-word
  pairs has an orientation with run bound below seven that shares an
  independent four-set with the word;
- `complement_lowrun_obstruction.py`: the same target four-set has 15
  unrestricted low-run successes and no successful independent four-set in
  the complement of `C`, so naive iteration on the same four-set fails.

The certificate data are `p140_axioms.lean` and `p140_axioms.audit.txt`, all
listed in `SHA256SUMS`. `p140_check_axioms.py` is the OMM checker with the
audit path pointed at the sibling file. This check is a standalone archive
and is not part of the Lean library in `lean/`.
