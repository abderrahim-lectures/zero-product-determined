# P141 exact finite checks

Exact finite checks for the P141 Lean modules on `zpd-fzpd-m2` v3. They verify
the second positive support-four orbit certificate and the complete P141
axiom audit of the eight P141 packages and the full `zpd-fzpd-m2` library.
They are finite evidence only. They do not prove the remaining 689 `V0/F4`
statuses, the filtered negative count 230, the open counts 467, 13, 35, 432,
24 and 6, `OddSumCoreCertificates`, or `thm:f2-trace-zero`.

## Dependencies

Python 3 standard library and `sha256sum`. No SymPy, C compiler or Lean is
needed for `run_checks.sh`. The archived `p141_*_axioms.lean` and
`fzpd_m2_axioms.lean` files require Lean 4.37.0 and Mathlib v4.37.0 to rebuild,
but the audit check parses the exact outputs `*.audit.txt`.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p141_check_support4second.py`: verifies the exact data for support
  `{0,7,16,23}`: 32,856 equations, common rank 242 and total rank 252, 288
  common terms and 80 residual terms;
- `p141_audit_check.py`: validates the nine P141 audit outputs (2,497
  declarations: 2,014 standard triple, 142 `[propext]`, 331 `[propext,
  Classical.choice]`, 2 `[propext, Quot.sound]`, 8 axiom-free) and the full
  `zpd-fzpd-m2` audit output (14,837 declarations: 12,635 standard triple,
  1,091 `[propext]`, 632 `[propext, Classical.choice]`, 179 `[propext,
  Quot.sound]`, 300 axiom-free, no `sorryAx`), with the 17 interface and
  representative-8 declarations counted in the full audit, and the 1,140
  P141 modules 2 + 4 + 261 + 37 + 1 + 228 + 136 + 471.

The certificate data are the P141 audit pairs, the full audit pair, the
support-four certificate and `p141_support4second_certificate.json`, all
listed in `SHA256SUMS`. This check is a standalone archive and is not part of
the Lean library in `lean/`.
