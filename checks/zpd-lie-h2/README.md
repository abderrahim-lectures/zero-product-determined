# Certificate for zpd-lie-h2

Exact data for the paper *Zero Product Determined Lie Algebras and Vanishing Second Cohomology* (v1).

## Contents

- `certificate.tsv` — the bracket table of `L_4`, the cocycle residual coefficients, the coboundary vectors and the functional values.
- `Check.lean` — a standalone Lean 4 checker for the basis identity, the Jacobi checks, the cocycle residual coefficients and the non-coboundary witness.
- `SHA256SUMS` — checksums of the files above.

## Dependencies

Lean 4.36.0 only (`lean-toolchain` is included). No Mathlib, Python or C++ is needed.

## Reproduction

Run from this directory:

```bash
lean Check.lean
```

Expected output: `true` and exit status 0 (the `#guard` command fails the file otherwise). With elan, `~/.elan/bin/lean Check.lean` does the same.

Check the checksums with `sha256sum -c SHA256SUMS`.
