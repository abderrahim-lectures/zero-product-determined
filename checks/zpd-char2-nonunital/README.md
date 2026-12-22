# Certificate for zpd-char2-nonunital

Exact data for the paper *Zero Jordan Product Determined Algebras in Characteristic Two and Outside the Unital Class* (v1).

## Contents

- `certificate.tsv` — the multiplication tables, zero-product tensor spans, kernel ranks and idempotent identities.
- `Check.lean` — a standalone Lean 4 checker for the finite table and linear-algebra checks.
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
