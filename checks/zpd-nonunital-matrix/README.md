# Check for zpd-nonunital-matrix

Exact certificate and standalone Lean checker for the paper
*Nonunital Matrix Algebras and Ideal Closure in Zero Product Determined Algebras*.

## Dependencies

Lean 4.36.0 only (no Mathlib). The toolchain file `lean-toolchain` pins the version.

## Reproduction

Run from this directory:

```bash
~/.elan/bin/lean Check.lean
```

The command prints `true` and exits with code 0. It checks the multiplication
table of the eight-dimensional F_2-algebra A_2; the associativity table; the
two matrix pairs X, Y and X', Y' with XY = X'Y'; the functional values
phi(X,Y) = 1 and phi(X',Y') = 0; and the determinant form of the rank lemma for
d = 3 over F_2. The general results for every field and every n are proved in
the paper.

The files are listed in `SHA256SUMS`. This check is a standalone archive and is
not part of the Lean library in `lean-omm/`.
