# Check for zpd-affine-rank-dim7

Exact certificates and standalone checkers for the paper
*Affine Rank Avoidance in Seven-Dimensional Algebras with $\dim A^2=5$*.

## Dependencies

Python 3 and SymPy (checked with SymPy 1.14.0). No Lean or Mathlib is needed.

## Reproduction

Run from this directory:

```bash
bash zpd_affine_rank_dim7_repro.sh
```

The command runs two exact checkers and exits with code 0 on success.
The first checker prints `ALL P21 CHECKS PASSED`. It checks the classification
of the 13 classes over $\mathbb F_2$, $\mathbb F_3$ and $\mathbb F_5$:
associativity, $\dim A^2=5$, the annihilator dimensions, the invariant tuples
of the eight non-nilpotent classes, the trilinear tensor orbits of the five
nilpotent classes, and the kernel rank profiles of the normal forms.
The second checker prints `ALL P25 CHECKS PASSED`. It verifies the symbolic
minor identities of the affine constructions, the sparse-point and
reciprocal-pair certificates, the rank at most one locus and the four tuning
templates for Type C, and the kernel profiles of all 13 classes including all
hyperplane choices for $R_{3b}$ and $R_{3c}$.
The class table is listed in `certificate.tsv`.

The files are listed in `SHA256SUMS`. This check is a standalone archive and
is not part of the Lean library in `lean-omm/`.
