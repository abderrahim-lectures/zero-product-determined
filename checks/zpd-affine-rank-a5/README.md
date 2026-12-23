# Check for zpd-affine-rank-a5

Exact certificates and standalone checker for the paper
*Affine Rank Avoidance for the Model Algebra $A_5$*.

## Dependencies

Python 3 and SymPy (checked with SymPy 1.14.0). No Lean or Mathlib is needed.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command runs one exact checker and exits with code 0 on success.
It prints `ALL A5 CHECKS PASSED`.
The checker verifies the matrix-unit representation of $A_5$, associativity
on all basis triples, $\dim A_5^2=5$, and the annihilator dimensions. It checks
the kernel parameterization (2.1), the affine dimension $40$ of the lower
space, and the determinant $1$ of the displayed $3\times3$ minor. It checks
the determinant $1$ of the nine rank-one parameter rows that span the kernel
block. It also checks the rank-one spanning of $E_\tau$ in Lemma (E_tau) over
$\mathbb F_2$, $\mathbb F_3$ and $\mathbb F_5$.

The checked statements are listed in `certificate.tsv`.
The files are listed in `SHA256SUMS`. This check is a standalone archive and
is not part of the Lean library in `lean-omm/`.
