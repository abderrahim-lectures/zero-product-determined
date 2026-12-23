# Check for zpd-nullstellensatz-m2

Exact certificate and standalone checker for the paper
*The Multilinear Nullstellensatz for 2 by 2 Matrices and the Sharp Bound $N(2)=4$*.

## Dependencies

Python 3 and SymPy (checked with SymPy 1.14.0). No Lean or Mathlib is needed.
The checker uses only integer and symbolic arithmetic.

## Reproduction

Run from this directory:

```bash
python3 p2_a13_n2_check.py
```

The command prints `ALL CERTIFICATES VERIFIED` and exits with code 0. It checks
the degree-three evaluation templates and the $M_1, M_2, M_3$ identities, the
exceptional plane $L$ and the separating zero triple, the degree-two and
degree-four witnesses, a $23 \times 23$ integer minor with determinant $-1$ for
$\operatorname{PI}_{2,4} = F s_4$, and an exhaustive check over $\mathbb{F}_2$.
The selected minor rows and columns are listed in `certificate.tsv`.

The files are listed in `SHA256SUMS`. This check is a standalone archive and is
not part of the Lean library in `lean-omm/`.
