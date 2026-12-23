# Check for zpd-dim8-nonsplit

Exact certificates and standalone checker for the paper
*Eight-Dimensional Zero Product Determined Algebras with Non-Split Semisimple Quotient*.

## Dependencies

Python 3 and SymPy (checked with SymPy 1.14.0). No Lean or Mathlib is needed.
The checker uses exact integer arithmetic, Smith normal forms over the integers,
exact symbolic row reduction over $\mathbb F_2(c)$, and a $\mathrm{GF}(2^8)$
evaluation cross-check.

## Reproduction

Run from this directory:

```bash
python3 p29_a07_dim8_nonsplit_check.py
```

The command reads `p29_certificates.json` and prints `ALL P29 CHECKS PASSED`
with exit code 0 on success. For $\mathcal D_8=M_2(F[\varepsilon]/(\varepsilon^2))$
it builds the multiplication table, checks associativity and unitality, checks
the Smith form of the two-sided map, checks the $49$ stored zero pairs and the
Smith form of their tensor matrix, and checks the witness functional and tensor.
For $Q_D=M_2(D)$ with $D=F(\alpha)$, $\alpha^2=c$, it checks the $48$ symbolic
zero pairs over $\mathbb F_2[c]$, the ranks $48$ and $14$ over $\mathbb F_2(c)$,
the $\mathrm{GF}(2^8)$ cross-check, and the two witness functionals and tensors.
The certificate file contains the $49$ integer zero pairs and the $48$ polynomial
zero pairs with their rank metadata.

The files are listed in `SHA256SUMS`. This check is a standalone archive and is
not part of the Lean library in `lean-omm/`.
