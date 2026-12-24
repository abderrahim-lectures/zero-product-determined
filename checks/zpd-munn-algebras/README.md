# Check for zpd-munn-algebras

Exact checkers and certificate data for the paper
*Zero Product Determined Munn Algebras*.

## Dependencies

Python 3 with the standard library only. No Lean or Mathlib is needed.
The checkers use exact modular Gaussian elimination over $\mathbb F_2$, $\mathbb F_3$ and $\mathbb F_5$, exact integer and rational arithmetic, and exact finite-field algebra tables.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

or, equivalently,

```bash
python3 -I p50_a08_munn_check.py
python3 -I p54_a08_munn_check.py
```

The first command prints `ALL P50 A08 MUNN ALGEBRAS CHECKS PASSED` and exits with code 0 in about 15 seconds.
The second command prints `ALL P54 A08 MUNN FOLLOWUP CHECKS PASSED` and exits with code 0 in about 14 seconds.

The first checker verifies: (1) the structure constants, associativity and unit of the test coefficient algebras $F$, $F\times F$, the dual numbers, $F[t]/(t^3)$, $F[t]/(t^4)$, $M_2(F)$ and $T_2(F)$ over $\mathbb F_2$ and $\mathbb F_3$; (2) the exact values of $\dim I$, $\dim\ker\widetilde F_P$, $\dim Z_2(F_P)$, $\dim T(F_P)$, $\dim\ker\mu_A$, $\dim Z_2(A)$ and $\dim T(A)$ for the tested sandwich matrices; (3) the reduction and dimension formulas against direct enumeration of the Munn algebra in three model cases; (4) exhaustive zero product determination of every field-coefficient Munn algebra of size $n=2$ over $\mathbb F_2$ and $\mathbb F_3$ and of size $n=3$ over $\mathbb F_2$; (5) the scalar-matrix lemma over $\mathbb F_2$, $\mathbb F_3$ and $\mathbb F_5$; (6) the explicit witnesses in $\ker\widetilde F_P\setminus Z_2(F_P)$ and the separating forms for the dual-number, truncated-ring and cube-zero examples; (7) the base-field examples $F_4/F_2$ and $F_9/F_3$; and (8) exhaustive $n=2$ censuses over $\mathbb F_2$ for the dual numbers and $F\times F$.

The second checker verifies: (1) the closed Smith criterion for $F[t]/(t^k)$ with $\delta=\binom d2$ and zero product determination iff $d\le1$; (2) all 25 Smith valuation rows for $k=3$ and $k=4$ and size $n=2$ over $\mathbb F_2$ and $\mathbb F_3$, and selected rows for $k=5$ over $\mathbb F_2$; (3) the exact witness tensors $T_{s,r}$ in $\ker\widetilde F_P\setminus Z_2(F_P)$ with their separating forms; (4) the zero-product balanced criterion and direct balance verification on a basis of $W$; (5) the Smith normal form over $\mathbb F_2[t]/(t^3)$ for all $4096$ matrices of size $2$; (6) the non-split example $B=M_2(\mathbb F_4)$ over $\mathbb F_2$ with a direct $2^{16}-1$ projective computation; and (7) the split-basic example $B=A(I,I)$ over $\mathbb F_2$ and $\mathbb F_3$, including its single-entry table and lifted dimension arithmetic.

The files are listed in `SHA256SUMS`. This check is a standalone archive and is not part of the Lean library in `lean/`.
