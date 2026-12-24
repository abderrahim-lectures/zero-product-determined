# Check for zpd-affine-rank-monomial

Exact certificates and standalone checker for the paper
*Affine Rank Avoidance for the Monomial Algebra $K[t]/(t^5)\oplus N_2$ in Characteristic Two*.

## Dependencies

- Python 3 with its standard library only.
- An exact SAT solver, either CaDiCaL (`cadical`) or MiniSat (`minisat`), on the path.
  The checker uses it for the 31 unsatisfiability certificates in the stratum $s=1$.
  No Lean, SymPy or gcc is needed and no network access is used.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command runs one exact checker and exits with code 0 on success.
It prints `ALL P47 CHAR-2 MONOMIAL CHECKS PASSED` and takes under one minute.
The checker verifies the dimensions and determinants of the $40$-flat and the $41$-flat,
the rank-one span and row and column spans of $K_S$, the eleven-subspace covering
certificate over all $2048$ masks, the rank distribution of the $2^{20}$ elements of $K_S$,
the $s=0$ exclusion over all $2^{20}$ functionals and the $155$ spaces $K_\Lambda$,
the $31$ Boolean unsatisfiability certificates for the $s=1$ exclusion, and the
$155^2$ spanning certificates for the $s=2$ exclusion.
The checked statements are listed in `certificate.tsv`.
The files are listed in `SHA256SUMS`. This check is a standalone archive and
is not part of the Lean library in `lean/`.
