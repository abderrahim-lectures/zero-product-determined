# Check for zpd-zad-modules

Exact checker and certificate data for the paper
*Structure of Zero Action Determined Modules over Finite-Dimensional Algebras*.

## Dependencies

Python 3 with the standard library only. No Lean or Mathlib is needed.
The checker uses exact modular Gaussian elimination over $\mathbb F_2$ and $\mathbb F_3$, exact integer Bareiss determinants and exact rational arithmetic.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

or, equivalently,

```bash
python3 -I p52_zad_modules_check.py
```

The command prints `ALL P52 ZAD MODULES CHECKS PASSED` and exits with code 0 in about 4 seconds.
It checks: (1) the structure constants, associativity and unit of all test algebras; (2) every row of the exact module table over $\mathbb F_2$ and $\mathbb F_3$, with identical values; (3) an explicit tensor in the kernel and a separating bilinear form for every failing row; (4) the 55-tensor unit-minor certificate for the regular module of the 8-dimensional algebra $A(I,0)$; (5) the 12-tensor and 8-tensor unit-minor certificates for the zero action determined modules of the path algebra $A_\star$ and the zero algebra $N_2$; (6) the truncated polynomial formulas, field extension failures and the Munn algebra values; and (7) the counterexample to the endomorphism dimension criterion.

`p52_data/ai0_z_tensors.json` holds the 55 exact integer zero tensors, their flattenings and the pivot columns; the 55 by 55 minor has determinant minus one.

The files are listed in `SHA256SUMS`. This check is a standalone archive and is not part of the Lean library in `lean/`.
