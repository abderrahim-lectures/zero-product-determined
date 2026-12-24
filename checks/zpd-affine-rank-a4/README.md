# Check for zpd-affine-rank-a4

Exact certificates and standalone checkers for the paper
*Affine Rank Avoidance for the Model Algebras $A_3$ and $A_4$*.

## Dependencies

Python 3 with SymPy and NumPy, minisat for the $\mathbb F_2$ minisat certificate, and python-sat (cadical195) for the P39 SAT certificates.
No Lean or Mathlib is needed.
All arithmetic is exact integer, rational or finite-field arithmetic.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command prints `ALL ZPD-AFFINE-RANK-A4 CHECKS PASSED` with exit code 0 on success.
It runs five checks:

1. `p28_a09_outside_dim7_check.py` verifies the model algebras $A_3,A_4,A_5$, their lower $40$-spaces and minors, and all $6346$ guard cases over $\mathbb F_2,\mathbb F_3,\mathbb F_5$.
2. `p38_a09_dim7_repair_check.py` with the logs in `p38_data/` verifies the kernel models, the unimodular rank-one bases, the Case B spanning certificates with primitive wedges and Smith unit factors, the $40$-line arrangement and its three special lifts, and the exact $\mathbb F_2$ scan for $A_4$.
3. `check_A3_s0_f2_minisat.py` builds the exact CNF for the $A_3$ codimension-three statement over $\mathbb F_2$ and solves it with minisat; the result is UNSAT.
4. `p39_a09_a3_s0_check.py` (with `p39_data/`) verifies the $A_3$ codimension-three statement over every infinite field (nine integral root matrices, 22 weights, derivative table, 84 coordinate-flag certificates), reruns the $\mathbb F_2$ CNF, validates the stored $\mathbb F_3$ and $\mathbb F_4$ UNSAT logs, and audits $\pi(K_3^{(\le2)})=Y\setminus E$ over $\mathbb F_2$ and $\mathbb F_3$. It prints `ALL P39 VERIFIED CHECKS PASSED`. The optional `--sat` flag reruns the heavy $\mathbb F_3$ and $\mathbb F_4$ SAT certificates.
5. `p44_a3_allbad_check.py` (with `p44_data/`) verifies the rational-hit theorem: the kernel block and rank-one basis, the Smith normal form splitting along a general line, the net-of-quadrics chart, the $\mathbb F_5$ linear-algebra and enumeration checks, the $\mathbb F_5$ boundary spaces, and the incidence and rank-at-most-two lift certificates in characteristics $2,3,5,7$. It prints `ALL P44 CHECKS PASSED`.

The certificate files are listed in `SHA256SUMS` together with all scripts in this directory.
This check is a standalone archive and is not part of the Lean library in `lean/`.
