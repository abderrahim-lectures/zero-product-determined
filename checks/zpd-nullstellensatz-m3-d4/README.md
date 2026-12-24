# Check for zpd-nullstellensatz-m3-d4

Exact certificate and standalone checker for the paper
*The Degree-Four Multilinear Nullstellensatz for $M_3(F)$*.

## Dependencies

Python 3 with the standard library only. No Lean or Mathlib is needed.
The checker uses only integer arithmetic and exact permutation enumeration.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

or, equivalently,

```bash
python3 -I p15_a13_m3_d4_check.py
```

The command prints `ALL P15 CERTIFICATES VERIFIED` and exits with code 0.
It checks: (1) the isolating tuple $T=(E_{00},E_{01},E_{11},E_{12})$ and the word values at $T$; (2) all 17 integer pair templates on all 24 words and both slices; (3) inverse-closure of the template set, the 17-regular support graph on $S_4$, the six non-neighbours of 0123, the maximum disconnected support size 7, the 48 maximal disconnected supports and their three relabelling orbits $M_1$, $M_2$, $M_3$; (4) injectivity of deleting symbol 0 on the words of $M_1$ and $M_2$; (5) the two deletion patterns on $M_3$ and the connectivity of the residual three-word support; and (6) the witness that the degree-four pair of $M_2(F)$ does not lift to $M_3(F)$.

`templates.tsv` lists the 17 pair templates: the relative permutation `tau`, the position `p`, the fixed matrices `C0`-`C3` (empty at the position `p`), and the matrices `Q`, `P` and `V`. Each matrix is a row-major list of nine integers.

The files are listed in `SHA256SUMS`. This check is a standalone archive and
is not part of the Lean library in `lean/`.
