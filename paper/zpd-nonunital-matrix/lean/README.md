# Lean formalization of zpd-nonunital-matrix

No per-paper Lean declaration exists yet. The programme foundation is `lean/Research/Zpd/Foundation.lean` in the research repository; it defines `IsZPD`, the tensor criterion and `IsZeroProductBalanced`.

A standalone exact checker for the finite counterexample at n = 2 over F_2 is published in the mirror repository under `checks/zpd-nonunital-matrix/`. The general results for every field and every n are proved in the paper.

The formalization debt of this paper is recorded in `ledger/projects/zpd-nonunital-matrix/formalization-debt.md`.
