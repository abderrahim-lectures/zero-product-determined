# Lean formalization of zpd-truncated-cycle

No per-paper Lean declaration exists yet. The programme foundation is `lean/Research/Zpd/Foundation.lean` in the research repository. It defines `IsZPDAlgebra`, `IsTwoSidedZPDAlgebra`, `Z2TwoSided` and `twoSidedMulMap`, proves the tensor criterion `isTwoSidedZPD_iff_ker_eq`, and proves `isZPD_of_generatedByIdempotents` (Brešar Theorem 2.15). The file builds with Lean 4.36.0 and Mathlib v4.36.0.

The formalization debt of this paper is recorded in `ledger/projects/zpd-truncated-cycle/formalization-debt.md`.
