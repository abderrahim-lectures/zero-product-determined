/-!
# Evaluation of contracted quartic forms

This file rewrites a single contraction of a quartic form as evaluation of the
contracted ternary form `contractPerm`, which is needed for `lem:v0-dim`.
-/

import Research.Zpd.FzpdM2V0Words

open scoped BigOperators
open Matrix

namespace Zpd.FZPDM2.V0Dim

variable {F : Type*} [Field F]

/-- The ledger's substitution tuple is definitionally our `shiftIdx` tuple. -/
lemma singleContraction4_eq_shift (α : Zpd.FzpdM2.P4c F) (i : Fin 4)
    (x : Fin 3 → Zpd.M2 F) :
    Zpd.FzpdM2.singleContraction4 α i x =
      Zpd.M2Deg4.evalP4 α
        (fun j => if j = i then (1 : Zpd.M2 F) else x (shiftIdx i j)) := by
  rfl

/-- The six coefficients of the ternary form obtained by contracting slot `i`.
The filtered sum is precisely the fiber-sum form used by `Finset.sum_fiberwise`. -/
def contractCoeff (α : Zpd.FzpdM2.P4c F) (i : Fin 4) (j : Fin 6) : F :=
  ∑ k ∈ Finset.univ with redIdx i k = j, α k

/-- Convert the six contracted coefficients to the permutation-indexed `P3` type. -/
noncomputable def contractPerm (α : Zpd.FzpdM2.P4c F) (i : Fin 4) : Zpd.P3 F :=
  fun σ => contractCoeff α i (Zpd.w.symm σ)

/-- Evaluation of a single contraction is evaluation of its contracted ternary form.
The proof groups quartic words by their deleted ternary word using `sum_fiberwise`. -/
lemma singleContraction4_eq_evalP3_contract (α : Zpd.FzpdM2.P4c F) (i : Fin 4)
    (x : Fin 3 → Zpd.M2 F) :
    Zpd.FzpdM2.singleContraction4 α i x = Zpd.evalP3 (contractPerm α i) x := by
  rw [singleContraction4_eq_shift, Zpd.M2Deg4.evalP4, Zpd.evalP3_eq_sum6]
  calc
    (∑ k : Fin 24, α k • Zpd.M2Deg4.word4 k
        (fun j => if j = i then (1 : Zpd.M2 F) else x (shiftIdx i j))) =
        ∑ k : Fin 24, α k • Zpd.wordEval F (Zpd.w (redIdx i k)) x := by
      apply Finset.sum_congr rfl
      intro k _
      rw [word4_contract]
    _ = ∑ j : Fin 6, ∑ k ∈ Finset.univ with redIdx i k = j,
        α k • Zpd.wordEval F (Zpd.w (redIdx i k)) x := by
      exact (Finset.sum_fiberwise (Finset.univ : Finset (Fin 24)) (redIdx i)
        (fun k => α k • Zpd.wordEval F (Zpd.w (redIdx i k)) x)).symm
    _ = ∑ j : Fin 6, (contractCoeff α i j) • Zpd.wordEval F (Zpd.w j) x := by
      apply Finset.sum_congr rfl
      intro j _
      rw [contractCoeff, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro k hk
      have hkj : redIdx i k = j := (Finset.mem_filter.mp hk).2
      rw [hkj]
    _ = ∑ j : Fin 6, contractPerm α i (Zpd.w j) • Zpd.wordEval F (Zpd.w j) x := by
      apply Finset.sum_congr rfl
      intro j _
      rw [contractPerm, Equiv.symm_apply_apply]

end Zpd.FZPDM2.V0Dim
