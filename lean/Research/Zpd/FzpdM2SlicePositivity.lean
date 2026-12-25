import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Support
import Research.Zpd.FzpdM2SwarmBridge
import Research.Zpd.FzpdM2V0Eval
import Research.Zpd.FzpdM2V0Words

/-!
# Slice positivity from the ternary classification

This module proves `lem:slice-positivity` (`Statement_slice_positivity`)
from `lem:deg3-negative-sum`: substituting `I` in a slot of a quartic form
gives a ternary form whose coefficient vector is the contracted coefficient
vector of `FzpdM2V0Eval`; its coefficient sum is the quartic coefficient sum,
so it is nonzero exactly when the quartic form has nonzero coefficient sum.
Then the contrapositive of `lem:deg3-negative-sum` gives positivity, and
`cor:deg4-rf4` gives image rank four.
-/

open scoped BigOperators
open Matrix
open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2

open Zpd.FZPDM2.V0Dim

variable {F : Type*} [Field F]

/-- The equivalence `Fin 6 → Fin 6` given by the paper's lexicographic
position map `lexPos3`, with inverse `lexInv3`. -/
def lexEquiv3Pos : Fin 6 ≃ Fin 6 where
  toFun := lexPos3
  invFun := lexInv3
  left_inv := lexInv3_lexPos3
  right_inv := lexPos3_lexInv3

/-- The coefficient vector of the ternary form obtained by contracting slot
`i` of a quartic coefficient vector `α`. -/
noncomputable def sliceCoeff (α : P4c F) (i : Fin 4) : P3c F :=
  fun k => contractCoeff α i (lexInv3 k)

/-- Contracting slot `i` in the degree-three evaluation convention gives the
contracted permutation form of `FzpdM2V0Eval`. -/
lemma eval3_sliceCoeff (α : P4c F) (i : Fin 4) (x : Fin 3 → M2 F) :
    eval3 (sliceCoeff α i) x = Zpd.evalP3 (contractPerm α i) x := by
  rw [eval3_eq_sum, Zpd.evalP3_eq_sum6]
  apply Finset.sum_congr rfl
  intro j _
  have hcoeff : sliceCoeff α i (lexPos3 j) = contractCoeff α i j := by
    simp only [sliceCoeff, lexInv3_lexPos3]
  have hperm : contractPerm α i (Zpd.w j) = contractCoeff α i j := by
    simp only [contractPerm, Equiv.symm_apply_apply]
  rw [hcoeff, hperm]

/-- `singleContraction4` evaluates the contracted ternary coefficient vector
`sliceCoeff α i` in the ledger's `eval3` convention. -/
lemma singleContraction4_eq_eval3_sliceCoeff (α : P4c F) (i : Fin 4)
    (x : Fin 3 → M2 F) :
    singleContraction4 α i x = eval3 (sliceCoeff α i) x := by
  rw [singleContraction4_eq_evalP3_contract, eval3_sliceCoeff]

/-- The coefficient sum of the contracted ternary vector equals the quartic
coefficient sum. -/
lemma sum3_sliceCoeff (α : P4c F) (i : Fin 4) :
    sum3 (sliceCoeff α i) = sum4 α := by
  rw [sum3, sum4]
  calc (∑ k : Fin 6, sliceCoeff α i k)
      = ∑ k : Fin 6, contractCoeff α i (lexInv3 k) := rfl
    _ = ∑ j : Fin 6, contractCoeff α i j := by
        exact Equiv.sum_comp lexEquiv3Pos.symm (fun j : Fin 6 => contractCoeff α i j)
    _ = ∑ j : Fin 6, ∑ k ∈ Finset.univ with redIdx i k = j, α k := by
        apply Finset.sum_congr rfl
        intro j _
        rw [contractCoeff]
    _ = ∑ k : Fin 24, α k :=
        Finset.sum_fiberwise (Finset.univ : Finset (Fin 24)) (redIdx i) (fun k => α k)

/-- Summing `coeffP3 β` over permutations gives the coefficient sum `sum3 β`. -/
lemma sumGen_coeffP3 (β : P3c F) : sumGen (coeffP3 β) = sum3 β := by
  rw [sumGen, sum3]
  calc (∑ σ : Equiv.Perm (Fin 3), coeffP3 β σ)
      = ∑ σ : Equiv.Perm (Fin 3), β (lexPos3 (Zpd.w.symm σ)) := rfl
    _ = ∑ j : Fin 6, β (lexPos3 j) :=
        Equiv.sum_comp Zpd.w.symm (fun j : Fin 6 => β (lexPos3 j))
    _ = ∑ k : Fin 6, β k := Equiv.sum_comp lexEquiv3Pos β

/-- `IsFZPD3` implies the direct functional form `IsFZPD3Fun` for `eval3`. -/
lemma isFZPD3Fun_of_isFZPD3 {β : P3c F} (h : IsFZPD3 β) :
    IsFZPD3Fun (fun x : Fin 3 → M2 F => eval3 β x) := by
  intro φ hφ
  have h' : Zpd.IsFZPD (K := F) (A := M2 F) 3
      (Zpd.FZPDM2.toML3 (coeffP3 β)) :=
    (Zpd.FZPDM2.M7.isFZPD3_iff_toML3 β).mp h
  have hφ' : ∀ x : Fin 3 → M2 F,
      Zpd.FZPDM2.toML3 (coeffP3 β) x = 0 → φ x = 0 := by
    intro x hx
    apply hφ
    change eval3 β x = 0
    rw [← Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3]
    exact hx
  obtain ⟨τ, hτ⟩ := h' φ hφ'
  refine ⟨τ, fun x => ?_⟩
  change φ x = τ (eval3 β x)
  rw [← Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3]
  exact hτ x

/-- The span of the values of a single contraction has dimension four when the
quartic coefficient sum is nonzero. -/
lemma finrank_range_slice (α : P4c F) (i : Fin 4) (hS : sum4 α ≠ 0) :
    finrank F (Submodule.span F
      (Set.range (fun x : Fin 3 → M2 F => singleContraction4 α i x))) = 4 := by
  let β : P3c F := sliceCoeff α i
  have hsumGen : sumGen (coeffP3 β) ≠ 0 := by
    rw [sumGen_coeffP3, sum3_sliceCoeff]
    exact hS
  have hrf := paper_lem_deg4_rf4 (F := F) (m := 3) (Or.inl rfl) (coeffP3 β) hsumGen
  rw [← hrf]
  unfold rf
  have hfun : Zpd.FzpdM2.evalMap (coeffP3 β) =
      (fun x : Fin 3 → M2 F => singleContraction4 α i x) := by
    funext x
    calc Zpd.FzpdM2.evalMap (coeffP3 β) x
        = Zpd.FZPDM2.toML3 (coeffP3 β) x := by
            rw [Zpd.FZPDM2.M7.evalMap_eq_toML3]
      _ = eval3 β x := Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3 β x
      _ = singleContraction4 α i x := by
            rw [singleContraction4_eq_eval3_sliceCoeff]
  rw [hfun]

/-- `lem:slice-positivity`, conditional on `lem:deg3-negative-sum`. -/
theorem paper_lem_slice_positivity_of_negative_sum.{u}
    (hneg : Statement_deg3_negative_sum.{u}) :
    Statement_slice_positivity.{u} := by
  intro F _ α hS i
  let β : P3c F := sliceCoeff α i
  have hsumβ : sum3 β = sum4 α := sum3_sliceCoeff α i
  have hsumβ_ne : sum3 β ≠ 0 := by
    rw [hsumβ]
    exact hS
  have hβne : β ≠ 0 := by
    intro h0
    apply hsumβ_ne
    rw [h0]
    simp only [sum3, Pi.zero_apply, Finset.sum_const_zero]
  have hposβ : IsFZPD3 β := by
    by_contra hnot
    exact hsumβ_ne (hneg F β hβne hnot)
  have hfun : (fun x : Fin 3 → M2 F => eval3 β x) =
      (fun x : Fin 3 → M2 F => singleContraction4 α i x) := by
    funext x
    rw [singleContraction4_eq_eval3_sliceCoeff]
  constructor
  · have h := isFZPD3Fun_of_isFZPD3 hposβ
    rwa [hfun] at h
  · exact finrank_range_slice α i hS

end Zpd.FzpdM2
