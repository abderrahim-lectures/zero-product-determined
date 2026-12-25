import Research.Zpd.FzpdM2Support
import Research.Zpd.FzpdM2Deg3

/-!
# Slice agreement for quartic forms

This file proves the algebraic part of `lem:slice-agreement`.  The only
external input is `Statement_slice_positivity`, used to represent each of the
four restricted zero-preserving functionals.  Full image span and uniqueness
are proved directly from the nonzero coefficient sum.

For the comparison of two slots we use diagonal double contractions.  They
are `S • (x * x)`, and squares span `M₂(F)` in every characteristic.  This is a
shorter spanning argument than splitting the two products `xy` and `yx`.
-/

open scoped BigOperators
open Matrix
open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.SliceAgreement

open Zpd Zpd.FzpdM2 Zpd.FZPDM2

variable {F : Type*} [Field F]

/-- Restrict a four-linear scalar functional by putting the identity matrix in
slot `i`.  Mathlib's `curryMid` supplies all multilinearity proofs. -/
noncomputable def sliceFunctional
    (φ : MultilinearMap (RingHom.id F) (fun _ : Fin 4 => M2 F) F) (i : Fin 4) :
    MultilinearMap (RingHom.id F) (fun _ : Fin 3 => M2 F) F :=
  φ.curryMid i (1 : M2 F)

/-- `fillSlot4` agrees with inserting `I` at slot `i` and the three supplied
matrices in the remaining slots, checked by the finite slot cases. -/
lemma insertNth_one_eq_fillSlot4 (i : Fin 4) (x : Fin 3 → M2 F) :
    i.insertNth (1 : M2 F) x = fillSlot4 i x := by
  funext k
  fin_cases i <;> fin_cases k <;> rfl

/-- Evaluation of the restricted functional is evaluation of `φ` on the
corresponding `fillSlot4` tuple. -/
lemma sliceFunctional_apply
    (φ : MultilinearMap (RingHom.id F) (fun _ : Fin 4 => M2 F) F)
    (i : Fin 4) (x : Fin 3 → M2 F) :
    sliceFunctional φ i x = φ (fillSlot4 i x) := by
  change φ (i.insertNth (1 : M2 F) x) = φ (fillSlot4 i x)
  rw [insertNth_one_eq_fillSlot4]

/-- If `φ` is zero-preserving for the quartic form, its restriction is
zero-preserving for the corresponding single contraction. -/
lemma sliceFunctional_zeroPreserving
    {α : P4c F}
    (φ : MultilinearMap (RingHom.id F) (fun _ : Fin 4 => M2 F) F)
    (hφ : ∀ x : Fin 4 → M2 F, eval4 α x = 0 → φ x = 0)
    (i : Fin 4) (x : Fin 3 → M2 F)
    (hx : singleContraction4 α i x = 0) :
    sliceFunctional φ i x = 0 := by
  rw [sliceFunctional_apply]
  apply hφ
  rwa [← singleContraction4_eq]

/-- The three matrices obtained by deleting slot `i` from the tuple that has
`a` in slot `j` and identity matrices elsewhere. -/
def singleTriple (i j : Fin 4) (a : M2 F) : Fin 3 → M2 F :=
  fun k => if i.succAbove k = j then a else 1

/-- Inserting identity in slot `i` of `singleTriple i j a` recovers the usual
one-nonscalar tuple in slot `j`, provided the two slots are distinct. -/
lemma insertNth_singleTriple {i j : Fin 4} (hij : i ≠ j) (a : M2 F) :
    i.insertNth (1 : M2 F) (singleTriple i j a) = Zpd.FZPDM2.singleAt4 j a := by
  funext q
  refine Fin.succAboveCases i ?_ (fun k => ?_) q
  · rw [Fin.insertNth_apply_same]
    simp only [Zpd.FZPDM2.singleAt4, ite_eq_right hij]
  · rw [Fin.insertNth_apply_succAbove]
    rfl

/-- A single contraction has the expected scalar value on a one-nonscalar
matrix tuple in any other slot. -/
lemma singleContraction4_singleTriple {α : P4c F} {i j : Fin 4}
    (hij : i ≠ j) (a : M2 F) :
    singleContraction4 α i (singleTriple i j a) = sum4 α • a := by
  rw [singleContraction4_eq, ← insertNth_one_eq_fillSlot4,
    insertNth_singleTriple hij]
  exact Zpd.FZPDM2.evalP4_single_slot α j a

/-- Every single contraction is onto `M₂(F)` when the quartic coefficient sum
is nonzero: put `S⁻¹ • a` in any other slot and identity matrices elsewhere. -/
lemma singleContraction4_surjective {α : P4c F} (hS : sum4 α ≠ 0) (i : Fin 4) :
    Function.Surjective (singleContraction4 α i) := by
  intro a
  let j : Fin 4 := i.succAbove (0 : Fin 3)
  have hij : i ≠ j := Fin.ne_succAbove i (0 : Fin 3)
  refine ⟨singleTriple i j ((sum4 α)⁻¹ • a), ?_⟩
  rw [singleContraction4_singleTriple hij, smul_smul, mul_inv_cancel₀ hS, one_smul]

/-- A diagonal double contraction is the coefficient sum times the square. -/
lemma doubleContraction4_same {α : P4c F} {k l : Fin 4}
    (hkl : k ≠ l) (x : M2 F) :
    doubleContraction4 α k l x x = sum4 α • (x * x) := by
  rw [doubleContraction4_eq_evalP4_doubleAt4 α hkl x,
    Zpd.FZPDM2.evalP4_double_same α hkl x]
  rfl

/-- Two linear functionals agreeing on all squares agree on the two diagonal
matrix units and on the two off-diagonal matrix units. -/
lemma linearMap_eq_of_eq_on_squares {τ σ : M2 F →ₗ[F] F}
    (h : ∀ x : M2 F, τ (x * x) = σ (x * x)) : τ = σ := by
  let e00 : M2 F := Zpd.E 0 0
  let e01 : M2 F := Zpd.E 0 1
  let e10 : M2 F := Zpd.E 1 0
  let e11 : M2 F := Zpd.E 1 1
  have h00 : τ e00 = σ e00 := by
    have hx := h e00
    simpa only [e00, PaperDeg3.E_mul_E, Fin.reduceEq, ite_true] using hx
  have h11 : τ e11 = σ e11 := by
    have hx := h e11
    simpa only [e11, PaperDeg3.E_mul_E, Fin.reduceEq, ite_true] using hx
  have hsq01 : (e00 + e01) * (e00 + e01) = e00 + e01 := by
    simp only [e00, e01, add_mul, mul_add, PaperDeg3.E_mul_E,
      Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
  have hsq10 : (e11 + e10) * (e11 + e10) = e11 + e10 := by
    simp only [e11, e10, add_mul, mul_add, PaperDeg3.E_mul_E,
      Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
  have h01 : τ e01 = σ e01 := by
    have hx := h (e00 + e01)
    rw [hsq01, map_add, map_add, h00] at hx
    exact add_left_cancel hx
  have h10 : τ e10 = σ e10 := by
    have hx := h (e11 + e10)
    rw [hsq10, map_add, map_add, h11] at hx
    exact add_left_cancel hx
  apply LinearMap.ext
  intro X
  have hdecomp := PaperDeg3.M2_eq_sum_units X
  have hτ := congrArg τ hdecomp
  have hσ := congrArg σ hdecomp
  simp only [map_add, map_smul] at hτ hσ
  change τ X = σ X
  rw [hτ, hσ]
  change X 0 0 • τ e00 + X 0 1 • τ e01 + X 1 0 • τ e10 + X 1 1 • τ e11 =
    X 0 0 • σ e00 + X 0 1 • σ e01 + X 1 0 • σ e10 + X 1 1 • σ e11
  rw [h00, h01, h10, h11]

/-- If two slot representations agree on the same quartic zero-preserving
functional, their linear functionals agree on diagonal double contractions
placed in the other two slots. -/
lemma agree_on_doubleContraction4 {α : P4c F}
    (φ : MultilinearMap (RingHom.id F) (fun _ : Fin 4 => M2 F) F)
    {i j k l : Fin 4} (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l)
    {τ σ : M2 F →ₗ[F] F}
    (hτ : ∀ x : Fin 3 → M2 F,
      φ (fillSlot4 i x) = τ (singleContraction4 α i x))
    (hσ : ∀ x : Fin 3 → M2 F,
      φ (fillSlot4 j x) = σ (singleContraction4 α j x))
    (x : M2 F) :
    τ (doubleContraction4 α k l x x) = σ (doubleContraction4 α k l x x) := by
  let z : Fin 4 → M2 F := fun q => if q = k then x else if q = l then x else I2 F
  let xi : Fin 3 → M2 F := fun r => z (i.succAbove r)
  let xj : Fin 3 → M2 F := fun r => z (j.succAbove r)
  have hzi : fillSlot4 i xi = z := by
    rw [← insertNth_one_eq_fillSlot4]
    funext q
    refine Fin.succAboveCases i ?_ (fun r => ?_) q
    · simp only [Fin.insertNth_apply_same, z, ite_eq_right hik, ite_eq_right hil]
    · rw [Fin.insertNth_apply_succAbove]
  have hzj : fillSlot4 j xj = z := by
    rw [← insertNth_one_eq_fillSlot4]
    funext q
    refine Fin.succAboveCases j ?_ (fun r => ?_) q
    · simp only [Fin.insertNth_apply_same, z, ite_eq_right hjk, ite_eq_right hjl]
    · rw [Fin.insertNth_apply_succAbove]
  have hi := hτ xi
  have hj := hσ xj
  rw [singleContraction4_eq, hzi] at hi
  rw [singleContraction4_eq, hzj] at hj
  have heval : eval4 α z = doubleContraction4 α k l x x := rfl
  rw [heval] at hi hj
  exact hi.symm.trans hj

/-- The two slot functionals are equal, using diagonal double contractions in
the two remaining slots and the fact that `S` is nonzero. -/
lemma linearMap_eq_of_slice_representations {α : P4c F} (hS : sum4 α ≠ 0)
    (φ : MultilinearMap (RingHom.id F) (fun _ : Fin 4 => M2 F) F)
    {i j k l : Fin 4} (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {τ σ : M2 F →ₗ[F] F}
    (hτ : ∀ x : Fin 3 → M2 F,
      φ (fillSlot4 i x) = τ (singleContraction4 α i x))
    (hσ : ∀ x : Fin 3 → M2 F,
      φ (fillSlot4 j x) = σ (singleContraction4 α j x)) :
    τ = σ := by
  apply linearMap_eq_of_eq_on_squares
  intro x
  have hx := agree_on_doubleContraction4 φ hik hil hjk hjl hτ hσ x
  rw [doubleContraction4_same hkl] at hx
  simp only [map_smul, smul_eq_mul] at hx
  exact mul_left_cancel₀ hS hx

/-- Every slot representative equals the representative for slot zero.  Only
three comparisons are needed; in each case the remaining two slots are given
explicitly. -/
lemma eq_slotZero_of_slice_representations {α : P4c F} (hS : sum4 α ≠ 0)
    (φ : MultilinearMap (RingHom.id F) (fun _ : Fin 4 => M2 F) F)
    (τ : Fin 4 → (M2 F →ₗ[F] F))
    (hτ : ∀ (i : Fin 4) (x : Fin 3 → M2 F),
      φ (fillSlot4 i x) = τ i (singleContraction4 α i x))
    (i : Fin 4) : τ i = τ 0 := by
  fin_cases i
  · rfl
  · exact linearMap_eq_of_slice_representations hS φ
      (i := 1) (j := 0) (k := 2) (l := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hτ 1) (hτ 0)
  · exact linearMap_eq_of_slice_representations hS φ
      (i := 2) (j := 0) (k := 1) (l := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hτ 2) (hτ 0)
  · exact linearMap_eq_of_slice_representations hS φ
      (i := 3) (j := 0) (k := 1) (l := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hτ 3) (hτ 0)

/-- Algebraic core of `lem:slice-agreement` at a fixed field.  Positivity is
used only to obtain one representation for each restricted slice.  The common
functional and both uniqueness assertions are then proved directly. -/
theorem slice_agreement_of_positivity
    (hpos : ∀ (α : P4c F), sum4 α ≠ 0 → ∀ i : Fin 4,
      IsFZPD3Fun (fun x => singleContraction4 α i x))
    (α : P4c F) (hS : sum4 α ≠ 0)
    (φ : MultilinearMap (RingHom.id F) (fun _ : Fin 4 => M2 F) F)
    (hφ : ∀ x : Fin 4 → M2 F, eval4 α x = 0 → φ x = 0) :
    ∃ τ : M2 F →ₗ[F] F,
      (∀ (i : Fin 4) (x : Fin 3 → M2 F),
        φ (fillSlot4 i x) = τ (singleContraction4 α i x)) ∧
      (∀ (i : Fin 4) (τ' : M2 F →ₗ[F] F),
        (∀ x : Fin 3 → M2 F,
          φ (fillSlot4 i x) = τ' (singleContraction4 α i x)) → τ' = τ) := by
  have hexists : ∀ i : Fin 4, ∃ τ : M2 F →ₗ[F] F,
      ∀ x : Fin 3 → M2 F,
        φ (fillSlot4 i x) = τ (singleContraction4 α i x) := by
    intro i
    obtain ⟨τ, hτ⟩ := (hpos α hS i) (sliceFunctional φ i) (by
      intro x hx
      exact sliceFunctional_zeroPreserving φ hφ i x hx)
    refine ⟨τ, ?_⟩
    intro x
    rw [← sliceFunctional_apply]
    exact hτ x
  choose τ hτ using hexists
  refine ⟨τ 0, ?_, ?_⟩
  · intro i x
    have hi : τ i = τ 0 := eq_slotZero_of_slice_representations hS φ τ hτ i
    rw [← hi]
    exact hτ i x
  · intro i τ' hτ'
    apply LinearMap.ext
    intro a
    obtain ⟨x, hx⟩ := singleContraction4_surjective hS i a
    rw [← hx]
    have heq : τ i = τ 0 := eq_slotZero_of_slice_representations hS φ τ hτ i
    exact ((hτ' x).symm.trans (hτ i x)).trans
      (congrArg (fun L : M2 F →ₗ[F] F => L (singleContraction4 α i x)) heq)

end Zpd.FZPDM2.SliceAgreement
