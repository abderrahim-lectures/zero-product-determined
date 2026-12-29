import Research.Zpd.F2CoreZeroSpan
import Research.Zpd.F2TraceZeroCore
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Semantic core and 81-row completions are equivalent

A full coded zero-row span contains an 81-element linearly independent
subfamily.  Reindexing its vectors by `Fin 81` gives a nonsingular square
matrix, whose nonsingular inverse is a left inverse.  Thus the explicit
`CoreCompletion` interface carries exactly the semantic `CoreLemma4` content.
For odd coefficient sum this is also exactly binary positivity.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000

namespace Zpd.FzpdM2.F2CoreTransport

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.CoreNotEnough
open Zpd.FzpdM2.F2UniversalCore
open Zpd.FzpdM2.F2TraceZeroCore

local notation "F2" => ZMod 2

/-- Linear precomposition from the 81 displayed coordinates to tensor tuples. -/
noncomputable def coordReindex : (Fin 81 → F2) →ₗ[F2] TensorCoords where
  toFun v σ := v (triEquiv.symm σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The displayed base-3 enumeration undoes the inverse tensor equivalence. -/
lemma triTuple_triEquiv_symm (σ : TensorIdx) :
    triTuple (triEquiv.symm σ) = σ := by
  exact triEquiv.apply_symm_apply σ

/-- The coordinate space spanned by all coded zero rows has dimension 81. -/
lemma finrank_span_codedZeroRows (α : P4c F2) (hcore : CoreLemma4 α) :
    Module.finrank F2 (Submodule.span F2 (codedZeroRows α)) = 81 := by
  have hspan : Submodule.span F2 (codedZeroRows α) = ⊤ :=
    span_codedZeroRows α hcore
  have hcard : Fintype.card TensorIdx = 81 := by
    change 3 ^ 4 = 81
    rfl
  calc
    Module.finrank F2 (Submodule.span F2 (codedZeroRows α)) =
        Module.finrank F2 TensorCoords := by rw [hspan, finrank_top]
    _ = Fintype.card TensorIdx := Module.finrank_fintype_fun_eq_card F2
    _ = 81 := hcard

/-- A semantic core certificate yields an explicit 81-row completion. -/
theorem nonempty_coreCompletion_of_core (α : P4c F2) (hcore : CoreLemma4 α) :
    Nonempty (CoreCompletion α) := by
  classical
  obtain ⟨f, hfmem, _hfspan, hflin⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq F2 (codedZeroRows α)
  have hdim := finrank_span_codedZeroRows α hcore
  let f81 : Fin 81 → TensorCoords := fun i => f (Fin.cast hdim.symm i)
  have hf81mem : ∀ i, f81 i ∈ codedZeroRows α := by
    intro i
    exact hfmem (Fin.cast hdim.symm i)
  have hf81lin : LinearIndependent F2 f81 := by
    apply hflin.comp (fun i : Fin 81 => Fin.cast hdim.symm i)
    intro i j hij
    exact Fin.cast_injective hdim.symm hij
  simp only [codedZeroRows, Set.mem_ofPred_eq] at hf81mem
  choose Z hZzero hZrow using hf81mem
  let minor : Matrix (Fin 81) (Fin 81) F2 :=
    fun i q => f81 i (triTuple q)
  have hcomp : (coordReindex ∘ minor.row) = f81 := by
    funext i σ
    change f81 i (triTuple (triEquiv.symm σ)) = f81 i σ
    rw [triTuple_triEquiv_symm]
  have hrows : LinearIndependent F2 minor.row := by
    apply LinearIndependent.of_comp coordReindex
    rw [hcomp]
    exact hf81lin
  have hdet : minor.det ≠ 0 := by
    apply Matrix.nonsingular_iff_det_ne_zero.mp
    exact Matrix.Nonsingular.of_linearIndependent_row hrows
  have hunit : IsUnit minor.det := isUnit_iff_ne_zero.mpr hdet
  let C : CoreCompletion α := {
    Z := Z
    minor := minor
    left := minor⁻¹
    zero := hZzero
    minor_def := by
      intro i q
      exact congrFun (hZrow i) (triTuple q)
    leftInverse := Matrix.nonsing_inv_mul minor hunit
  }
  exact ⟨C⟩

/-- Explicit 81-row completions and the semantic core condition are equivalent. -/
theorem nonempty_coreCompletion_iff_core (α : P4c F2) :
    Nonempty (CoreCompletion α) ↔ CoreLemma4 α := by
  constructor
  · intro hC
    obtain ⟨C⟩ := hC
    exact coreLemma4_of_completion α C
  · exact nonempty_coreCompletion_of_core α

/-- The odd-sum completion family is exactly the odd-sum semantic core family. -/
theorem oddSumCoreCertificates_iff_core :
    OddSumCoreCertificates ↔
      ∀ α : P4c F2, sum4 α ≠ 0 → CoreLemma4 α := by
  constructor
  · intro h α hS
    obtain ⟨C⟩ := h α hS
    exact coreLemma4_of_completion α C
  · intro h α hS
    exact nonempty_coreCompletion_of_core α (h α hS)

/-- The odd-sum completion family is also exactly odd-sum binary positivity. -/
theorem oddSumCoreCertificates_iff_positive :
    OddSumCoreCertificates ↔
      ∀ α : P4c F2, sum4 α ≠ 0 → IsFZPD4 α := by
  constructor
  · intro h α hS
    obtain ⟨C⟩ := h α hS
    exact isFZPD4_of_sum4_ne_of_completion hS C
  · intro h α hS
    apply nonempty_coreCompletion_of_core
    exact (Zpd.FzpdM2.Final.paper_thm_core_reduction (F := F2) α hS).mp (h α hS)

end Zpd.FzpdM2.F2CoreTransport
