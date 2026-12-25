import Research.Zpd.Dim8Defects

/-!
# `M₂(F)` is two-sided zero product determined

This file derives `IsTwoSidedZPDAlgebra F (Matrix (Fin 2) (Fin 2) F)` from the
explicit nine-dimensional zero-product tensor certificate in `Dim8Defects`.
-/

open scoped TensorProduct

namespace Zpd
namespace PaperDim8

/-- The commutator subspace of `M₂(F)` has dimension three over `F`. -/
lemma finrank_commutator_matrix2_field (F : Type*) [Field F] :
    Module.finrank F (ZpdPaper.commutatorSubspace F (Matrix (Fin 2) (Fin 2) F)) = 3 := by
  apply le_antisymm
  · have hle : Module.finrank F
        (ZpdPaper.commutatorSubspace F (Matrix (Fin 2) (Fin 2) F)) ≤
        Module.finrank F (LinearMap.ker (Dim8Defects.traceLin (F := F) (R := F))) :=
      Submodule.finrank_mono (Dim8Defects.commutator_le_ker_trace (F := F) (R := F))
    have hR : Module.finrank F F = 1 := Module.finrank_self F
    have hfin : Module.finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by
      rw [Module.finrank_matrix, Fintype.card_fin, hR]
    have hrange : LinearMap.range (Dim8Defects.traceLin (F := F) (R := F)) = ⊤ :=
      LinearMap.range_eq_top.mpr (Dim8Defects.traceLin_surjective (F := F) (R := F))
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (Dim8Defects.traceLin (F := F) (R := F))
    rw [hrange, finrank_top, hR, hfin] at hrn
    have hker : Module.finrank F
        (LinearMap.ker (Dim8Defects.traceLin (F := F) (R := F))) = 3 := by
      linarith
    exact hle.trans (le_of_eq hker)
  · have hinj := Dim8Defects.phi3_injective (F := F) (R := F)
    have hdom : Module.finrank F (F × F × F) = 3 := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    have hrange : Module.finrank F
        (LinearMap.range (Dim8Defects.phi3 (F := F) (R := F))) = 3 := by
      rw [LinearMap.finrank_range_of_inj hinj, hdom]
    have hle' : Module.finrank F
        (LinearMap.range (Dim8Defects.phi3 (F := F) (R := F))) ≤
        Module.finrank F (ZpdPaper.commutatorSubspace F (Matrix (Fin 2) (Fin 2) F)) :=
      Submodule.finrank_mono (Dim8Defects.phi3_range_le_comm (F := F) (R := F))
    exact le_trans (le_of_eq hrange.symm) hle'

/-- `dim ker T_{M₂(F)} = 4² - 4 - 3 = 9`. -/
lemma matrix2_finrank_ker_TA (F : Type*) [Field F] :
    Module.finrank F
      (LinearMap.ker (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) F))) = 9 := by
  have h := ZpdPaper.lem_rank_identity (F := F) (A := Matrix (Fin 2) (Fin 2) F)
  dsimp only at h
  have hfin : Module.finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  rw [hfin, finrank_commutator_matrix2_field] at h
  exact h.2

/-- The nine vectors from `Dim8Defects`, bundled into `W₀(M₂(F))`. -/
noncomputable def m2Vec9 (F : Type*) [Field F] :
    Fin 9 → ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) F) :=
  fun i => ⟨Dim8Defects.bVec (F := F) i, Dim8Defects.bVec_mem_W0 (F := F) i⟩

lemma m2Vec9_linearIndependent (F : Type*) [Field F] :
    LinearIndependent F (m2Vec9 F) := by
  apply LinearIndependent.of_comp (ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) F)).subtype
  have hfun : ((ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) F)).subtype ∘ m2Vec9 F)
      = Dim8Defects.bVec (F := F) := by
    funext i
    rfl
  rw [hfun]
  exact Dim8Defects.bVec_linearIndependent (F := F)

lemma finrank_W0_matrix2_ge (F : Type*) [Field F] :
    9 ≤ Module.finrank F (ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) F)) := by
  have hfr : Module.finrank F
      (Matrix (Fin 2) (Fin 2) F ⊗[F] Matrix (Fin 2) (Fin 2) F) = 16 := by
    rw [Module.finrank_tensorProduct, Module.finrank_matrix, Module.finrank_self]
    norm_num
  have hfin_tensor : Module.Finite F
      (Matrix (Fin 2) (Fin 2) F ⊗[F] Matrix (Fin 2) (Fin 2) F) :=
    Module.finite_of_finrank_pos (by rw [hfr]; norm_num)
  haveI := hfin_tensor
  have h := (m2Vec9_linearIndependent F).fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact h

/-- `M₂(F)` is two-sided zero product determined. -/
theorem matrix2_isTwoSidedZPDAlgebra (F : Type*) [Field F] :
    IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) F) := by
  rw [ZpdPaper.lem_two_sided_criterion]
  have hle : ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) F) ≤
      LinearMap.ker (ZpdPaper.TA F (Matrix (Fin 2) (Fin 2) F)) :=
    Z2TwoSided_le_ker_twoSidedMulMap (K := F) (A := Matrix (Fin 2) (Fin 2) F)
  have hge := finrank_W0_matrix2_ge F
  have hup := Submodule.finrank_mono hle
  rw [matrix2_finrank_ker_TA F] at hup
  have hfr : Module.finrank F (ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) F)) = 9 :=
    le_antisymm hup hge
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, matrix2_finrank_ker_TA F])

end PaperDim8
end Zpd
