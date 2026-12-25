import Research.Zpd.Dim8T2Wrappers
import Research.Zpd.Dim8T3Class
import Research.Zpd.Dim8BlocksSemisimple
import Research.Zpd.Dim8BlocksEven
import Research.Zpd.Dim8T1Zpd
import Research.Zpd.Dim8Defects
import Research.Zpd.Dim8SplitLift
import Research.Zpd.Dim8BlockModelsExtra
import Research.Zpd.Dim8BlocksMain
import Research.Zpd.Dim8BlocksHigh

/-!
# Forward eight-class classification for Proposition `prop:blocks`

This module assembles the exact model isomorphisms for every stratum
`S = A/J ≅ M₂(F) × F^t` (`0 ≤ t ≤ 4`) and `S ≅ M₂(F) × M₂(F)` of
Proposition `prop:blocks` of `papers/zpd-dim8-nonsplit.tex`.
-/

open scoped RightActions
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

universe u v

namespace Zpd
namespace Dim8BlocksClassification

open Dim8BlocksFwd Dim8BlocksMain Dim8BlocksHigh Dim8BlockModels Dim8BlockInvariants
open Dim8SplitExtension Dim8LoopSupport Dim8T2Classification
open Dim8BlockRelabel Dim8BlocksSemisimple Dim8T3 Dim8TriMixedOp Dim8BlocksEven

noncomputable section

variable {F : Type u} [Field F]

/-! ## The eight explicit models -/

/-- The eight isomorphism classes of Table 3.1.  The fifth model is the
explicit row-vector presentation `TriM2OpExt F` of the opposite of
`Tri(M₂(F), F², F) × F`. -/
def BlockClasses (F : Type u) [Field F] (A : Type u) [Ring A] [Algebra F A] : Prop :=
  (Nonempty (A ≃ₐ[F] (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F))) ∨
  (Nonempty (A ≃ₐ[F] BlockQuot F 4)) ∨
  (Nonempty (A ≃ₐ[F] T2Block F)) ∨
  (Nonempty (A ≃ₐ[F] (Dim8BlockModels.TriM2 F × F))) ∨
  (Nonempty (A ≃ₐ[F] TriM2OpExt F)) ∨
  (Nonempty (A ≃ₐ[F] (Matrix (Fin 2) (Fin 2) F × BParallel F))) ∨
  (Nonempty (A ≃ₐ[F] (Matrix (Fin 2) (Fin 2) F × A4 F))) ∨
  (Nonempty (A ≃ₐ[F] (Models.D8 F)))

/-! ## Quotient and section helpers -/

lemma quotient_equiv_of_section {A : Type u} [Ring A] [Algebra F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) (π : A →ₐ[F] BlockQuot F t)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A) :
    Nonempty ((A ⧸ Ring.jacobson A) ≃ₐ[F] BlockQuot F t) := by
  classical
  let J : Ideal A := Ring.jacobson A
  have hπsurj : Function.Surjective π := fun b => ⟨σ b, hπσ b⟩
  let e1 : (A ⧸ RingHom.ker (π : A →+* BlockQuot F t)) ≃ₐ[F] BlockQuot F t :=
    Ideal.quotientKerAlgEquivOfSurjective (f := π) hπsurj
  let e2 : (A ⧸ J) ≃ₐ[F] (A ⧸ RingHom.ker (π : A →+* BlockQuot F t)) :=
    Ideal.quotientEquivAlgOfEq F hker.symm
  exact ⟨e2.trans e1⟩

lemma jacobson_finrank_eq_of_section {A : Type u} [Ring A] [Algebra F A]
    [FiniteDimensional F A] {t : ℕ} (hdim : Module.finrank F A = 8)
    (σ : BlockQuot F t →ₐ[F] A) (π : A →ₐ[F] BlockQuot F t)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A) :
    Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + t) = 8 :=
  finrank_jacobson_eq_of_blockQuot (F := F) hdim
    (quotient_equiv_of_section (F := F) σ π hπσ hker)

/-! ## The `t = 1` stratum is empty -/

lemma block_t1_zpd_false
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 1 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 1)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 1) = Ring.jacobson A)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) +
      (4 + 1) = 8) : False := by
  apply block_t1_false_of_cross_ne_three (F := F) σ π hπσ hker hzpd hJeq 0
  · exact finrank_peirceSub_blockComp_none_some_ne_three (F := F) σ
      (Ring.jacobson A) 0
  · exact finrank_peirceSub_blockComp_some_none_ne_three (F := F) σ
      (Ring.jacobson A) 0

/-! ## The four `t = 2` model outcomes -/

/-- Every zpd `t = 2` stratum is one of the four Table 3.1 models. -/
lemma block_t2_models_of_section
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hdim : Module.finrank F A = 8)
    (hzpd : IsZPDAlgebra (K := F) (A := A)) :
    Nonempty (A ≃ₐ[F] (Dim8BlockModels.TriM2 F × F)) ∨
    Nonempty (A ≃ₐ[F] TriM2OpExt F) ∨
    Nonempty (A ≃ₐ[F] (Matrix (Fin 2) (Fin 2) F × BParallel F)) ∨
    Nonempty (A ≃ₐ[F] (Matrix (Fin 2) (Fin 2) F × A4 F)) := by
  classical
  let J : Ideal A := Ring.jacobson A
  have hJeq : Module.finrank F (idealSubmoduleF (F := F) J) + (4 + 2) = 8 :=
    jacobson_finrank_eq_of_section (F := F) hdim σ π hπσ hker
  have hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2 := by
    have h := hJeq
    norm_num at h
    exact h
  have hJ2 : Ring.jacobson A * Ring.jacobson A = ⊥ :=
    block_t2_radical_sq_eq_bot (F := F) σ π hπσ hker hzpd hJeq
  have hcases := block_t2_support_cases (F := F) σ π hπσ hker hzpd hJeq
  rcases hcases with ⟨i, hc, hz⟩ | ⟨i, hc, hz⟩ | ⟨i, j, hij, hc, hz⟩ |
    ⟨i, j, hij, h1, h2, hz⟩
  · left
    apply t2_triM2_of_section (F := F) σ π hπσ hker hdim hJ2 hJdim
    · simpa only [cornerDim, blockPeirce] using hc
    · intro a b hab
      simpa only [cornerDim, blockPeirce] using hz a b hab
  · right; left
    apply t2_triM2OpExt_of_section (F := F) σ π hπσ hker hdim hJ2 hJdim
    · simpa only [cornerDim, blockPeirce] using hc
    · intro a b hab
      simpa only [cornerDim, blockPeirce] using hz a b hab
  · right; right; left
    apply t2_bpar_of_section (F := F) σ π hπσ hker hdim hJ2 hJdim hij
    · simpa only [cornerDim, blockPeirce] using hc
    · intro a b hab
      simpa only [cornerDim, blockPeirce] using hz a b hab
  · right; right; right
    apply t2_a4_of_section (F := F) σ π hπσ hker hdim hJ2 hJdim hij
    · simpa only [cornerDim, blockPeirce] using h1
    · simpa only [cornerDim, blockPeirce] using h2
    · intro a b hab0 hab1
      simpa only [cornerDim, blockPeirce] using hz a b hab0 hab1

/-! ## The classification from a split section of `M₂(F) × F^t` -/

theorem block_classification_of_section
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    {t : ℕ} (ht4 : t ≤ 4)
    (σ : BlockQuot F t →ₐ[F] A) (π : A →ₐ[F] BlockQuot F t)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A)
    (hdim : Module.finrank F A = 8)
    (hzpd : IsZPDAlgebra (K := F) (A := A)) :
    BlockClasses F A := by
  interval_cases t
  · -- t = 0
    obtain ⟨e⟩ := t0_d8_of_section (F := F) σ π hπσ hker hdim
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e⟩))))))
  · -- t = 1
    have hJeq : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) +
        (4 + 1) = 8 :=
      jacobson_finrank_eq_of_section (F := F) hdim σ π hπσ hker
    exact (block_t1_zpd_false (F := F) σ π hπσ hker hzpd hJeq).elim
  · -- t = 2
    rcases block_t2_models_of_section (F := F) σ π hπσ hker hdim hzpd with
      h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · -- t = 3
    obtain ⟨e⟩ := block_t3_of_section_t2Block (F := F) σ π hπσ hker hzpd hdim
    exact Or.inr (Or.inr (Or.inl ⟨e⟩))
  · -- t = 4
    obtain ⟨hS⟩ := quotient_equiv_of_section (F := F) σ π hπσ hker
    obtain ⟨e⟩ := t4_blockQuot_of_quotient (F := F) hdim ⟨hS⟩
    exact Or.inr (Or.inl ⟨e⟩)

/-! ## The semisimple product branch and the paper proposition -/

theorem block_classification_of_prod
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 8)
    (hS : Nonempty ((A ⧸ Ring.jacobson A) ≃ₐ[F]
      (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F))) :
    BlockClasses F A :=
  Or.inl (matrix2_prod_matrix2_of_quotient (F := F) hdim hS)

/-- Forward direction of Proposition `prop:blocks`: an eight-dimensional zpd
algebra whose quotient contains `M₂(F)` is one of the eight Table 3.1
classes. -/
theorem prop_blocks_forward
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 8)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hS : (∃ t : ℕ, t ≤ 4 ∧
        Nonempty ((A ⧸ Ring.jacobson A) ≃ₐ[F] BlockQuot F t)) ∨
      Nonempty ((A ⧸ Ring.jacobson A) ≃ₐ[F]
        (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F))) :
    BlockClasses F A := by
  classical
  rcases hS with ⟨t, ht4, ⟨eS⟩⟩ | hprod
  · let J : Ideal A := Ring.jacobson A
    let π0 : A →ₐ[F] (A ⧸ J) := Ideal.Quotient.mkₐ F J
    let π : A →ₐ[F] BlockQuot F t := eS.toAlgHom.comp π0
    have hπsurj : Function.Surjective π := by
      intro b
      obtain ⟨s, hs⟩ := eS.surjective b
      obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective F J s
      refine ⟨a, ?_⟩
      change eS (π0 a) = b
      rw [ha]
      exact hs
    have hπker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A := by
      ext a
      rw [RingHom.mem_ker]
      constructor
      · intro h
        have h' : eS (π0 a) = 0 := h
        have h0 : π0 a = 0 := by
          apply eS.injective
          simpa only [map_zero] using h'
        have hmem : a ∈ RingHom.ker (π0 : A →+* (A ⧸ J)) := by
          rw [RingHom.mem_ker]
          exact h0
        rwa [Ideal.Quotient.mkₐ_ker F J] at hmem
      · intro ha
        have hmem : a ∈ RingHom.ker (π0 : A →+* (A ⧸ J)) := by
          rwa [Ideal.Quotient.mkₐ_ker F J]
        rw [RingHom.mem_ker] at hmem
        have h0 : π0 a = 0 := hmem
        change eS (π0 a) = 0
        rw [h0, map_zero]
    have hnil : ∀ y ∈ RingHom.ker (π : A →+* BlockQuot F t), IsNilpotent y := by
      intro y hy
      have hyJ : y ∈ J := by rwa [hπker] at hy
      have hJnil : IsNilpotent J :=
        (ZpdPaper.thm_radical_nilpotent (F := F) (A := A)).1
      rcases hJnil with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hp : y ^ m ∈ J ^ m := Ideal.pow_mem_pow hyJ m
      simpa [hm] using hp
    obtain ⟨σ, hσ⟩ := Dim8Blocks.exists_section_of_algHom (F := F) (ι := Fin t)
      π hπsurj hnil
    have hπσ : ∀ b, π (σ b) = b := by
      intro b
      exact congrFun (congrArg DFunLike.coe hσ) b
    exact block_classification_of_section (F := F) ht4 σ π hπσ hπker hdim hzpd
  · exact block_classification_of_prod (F := F) hdim hprod

/-! ## The model table: seven 2-zpd classes and the defect of `D₈` -/

/-- The seven non-`D₈` models of Table 3.1 are all two-sided zero product
determined. -/
theorem block_models_seven_twoSided :
    IsTwoSidedZPDAlgebra (K := F)
        (A := Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) ∧
      IsTwoSidedZPDAlgebra (K := F) (A := BlockQuot F 4) ∧
      IsTwoSidedZPDAlgebra (K := F) (A := T2Block F) ∧
      IsTwoSidedZPDAlgebra (K := F) (A := Dim8BlockModels.TriM2 F × F) ∧
      IsTwoSidedZPDAlgebra (K := F) (A := TriM2OpExt F) ∧
      IsTwoSidedZPDAlgebra (K := F)
        (A := Matrix (Fin 2) (Fin 2) F × BParallel F) ∧
      IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) F × A4 F) := by
  refine ⟨matrix2_prod_matrix2_isTwoSidedZPDAlgebra (F := F),
    matrix2_prod_pi4_isTwoSidedZPDAlgebra (F := F),
    ?_, triM2_prod_field_isTwoSidedZPDAlgebra (F := F),
    triM2OpExt_isTwoSidedZPDAlgebra (F := F),
    matrix2_prod_BParallel_isTwoSidedZPDAlgebra (F := F),
    matrix2_prod_A4_isTwoSidedZPDAlgebra (F := F)⟩
  simpa only [T2Block] using matrix2_prod_T2_prod_field_isTwoSidedZPDAlgebra (F := F)

/-- `D₈` is not 2-zpd and has defect one. -/
theorem block_models_d8_defect :
    ¬ IsTwoSidedZPDAlgebra (K := F) (A := Models.D8 F) ∧
      ZpdPaper.delta F (Models.D8 F) = 1 := by
  obtain ⟨-, -, -, hdelta⟩ := Dim8Defects.thm_d8_data (F := F)
  exact ⟨Models.D8_not_isTwoSidedZPDAlgebra F, hdelta⟩

end
end Dim8BlocksClassification
end Zpd
