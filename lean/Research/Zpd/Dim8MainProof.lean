/-!
# Main census proof for eight-dimensional non-split algebras

This file assembles the forward main census and the cardinal count from the
block exclusion lemmas and the semisimple quotient dichotomy.
-/

import Research.Zpd.Dim8FactorReduction
import Research.Zpd.Dim8BlocksForward
import Research.Zpd.Dim8BlocksMain
import Research.Zpd.Dim8BlocksHigh
import Research.Zpd.Dim8CensusCounting

open scoped TensorProduct
open LinearMap
open Zpd
open Zpd.Dim8BlocksFwd
open Zpd.Dim8BlocksMain
open Zpd.Dim8BlocksHigh

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u

namespace Zpd
namespace Dim8MainProof

noncomputable section

variable {F : Type u} [Field F]

private lemma jacobson_eq_bot_of_quotient_finrank
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 8)
    (hSdim : Module.finrank F (A ⧸ Ring.jacobson A) = 8) :
    Ring.jacobson A = ⊥ := by
  have h := finrank_jacobson_add_finrank_quotient (F := F) (A := A)
  rw [hSdim, hdim] at h
  have hJ0 : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) = 0 := by
    exact Nat.add_right_cancel (h.trans (Nat.zero_add 8).symm)
  apply eq_bot_iff.mpr
  intro z hz
  rw [Ideal.mem_bot]
  by_contra hz0
  have h1 := one_le_finrank_of_mem_ne_zero
    (W := idealSubmoduleF (F := F) (Ring.jacobson A)) hz hz0
  rw [hJ0] at h1
  norm_num at h1

private lemma algEquiv_quotient_bot_of_jacobson_eq_bot
    {A : Type u} [Ring A] [Algebra F A]
    (hJ : Ring.jacobson A = ⊥) :
    Nonempty (A ≃ₐ[F] (A ⧸ Ring.jacobson A)) := by
  classical
  let J : Ideal A := Ring.jacobson A
  let q : A →ₐ[F] (A ⧸ J) := Ideal.Quotient.mkₐ F J
  have hkerq : RingHom.ker (q : A →+* (A ⧸ J)) = J :=
    Ideal.Quotient.mkₐ_ker F J
  have hqinj : Function.Injective q := by
    intro a b hab
    have hsub : a - b ∈ J := by
      have hmem : a - b ∈ RingHom.ker (q : A →+* (A ⧸ J)) := by
        rw [RingHom.mem_ker]
        change q (a - b) = 0
        rw [map_sub, hab, sub_self]
      rwa [hkerq] at hmem
    rw [show J = (⊥ : Ideal A) from hJ] at hsub
    have hzero : a - b = 0 := Ideal.mem_bot.mp hsub
    exact sub_eq_zero.mp hzero
  exact ⟨AlgEquiv.ofBijective q ⟨hqinj, Ideal.Quotient.mkₐ_surjective F J⟩⟩

private lemma isTwoSidedZPDS_of_prod_block
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 8)
    (hS : Nonempty ((A ⧸ Ring.jacobson A) ≃ₐ[F]
      (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F))) :
    IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  classical
  obtain ⟨eS⟩ := hS
  have hSdim : Module.finrank F (A ⧸ Ring.jacobson A) = 8 := by
    have hM : Module.finrank F
        (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) = 8 := by
      rw [Module.finrank_prod, Module.finrank_matrix]
      simp only [Fintype.card_fin, Module.finrank_self]
    rw [eS.toLinearEquiv.finrank_eq, hM]
  have hJ := jacobson_eq_bot_of_quotient_finrank (F := F) hdim hSdim
  obtain ⟨eAS⟩ := algEquiv_quotient_bot_of_jacobson_eq_bot (F := F) hJ
  have hM2 : IsTwoSidedZPDAlgebra (K := F)
      (A := Matrix (Fin 2) (Fin 2) F) :=
    Zpd.MixedAux.matrix_isTwoSidedZPDAlgebra_field
  have hProd : IsTwoSidedZPDAlgebra (K := F) (A := _ × _) :=
    (ZpdPaper.thm_product_2zpd (F := F)
      (A := Matrix (Fin 2) (Fin 2) F) (B := Matrix (Fin 2) (Fin 2) F)).mp
      ⟨hM2, hM2⟩
  have hS2 : IsTwoSidedZPDAlgebra (K := F) (A := A ⧸ Ring.jacobson A) :=
    Dim8Aux.isTwoSidedZPDAlgebra_of_algEquiv eS.symm hProd
  exact Dim8Aux.isTwoSidedZPDAlgebra_of_algEquiv eAS.symm hS2

private lemma block_quotient_ker_surj
    {A : Type u} [Ring A] [Algebra F A] {t : ℕ}
    (eS : (A ⧸ Ring.jacobson A) ≃ₐ[F] BlockQuot F t) :
    let π0 : A →ₐ[F] (A ⧸ Ring.jacobson A) := Ideal.Quotient.mkₐ F (Ring.jacobson A)
    let π : A →ₐ[F] BlockQuot F t := eS.toAlgHom.comp π0
    Function.Surjective π ∧ RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A := by
  intro π0 π
  constructor
  · intro b
    obtain ⟨s, hs⟩ := eS.surjective b
    obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective F (Ring.jacobson A) s
    refine ⟨a, ?_⟩
    change eS (π0 a) = b
    rw [ha]
    exact hs
  · ext a
    rw [RingHom.mem_ker]
    constructor
    · intro h
      have h' : eS (π0 a) = 0 := h
      have h0 : π0 a = 0 := by
        apply eS.injective
        simpa only [map_zero] using h'
      have hmem : a ∈ RingHom.ker (π0 : A →+* (A ⧸ Ring.jacobson A)) := by
        rw [RingHom.mem_ker]
        exact h0
      rwa [Ideal.Quotient.mkₐ_ker F (Ring.jacobson A)] at hmem
    · intro ha
      have hmem : a ∈ RingHom.ker (π0 : A →+* (A ⧸ Ring.jacobson A)) := by
        rwa [Ideal.Quotient.mkₐ_ker F (Ring.jacobson A)]
      rw [RingHom.mem_ker] at hmem
      change eS (π0 a) = 0
      have h0 : (π0 a : A ⧸ Ring.jacobson A) = 0 := hmem
      rw [h0, map_zero]

theorem mainCensusForward_proof :
    ZpdPaper.CensusCounting.MainCensusForward F := by
  intro x
  let A := x.carrier
  letI : Ring A := x.ring
  letI : Algebra F A := x.algebra
  letI : FiniteDimensional F A := x.finite
  have hdim : Module.finrank F A = 8 := x.finrank_eq
  have hzpd : IsZPDAlgebra (K := F) (A := A) := x.hzpd
  have hnot2 : ¬ IsTwoSidedZPDAlgebra (K := F) (A := A) := x.hnot2
  have hns := x.hnonsplit
  let J : Ideal A := Ring.jacobson A
  let S := A ⧸ J
  have hzpdS : IsZPDAlgebra (K := F) (A := S) :=
    ZpdPaper.thm_quotient_zpd (F := F) (A := A) (B := S)
      (Ideal.Quotient.mkₐ F J) (Ideal.Quotient.mkₐ_surjective F J) hzpd
  have hSss : ZpdPaper.IsSemisimpleAlgebra F S :=
    ZpdPaper.lem_quotient_semisimple (F := F) (A := A)
  haveI : IsSemisimpleRing S := hSss
  obtain ⟨n, D, d, instD, instAlg, instFin, hd, ⟨eWA⟩⟩ :=
    (ZpdPaper.thm_wedderburn_artin (F := F) (A := S)).mp hSss
  letI : ∀ i, DivisionRing (D i) := instD
  letI : ∀ i, Algebra F (D i) := instAlg
  letI : ∀ i, Module.Finite F (D i) := instFin
  letI : ∀ i, NeZero (d i) := hd
  have hdimS_le : Module.finrank F S ≤ 8 := by
    have h := finrank_jacobson_add_finrank_quotient (F := F) (A := A)
    rw [hdim] at h
    rw [← h]
    exact Nat.le_add_left _ _
  rcases Dim8Factor.semisimple_quotient_dichotomy (F := F) (S := S)
      hdimS_le hzpdS hns n D d hd eWA with hQuad | hProd | ⟨t, ht4, ⟨eS⟩⟩
  · -- simple branch
    obtain ⟨L, hFieldL, hAlgL, hLdim, ⟨eSL⟩⟩ := hQuad
    letI : Field L := hFieldL
    letI : Algebra F L := hAlgL
    haveI : FiniteDimensional F L :=
      FiniteDimensional.of_finrank_pos (by rw [hLdim]; norm_num)
    haveI : Module.Free F L := Module.Free.of_divisionRing F L
    haveI : Algebra.IsQuadraticExtension F L := ⟨hLdim⟩
    have hMLdim : Module.finrank F (Matrix (Fin 2) (Fin 2) L) = 8 := by
      rw [Module.finrank_matrix, hLdim]
      simp only [Fintype.card_fin]
    have hSdim : Module.finrank F S = 8 := by
      rw [eSL.toLinearEquiv.finrank_eq, hMLdim]
    have hJbot : J = ⊥ := jacobson_eq_bot_of_quotient_finrank (F := F) hdim hSdim
    obtain ⟨eAS⟩ := algEquiv_quotient_bot_of_jacobson_eq_bot (F := F) hJbot
    have eAML : A ≃ₐ[F] Matrix (Fin 2) (Fin 2) L := eAS.trans eSL
    have hnot2L : ¬ IsTwoSidedZPDAlgebra (K := F)
        (A := Matrix (Fin 2) (Fin 2) L) := by
      intro h2
      exact hnot2 (Dim8Aux.isTwoSidedZPDAlgebra_of_algEquiv eAML.symm h2)
    have hnotsep : ¬ Algebra.IsSeparable F L := by
      intro hsep
      exact hnot2L ((ZpdSep.paper_prop_simple_twoSided_iff (F := F) (L := L)).mpr hsep)
    have hpure : IsPurelyInseparable F L := by
      rcases Zpd.quadratic_dichotomy (F := F) (L := L) with hsep | hbr
      · exact (hnotsep hsep).elim
      · obtain ⟨_, _, _, _, _, _, hp⟩ := hbr
        exact hp
    refine Or.inr ⟨L, inferInstance, inferInstance, ?_⟩
    exact ⟨⟨hLdim, hpure⟩, ⟨eAML⟩⟩
  · -- product M₂ × M₂ branch contradicts non-2-zpd
    exact absurd (isTwoSidedZPDS_of_prod_block (F := F) hdim hProd) hnot2
  · -- M₂(F) × F^t branch
    let π0 : A →ₐ[F] S := Ideal.Quotient.mkₐ F J
    let π : A →ₐ[F] BlockQuot F t := eS.toAlgHom.comp π0
    have hπdata := block_quotient_ker_surj (F := F) eS
    obtain ⟨hπsurj, hπker⟩ := hπdata
    by_cases ht0 : t = 0
    · subst ht0
      have hS0 : Nonempty (S ≃ₐ[F] BlockQuot F 0) := ⟨eS⟩
      have hπsurj0 : Function.Surjective π := hπsurj
      have hπker0 : RingHom.ker (π : A →+* BlockQuot F 0) = Ring.jacobson A := hπker
      have hnil : ∀ y ∈ RingHom.ker (π : A →+* BlockQuot F 0), IsNilpotent y := by
        intro y hy
        have hyJ : y ∈ J := by rwa [hπker0] at hy
        have hJnil : IsNilpotent J :=
          (ZpdPaper.thm_radical_nilpotent (F := F) (A := A)).1
        rcases hJnil with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have hp : y ^ m ∈ J ^ m := Ideal.pow_mem_pow hyJ m
        simpa [hm] using hp
      obtain ⟨σ, hσ⟩ := Zpd.Dim8Blocks.exists_section_of_algHom (F := F) (ι := Fin 0)
        π hπsurj0 hnil
      have hπσ : ∀ b, π (σ b) = b := by
        intro b
        exact congrFun (congrArg DFunLike.coe hσ) b
      have hSdata : Nonempty (S ≃ₐ[F] BlockQuot F 0) := ⟨eS⟩
      have hJdata : Module.finrank F (idealSubmoduleF (F := F) J) + (4 + 0) = 8 :=
        finrank_jacobson_eq_of_blockQuot (F := F) hdim hSdata
      have hD8 := t0_d8_of_section (F := F) σ π hπσ hπker0 hdim
      exact Or.inl hD8
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      have hJeq : Module.finrank F (idealSubmoduleF (F := F) J) + (4 + t) = 8 :=
        finrank_jacobson_eq_of_blockQuot (F := F) hdim ⟨eS⟩
      have hnil : ∀ y ∈ RingHom.ker (π : A →+* BlockQuot F t), IsNilpotent y := by
        intro y hy
        have hyJ : y ∈ J := by rwa [hπker] at hy
        have hJnil : IsNilpotent J :=
          (ZpdPaper.thm_radical_nilpotent (F := F) (A := A)).1
        rcases hJnil with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have hp : y ^ m ∈ J ^ m := Ideal.pow_mem_pow hyJ m
        simpa [hm] using hp
      obtain ⟨σ, hσ⟩ := Zpd.Dim8Blocks.exists_section_of_algHom (F := F) (ι := Fin t)
        π hπsurj hnil
      have hπσ : ∀ b, π (σ b) = b := by
        intro b
        exact congrFun (congrArg DFunLike.coe hσ) b
      have hfalse := block_high_t_false (F := F) σ π hπσ hπker hzpd hnot2 hJeq ht1 ht4
      exact hfalse.elim

theorem counts_proof :
    Cardinal.mk (ZpdPaper.CensusCounting.FailureClass F) =
      1 + Cardinal.lift.{u + 1} (ZpdPaper.Counting.NFAll F) :=
  ZpdPaper.CensusCounting.card_failureClass_of_mainCensusForward
    (F := F) mainCensusForward_proof

end

end Dim8MainProof
end Zpd
