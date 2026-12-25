import Research.Zpd.Dim8FactorReduction
import Research.Zpd.Dim8Mixed
import Research.Zpd.Dim8Loop
import Research.Zpd.Dim8SplitLift
import Research.Zpd.Dim8CensusExistence
import Research.Zpd.Dim8WedderburnMalcev
import Research.Zpd.Dim8Transport
import Research.Zpd.Dim8BlocksForward

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u v

namespace Zpd
open Dim8BlocksFwd
namespace Dim8BlocksMain

noncomputable section

variable {F : Type u} [Field F]

/-! ## Small finite-sum arithmetic helpers -/

lemma sum_le_total {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ)
    (i : ι) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)

lemma eq_zero_of_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) (hsum : ∑ j, f j = 0) (i : ι) : f i = 0 := by
  have h := sum_le_total f i
  rw [hsum] at h
  exact Nat.eq_zero_of_le_zero h

lemma sum_pair_le_total {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) {i j : ι} (hij : i ≠ j) : f i + f j ≤ ∑ k, f k := by
  have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => Nat.zero_le (f k))
  rw [Finset.sum_pair hij] at h
  exact h

lemma eq_zero_of_sum_eq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) {i j : ι} (hij : j ≠ i) (hsum : ∑ k, f k = f i) : f j = 0 := by
  have hle := sum_pair_le_total f hij
  rw [hsum] at hle
  have hle' : f j + f i ≤ 0 + f i := by simpa only [zero_add] using hle
  have hzero : f j ≤ 0 := Nat.le_of_add_le_add_right hle'
  exact Nat.eq_zero_of_le_zero hzero

/-! ## Block component identities -/

lemma fieldOne_mul_fieldOne {t : ℕ} (i j : Fin t) :
    (fieldOne (F := F) t i : Fin t → F) * fieldOne t j =
      if i = j then fieldOne t i else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    funext c
    simp only [Pi.mul_apply, fieldOne_apply]
    by_cases hc : c = i
    · subst hc
      simp only [if_true, mul_one]
    · simp only [if_neg hc, mul_zero]
  · rw [if_neg hij]
    funext c
    simp only [Pi.mul_apply, Pi.zero_apply, fieldOne_apply]
    by_cases hc : c = i
    · rw [hc]
      simp only [if_pos rfl, if_neg hij, mul_one, mul_zero]
    · simp only [if_neg hc, zero_mul]

lemma blockComp_cross_left {t : ℕ} (i : Fin t) (b : BlockQuot F t) :
    blockComp (F := F) t (some i) * b =
      (0, fieldOne (F := F) t i * b.2) := by
  apply Prod.ext
  · change (0 : Matrix (Fin 2) (Fin 2) F) * b.1 = 0
    exact zero_mul b.1
  · rfl

lemma blockComp_cross_right {t : ℕ} (i : Fin t) (b : BlockQuot F t) :
    b * blockComp (F := F) t (some i) =
      (0, b.2 * fieldOne (F := F) t i) := by
  apply Prod.ext
  · change b.1 * (0 : Matrix (Fin 2) (Fin 2) F) = 0
    exact mul_zero b.1
  · rfl

lemma blockComp_some_cross_left_zero {t : ℕ} (i : Fin t) (b : BlockQuot F t) :
    blockComp (F := F) t (some i) * b * (1 - blockComp (F := F) t (some i)) = 0 := by
  rw [blockComp_cross_left]
  have hsub : (1 : BlockQuot F t) - blockComp (F := F) t (some i) =
      ((1 : Matrix (Fin 2) (Fin 2) F), (1 : Fin t → F) - fieldOne (F := F) t i) := by
    apply Prod.ext
    · change (1 : Matrix (Fin 2) (Fin 2) F) - 0 = 1
      exact sub_zero 1
    · rfl
  rw [hsub]
  apply Prod.ext
  · change (0 : Matrix (Fin 2) (Fin 2) F) * 1 = 0
    exact zero_mul 1
  · change (fieldOne (F := F) t i * b.2) * ((1 : Fin t → F) - fieldOne t i) = 0
    funext c
    simp only [Pi.mul_apply, Pi.zero_apply, Pi.sub_apply, Pi.one_apply, fieldOne_apply]
    by_cases hc : c = i
    · rw [hc]
      simp [sub_self]
    · simp [hc]

lemma blockComp_some_cross_right_zero {t : ℕ} (i : Fin t) (b : BlockQuot F t) :
    (1 - blockComp (F := F) t (some i)) * b * blockComp (F := F) t (some i) = 0 := by
  rw [blockComp_cross_right]
  have hsub : (1 : BlockQuot F t) - blockComp (F := F) t (some i) =
      ((1 : Matrix (Fin 2) (Fin 2) F), (1 : Fin t → F) - fieldOne (F := F) t i) := by
    apply Prod.ext
    · change (1 : Matrix (Fin 2) (Fin 2) F) - 0 = 1
      exact sub_zero 1
    · rfl
  rw [hsub]
  apply Prod.ext
  · change (0 : Matrix (Fin 2) (Fin 2) F) = 0
    rfl
  · change (((1 : Fin t → F) - fieldOne (F := F) t i) * b.2) *
      fieldOne (F := F) t i = 0
    funext c
    simp only [Pi.mul_apply, Pi.zero_apply, Pi.sub_apply, Pi.one_apply, fieldOne_apply]
    by_cases hc : c = i
    · rw [hc]
      simp [sub_self]
    · simp [hc]

lemma blockComp_some_sandwich {t : ℕ} (i : Fin t) (b : BlockQuot F t) :
    blockComp (F := F) t (some i) * b * blockComp (F := F) t (some i) =
      b.2 i • blockComp (F := F) t (some i) := by
  rw [blockComp_cross_left]
  change ((0 : Matrix (Fin 2) (Fin 2) F), fieldOne (F := F) t i * b.2) *
      ((0 : Matrix (Fin 2) (Fin 2) F), fieldOne (F := F) t i) =
    b.2 i • ((0 : Matrix (Fin 2) (Fin 2) F), fieldOne (F := F) t i)
  rw [Prod.mk_mul_mk]
  apply Prod.ext
  · change (0 : Matrix (Fin 2) (Fin 2) F) * 0 = (b.2 i • (0 : Matrix (Fin 2) (Fin 2) F))
    rw [smul_zero, mul_zero]
  · change (fieldOne (F := F) t i * b.2) * fieldOne (F := F) t i =
      b.2 i • fieldOne (F := F) t i
    funext c
    simp only [Pi.mul_apply, Pi.smul_apply, fieldOne_apply, smul_eq_mul]
    by_cases hc : c = i
    · subst hc
      simp only [if_true, mul_one, one_mul]
    · simp only [if_neg hc, mul_zero, zero_mul]

lemma blockComp_cross_zero {t : ℕ} {o p : Option (Fin t)} (hop : o ≠ p)
    (b : BlockQuot F t) :
    blockComp (F := F) t o * b * blockComp (F := F) t p = 0 := by
  cases o with
  | none =>
    cases p with
    | none => exact absurd rfl hop
    | some i =>
      change ((1 : Matrix (Fin 2) (Fin 2) F), (0 : Fin t → F)) * b *
          ((0 : Matrix (Fin 2) (Fin 2) F), fieldOne (F := F) t i) = 0
      rw [Prod.mk_mul_mk, Prod.mk_mul_mk]
      apply Prod.ext
      · change ((1 : Matrix (Fin 2) (Fin 2) F) * b.1) * 0 = 0
        exact mul_zero _
      · change ((0 : Fin t → F) * b.2) * fieldOne (F := F) t i = 0
        funext c
        simp only [Pi.mul_apply, Pi.zero_apply, zero_mul]
  | some i =>
    cases p with
    | none =>
      change ((0 : Matrix (Fin 2) (Fin 2) F), fieldOne (F := F) t i) * b *
          ((1 : Matrix (Fin 2) (Fin 2) F), (0 : Fin t → F)) = 0
      rw [Prod.mk_mul_mk, Prod.mk_mul_mk]
      apply Prod.ext
      · change ((0 : Matrix (Fin 2) (Fin 2) F) * b.1) * 1 = 0
        rw [zero_mul, zero_mul]
      · change ((fieldOne (F := F) t i * b.2) * 0 : Fin t → F) = 0
        funext c
        exact mul_zero _
    | some j =>
      have hij : i ≠ j := by intro h; apply hop; rw [h]
      change ((0 : Matrix (Fin 2) (Fin 2) F), fieldOne (F := F) t i) * b *
          ((0 : Matrix (Fin 2) (Fin 2) F), fieldOne (F := F) t j) = 0
      rw [Prod.mk_mul_mk, Prod.mk_mul_mk]
      apply Prod.ext
      · change ((0 : Matrix (Fin 2) (Fin 2) F) * b.1) * 0 = 0
        exact mul_zero _
      · change (fieldOne (F := F) t i * b.2) * fieldOne (F := F) t j = 0
        funext c
        simp only [Pi.mul_apply, Pi.zero_apply, fieldOne_apply]
        by_cases hc : c = i
        · subst hc
          simp only [if_true, if_neg hij, mul_zero]
        · simp only [if_neg hc, zero_mul]

/-! ## Sections, range complements, and the split mixed-pair criterion -/

section BlockSplit

variable {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A] {t : ℕ}

lemma algHom_injective_of_left_inverse (σ : BlockQuot F t →ₐ[F] A)
    (π : A →ₐ[F] BlockQuot F t) (hπσ : ∀ b, π (σ b) = b) :
    Function.Injective σ := by
  intro b b' h
  rw [← hπσ b, ← hπσ b', h]

noncomputable def sectionRangeAlgEquiv (σ : BlockQuot F t →ₐ[F] A)
    (π : A →ₐ[F] BlockQuot F t) (hπσ : ∀ b, π (σ b) = b) :
    BlockQuot F t ≃ₐ[F] σ.range :=
  AlgEquiv.ofInjective σ (algHom_injective_of_left_inverse σ π hπσ)

lemma isSemisimpleLift_of_section (σ : BlockQuot F t →ₐ[F] A)
    (π : A →ₐ[F] BlockQuot F t) (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A) :
    ZpdPaper.IsSemisimpleLift F A σ.range (Ring.jacobson A) := by
  constructor
  · rw [eq_top_iff]
    intro a _
    have h1 : σ (π a) ∈ σ.range.toSubmodule := ⟨π a, rfl⟩
    have h2 : a - σ (π a) ∈
        (Ring.jacobson A : Submodule A A).restrictScalars F := by
      change a - σ (π a) ∈ Ring.jacobson A
      have hπ0 : π (a - σ (π a)) = 0 := by
        rw [map_sub, hπσ (π a), sub_self]
      have hmem : a - σ (π a) ∈ RingHom.ker (π : A →+* BlockQuot F t) := by
        rw [RingHom.mem_ker]
        exact hπ0
      rwa [hker] at hmem
    have hsum := Submodule.add_mem
      (σ.range.toSubmodule ⊔
        (Ring.jacobson A : Submodule A A).restrictScalars F)
      (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
    convert hsum using 1
    abel
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    rcases hx with ⟨hxS, hxJ⟩
    rcases hxS with ⟨b, hb⟩
    have hπx : π x = 0 := by
      have hmem : x ∈ RingHom.ker (π : A →+* BlockQuot F t) := by
        rw [hker]
        exact hxJ
      rw [RingHom.mem_ker] at hmem
      exact hmem
    have hx' : x = σ b := hb.symm
    rw [hx'] at hπx
    have hb0 : b = 0 := by
      rw [hπσ b] at hπx
      exact hπx
    have hx0 : x = 0 := by
      rw [hx', hb0, map_zero]
    exact (Submodule.mem_bot F).mpr hx0

lemma blockQuot_isTwoSidedZPDAlgebra (t : ℕ) :
    IsTwoSidedZPDAlgebra (K := F) (A := BlockQuot F t) := by
  have hMat : IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) F) :=
    Zpd.MixedAux.matrix_isTwoSidedZPDAlgebra_field
  have hVec : IsTwoSidedZPDAlgebra (K := F) (A := Fin t → F) :=
    Zpd.MixedAux.pi_isTwoSidedZPDAlgebra (fun _ : Fin t => F)
      (fun _ => Zpd.MixedAux.field_isTwoSidedZPDAlgebra F)
  exact (ZpdPaper.thm_product_2zpd (F := F)
    (A := Matrix (Fin 2) (Fin 2) F) (B := Fin t → F)).mp ⟨hMat, hVec⟩

lemma blockComp_mul_component (t : ℕ) (o p : Option (Fin t)) :
    blockComp (F := F) t o * blockComp (F := F) t p =
      if o = p then blockComp (F := F) t o else 0 :=
  blockComp_mul t o p

/-- Generate `2-zpd` of `A` from a split lift and a support of the radical
whose surviving corners admit no nonzero products. -/
lemma twoSided_of_block_support
    (σ : BlockQuot F t →ₐ[F] A) (π : A →ₐ[F] BlockQuot F t)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F t) = Ring.jacobson A)
    (S : Option (Fin t) → Option (Fin t) → Prop)
    (hzero : ∀ p q, ¬ S p q →
      Module.finrank F (peirceSub (F := F)
        (fun o => σ (blockComp (F := F) t o)) (Ring.jacobson A) p q) = 0)
    (hdiag : ∀ p, ¬ S p p)
    (hsupp : ∀ p q r s, S p q → S r s → q = r → ¬ S p s) :
    IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  classical
  let J : Ideal A := Ring.jacobson A
  let S0 : Subalgebra F A := σ.range
  let e : Option (Fin t) → A := fun o => σ (blockComp (F := F) t o)
  have hlift : ZpdPaper.IsSemisimpleLift F A S0 J :=
    isSemisimpleLift_of_section (F := F) σ π hπσ hker
  have he_mul : ∀ p q : Option (Fin t), e p * e q = if p = q then e p else 0 := by
    intro p q
    dsimp only [e]
    rw [← map_mul, blockComp_mul]
    split_ifs with h
    · rfl
    · exact map_zero σ
  have he_sum : ∑ p : Option (Fin t), e p = 1 := by
    dsimp only [e]
    rw [← map_sum, blockComp_sum, map_one]
  have hJ2 : J * J = ⊥ :=
    ideal_mul_eq_bot_of_peirce_support (F := F) he_mul he_sum (I := J) S hzero hsupp
  have hS2 : IsTwoSidedZPDAlgebra (K := F) (A := S0) := by
    let σR : BlockQuot F t ≃ₐ[F] S0 :=
      sectionRangeAlgEquiv (F := F) σ π hπσ
    exact Dim8Aux.isTwoSidedZPDAlgebra_of_algEquiv σR (blockQuot_isTwoSidedZPDAlgebra (F := F) t)
  refine Zpd.PaperDim8.lem_mixed_pair_conditional (F := F) (A := A) S0 J hlift hJ2 hS2 e ?_ ?_ ?_ ?_ ?_
  · intro p
    exact ⟨blockComp (F := F) t p, rfl⟩
  · exact he_sum
  · exact he_mul
  · intro p q hpq s hs
    rcases hs with ⟨b, rfl⟩
    dsimp only [e]
    change σ (blockComp (F := F) t p) * σ b * σ (blockComp (F := F) t q) = 0
    rw [← map_mul, ← map_mul, blockComp_cross_zero hpq]
    exact map_zero σ
  · intro p z hz
    change e p * z * e p = 0
    have hmem : e p * z * e p ∈ peirceSub (F := F) e J p p := by
      refine ⟨?_, ?_⟩
      · exact J.mul_mem_right (e p) (J.mul_mem_left (e p) hz)
      · have hpp : e p * e p = e p := by
          rw [he_mul p p]
          simp only [if_true]
        calc e p * (e p * z * e p) * e p
            = (e p * e p) * z * (e p * e p) := by noncomm_ring
          _ = e p * z * e p := by rw [hpp]
    have hzero_pp : Module.finrank F (peirceSub (F := F) e J p p) = 0 :=
      hzero p p (hdiag p)
    exact eq_zero_of_mem_peirceSub_of_finrank_zero (F := F) he_mul
      hzero_pp hmem

end BlockSplit

section Dimensions

lemma finrank_jacobson_add_finrank_quotient
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A] :
    Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) +
      Module.finrank F (A ⧸ Ring.jacobson A) = Module.finrank F A := by
  let J : Ideal A := Ring.jacobson A
  let qAlg : A →ₐ[F] (A ⧸ J) := Ideal.Quotient.mkₐ F J
  let q : A →ₗ[F] (A ⧸ J) := qAlg.toLinearMap
  have hsurj : Function.Surjective q := by
    intro y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective F J y
    exact ⟨a, ha⟩
  have hrange : LinearMap.range q = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker : LinearMap.ker q = idealSubmoduleF (F := F) J := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx
      have hx' : qAlg x = 0 := hx
      have hmem : x ∈ RingHom.ker (qAlg : A →+* (A ⧸ J)) := by
        rw [RingHom.mem_ker]
        exact hx'
      rwa [Ideal.Quotient.mkₐ_ker F J] at hmem
    · intro hx
      have hmem : x ∈ RingHom.ker (qAlg : A →+* (A ⧸ J)) := by
        rwa [Ideal.Quotient.mkₐ_ker F J]
      rw [RingHom.mem_ker] at hmem
      exact hmem
  have hrn := LinearMap.finrank_range_add_finrank_ker q
  rw [hrange, finrank_top, hker] at hrn
  simpa only [add_comm] using hrn

lemma finrank_blockQuot (t : ℕ) :
    Module.finrank F (BlockQuot F t) = 4 + t := by
  change Module.finrank F (Matrix (Fin 2) (Fin 2) F × (Fin t → F)) = 4 + t
  rw [Module.finrank_prod, Module.finrank_matrix,
    Module.finrank_fintype_fun_eq_card, Module.finrank_self]
  simp only [Fintype.card_fin]

lemma finrank_jacobson_eq_of_blockQuot
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    {t : ℕ} (hdim : Module.finrank F A = 8)
    (hS : Nonempty ((A ⧸ Ring.jacobson A) ≃ₐ[F] BlockQuot F t)) :
    Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) + (4 + t) = 8 := by
  obtain ⟨eS⟩ := hS
  have hSdim : Module.finrank F (A ⧸ Ring.jacobson A) = 4 + t := by
    rw [eS.toLinearEquiv.finrank_eq, finrank_blockQuot]
  have h := finrank_jacobson_add_finrank_quotient (F := F) (A := A)
  rw [hSdim, hdim] at h
  exact h

end Dimensions

/-! ## The `t = 0` split extension is `D₈` -/

section T0D8

variable {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]

/-- A section of the quotient map onto `M₂(F)` with square-zero radical gives
an isomorphism with `D₈ = M₂(F[ε]/(ε²))`. -/
lemma t0_d8_of_section
    (σ : BlockQuot F 0 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 0)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 0) = Ring.jacobson A)
    (hdim : Module.finrank F A = 8) :
    Nonempty (A ≃ₐ[F] Models.D8 F) := by
  classical
  let J : Ideal A := Ring.jacobson A
  have hπsurj : Function.Surjective π := fun b => ⟨σ b, hπσ b⟩
  have hS : Nonempty ((A ⧸ J) ≃ₐ[F] BlockQuot F 0) := by
    let e1 : (A ⧸ RingHom.ker (π : A →+* BlockQuot F 0)) ≃ₐ[F] BlockQuot F 0 :=
      Ideal.quotientKerAlgEquivOfSurjective (f := π) hπsurj
    let e2 : (A ⧸ J) ≃ₐ[F] (A ⧸ RingHom.ker (π : A →+* BlockQuot F 0)) :=
      Ideal.quotientEquivAlgOfEq F hker.symm
    exact ⟨e2.trans e1⟩
  have hJsum : Module.finrank F (idealSubmoduleF (F := F) J) + (4 + 0) = 8 :=
    finrank_jacobson_eq_of_blockQuot (F := F) hdim hS
  have hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 4 := by
    have h := hJsum
    norm_num at h
    exact h
  let M : Mat2Units A := liftedM2 σ
  have hM_e0_one : M.e0 = 1 := by
    dsimp only [M, liftedM2]
    have hb : ((1, 0) : BlockQuot F 0) = 1 := by
      apply Prod.ext
      · rfl
      · funext c
        exact Fin.elim0 c
    rw [hb, map_one]
  let ep : Fin 2 → A := fun i => if i = 0 then M.P else M.Q
  have hep0 : ep 0 = M.P := by simp [ep]
  have hep1 : ep 1 = M.Q := by simp [ep]
  have hep_mul : ∀ i j : Fin 2, ep i * ep j = if i = j then ep i else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ep, M.PP, M.QQ, M.PQ, M.QP]
  have hep_sum : ∑ i : Fin 2, ep i = 1 := by
    rw [Fin.sum_univ_two]
    simp only [hep0, hep1]
    rw [M.sum_PQ, hM_e0_one]
  have hsum4 : ∑ i : Fin 2, ∑ j : Fin 2,
      Module.finrank F (peirceSub (F := F) ep J i j) = 4 := by
    have hs := finrank_ideal_eq_sum_peirce (F := F) ep J hep_mul hep_sum
    rw [hJdim] at hs
    exact hs.symm
  have hntJ : Nontrivial (idealSubmoduleF (F := F) J) :=
    Module.nontrivial_of_finrank_pos (R := F) (M := idealSubmoduleF (F := F) J)
      (by rw [hJdim]; norm_num)
  obtain ⟨z, hz0⟩ := exists_ne (0 : idealSubmoduleF (F := F) J)
  have hdecomp := sum_peirceComponent_eq (F := F) (e := ep) hep_mul hep_sum z
  have hex_nz : ∃ i j : Fin 2,
      ((peirceComponent (F := F) ep J hep_mul i j z :
        peirceSub (F := F) ep J i j) : A) ≠ 0 := by
    by_contra h
    push Not at h
    have hzval : (z : A) = 0 := by
      rw [← hdecomp]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      exact h i j
    exact hz0 (Subtype.ext hzval)
  obtain ⟨i0, j0, hw0⟩ := hex_nz
  let w : A := ((peirceComponent (F := F) ep J hep_mul i0 j0 z :
    peirceSub (F := F) ep J i0 j0) : A)
  have hwJ : w ∈ J := (peirceComponent (F := F) ep J hep_mul i0 j0 z).2.1
  have hwcorner : ep i0 * w * ep j0 = w :=
    (peirceComponent (F := F) ep J hep_mul i0 j0 z).2.2
  let E : Fin 2 → Fin 2 → A := fun i j => liftE σ i j
  have hepE : ∀ k : Fin 2, ep k = E k k := by
    intro k
    fin_cases k <;> simp [ep, E, liftE, M, liftedM2]
  have hE_mul : ∀ i j k l : Fin 2,
      E i j * E k l = if j = k then E i l else 0 :=
    fun i j k l => liftE_mul σ i j k l
  -- a nonzero element in the `(0,0)` corner and all four matrix-unit translates
  let x : A := E 0 i0 * w * E j0 0
  have hxJ : x ∈ J := by
    exact J.mul_mem_right _ (J.mul_mem_left _ hwJ)
  have hxcorner : ep 0 * x * ep 0 = x := by
    rw [hepE 0]
    have hw' : E i0 i0 * w * E j0 j0 = w := by
      rw [← hepE i0, ← hepE j0]
      exact hwcorner
    calc E 0 0 * (E 0 i0 * w * E j0 0) * E 0 0
        = (E 0 0 * E 0 i0) * w * (E j0 0 * E 0 0) := by noncomm_ring
      _ = E 0 i0 * w * E j0 0 := by
          rw [hE_mul, hE_mul]
          simp only [if_true]
  have hx0 : x ≠ 0 := by
    intro hxzero
    have hw_eq : E i0 0 * x * E 0 j0 = w := by
      have hw' : E i0 i0 * w * E j0 j0 = w := by
        rw [← hepE i0, ← hepE j0]
        exact hwcorner
      calc E i0 0 * (E 0 i0 * w * E j0 0) * E 0 j0
          = (E i0 0 * E 0 i0) * w * (E j0 0 * E 0 j0) := by noncomm_ring
        _ = E i0 i0 * w * E j0 j0 := by
            rw [hE_mul, hE_mul]
            simp only [if_true]
        _ = w := hw'
    have hzero : E i0 0 * x * E 0 j0 = 0 := by rw [hxzero, mul_zero, zero_mul]
    exact hw0 (hw_eq.symm.trans hzero)
  -- the four primitive corners have equal dimension one
  let xij : Fin 2 → Fin 2 → A := fun i j => E i 0 * x * E 0 j
  have hxijJ : ∀ i j, xij i j ∈ J := by
    intro i j
    exact J.mul_mem_right _ (J.mul_mem_left _ hxJ)
  have hxij_corner : ∀ i j, ep i * xij i j * ep j = xij i j := by
    intro i j
    rw [hepE i, hepE j]
    calc E i i * (E i 0 * x * E 0 j) * E j j
        = (E i i * E i 0) * x * (E 0 j * E j j) := by noncomm_ring
      _ = E i 0 * x * E 0 j := by
          rw [hE_mul, hE_mul]
          simp only [if_true]
  have hxij_ne : ∀ i j, xij i j ≠ 0 := by
    intro i j hzero
    have hx_eq : E 0 i * xij i j * E j 0 = x := by
      have hx' : E 0 0 * x * E 0 0 = x := hxcorner
      calc E 0 i * (E i 0 * x * E 0 j) * E j 0
          = (E 0 i * E i 0) * x * (E 0 j * E j 0) := by noncomm_ring
        _ = E 0 0 * x * E 0 0 := by
            rw [hE_mul, hE_mul]
            simp only [if_true]
        _ = x := hx'
    have h0 : E 0 i * xij i j * E j 0 = 0 := by rw [hzero, mul_zero, zero_mul]
    exact hx0 (hx_eq.symm.trans h0)
  have hcorner_nz : ∀ i j, ∃ y : A,
      ep i * y * ep j = y ∧ y ∈ J ∧ y ≠ 0 := by
    intro i j
    exact ⟨xij i j, hxij_corner i j, hxijJ i j, hxij_ne i j⟩
  have hcorner_ge1 : ∀ i j : Fin 2,
      1 ≤ Module.finrank F (peirceSub (F := F) ep J i j) := by
    intro i j
    obtain ⟨y, hyc, hyJ, hy0⟩ := hcorner_nz i j
    have hy_mem : y ∈ peirceSub (F := F) ep J i j := ⟨hyJ, hyc⟩
    exact one_le_finrank_of_mem_ne_zero hy_mem hy0
  have hcorner_dim1 : ∀ i j : Fin 2,
      Module.finrank F (peirceSub (F := F) ep J i j) = 1 := by
    let df : Fin 2 × Fin 2 → ℕ := fun p =>
      Module.finrank F (peirceSub (F := F) ep J p.1 p.2)
    have hsum_prod : ∑ p : Fin 2 × Fin 2, df p = 4 := by
      rw [Fintype.sum_prod_type]
      exact hsum4
    intro i j
    let p : Fin 2 × Fin 2 := (i, j)
    have hge1 : 1 ≤ df p := hcorner_ge1 i j
    have hcard_erase : (Finset.univ.erase p).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin]
    have hrest : 3 ≤ ∑ q ∈ Finset.univ.erase p, df q := by
      have hle : ∑ q ∈ Finset.univ.erase p, (1 : ℕ) ≤
          ∑ q ∈ Finset.univ.erase p, df q :=
        Finset.sum_le_sum (fun q _ => hcorner_ge1 q.1 q.2)
      have hcardle : ∑ q ∈ Finset.univ.erase p, (1 : ℕ) = 3 := by
        rw [Finset.sum_const, hcard_erase]
        norm_num
      rwa [hcardle] at hle
    have hsplit := Finset.sum_erase_add (s := Finset.univ) (f := df)
      (Finset.mem_univ p)
    rw [hsum_prod] at hsplit
    by_contra hne
    have hp2 : 2 ≤ df p := by
      have hgt : 1 < df p := Nat.lt_of_le_of_ne hge1 (Ne.symm hne)
      exact Nat.succ_le_of_lt hgt
    have h5 : 5 ≤ ∑ q ∈ Finset.univ.erase p, df q + df p := by
      have hadd := Nat.add_le_add hrest hp2
      exact le_trans (by norm_num : (5 : ℕ) ≤ 3 + 2) hadd
    rw [hsplit] at h5
    norm_num at h5
  have hx_corner_mem : x ∈ peirceSub (F := F) ep J 0 0 := ⟨hxJ, hxcorner⟩
  have hx_left : ep 0 * x = x :=
    peirce_left_of_mem (F := F) (e := ep) hep_mul hx_corner_mem
  have hx_right : x * ep 0 = x :=
    peirce_right_of_mem (F := F) (e := ep) hep_mul hx_corner_mem
  have hE00_x : E 0 0 * x = x := by
    rw [← hepE 0]
    exact hx_left
  have hx_E00 : x * E 0 0 = x := by
    rw [← hepE 0]
    exact hx_right
  have hx_nil : IsNilpotent x := by
    have hJnil : IsNilpotent J := (ZpdPaper.thm_radical_nilpotent (F := F) (A := A)).1
    rcases hJnil with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpow : x ^ n ∈ J ^ n := Ideal.pow_mem_pow hxJ n
    simpa [hn] using hpow
  have hx2_mem : x * x ∈ peirceSub (F := F) ep J 0 0 := by
    refine ⟨J.mul_mem_left x hxJ, ?_⟩
    calc ep 0 * (x * x) * ep 0 = (ep 0 * x) * (x * ep 0) := by noncomm_ring
      _ = x * x := by rw [hx_left, hx_right]
  obtain ⟨lam, hlam⟩ := exists_smul_eq_of_finrank_eq_one (F := F)
    (W := peirceSub (F := F) ep J 0 0) (hcorner_dim1 0 0)
    (x := x) hx_corner_mem hx0 (y := x * x) hx2_mem
  have hx_pow : ∀ r : ℕ, x ^ (r + 1) = (lam ^ r) • x := by
    intro r
    induction r with
    | zero =>
        rw [pow_one, pow_zero, one_smul]
    | succ r ih =>
        calc x ^ (r + 1 + 1) = x ^ (r + 1) * x := by rw [pow_succ]
          _ = ((lam ^ r) • x) * x := by rw [ih]
          _ = (lam ^ r) • (x * x) := by rw [smul_mul_assoc]
          _ = (lam ^ r) • (lam • x) := by rw [← hlam]
          _ = (lam ^ r * lam) • x := by rw [smul_smul]
          _ = (lam ^ (r + 1)) • x := by rw [pow_succ]
  have hlam0 : lam = 0 := by
    by_contra hlamne
    rcases hx_nil with ⟨m, hm⟩
    cases m with
    | zero =>
        have h1 : (1 : A) = 0 := by simpa using hm
        have hxzero : x = 0 := by
          calc x = x * 1 := (mul_one x).symm
            _ = x * 0 := by rw [h1]
            _ = 0 := mul_zero x
        exact hx0 hxzero
    | succ k =>
        have hk : (lam ^ k) • x = 0 := by
          rw [hx_pow k] at hm
          exact hm
        rcases smul_eq_zero.mp hk with hp | hxzero
        · have hk0 : lam = 0 := by
            rcases Nat.eq_zero_or_pos k with hkzero | hkpos
            · subst hkzero
              rw [pow_zero] at hp
              exact absurd hp one_ne_zero
            · exact (pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hkpos)).mp hp
          exact hlamne hk0
        · exact hx0 hxzero
  have hx_sq_zero : x * x = 0 := by
    rw [← hlam, hlam0, zero_smul]
  have hxij_mul : ∀ i j k l : Fin 2, xij i j * xij k l = 0 := by
    intro i j k l
    dsimp only [xij]
    calc (E i 0 * x * E 0 j) * (E k 0 * x * E 0 l)
        = E i 0 * x * (E 0 j * E k 0) * x * E 0 l := by noncomm_ring
      _ = 0 := by
          by_cases hjk : j = k
          · rw [hE_mul, if_pos hjk]
            calc E i 0 * x * E 0 0 * x * E 0 l
                = E i 0 * (x * E 0 0 * x) * E 0 l := by noncomm_ring
              _ = E i 0 * (x * x) * E 0 l := by rw [hx_E00]
              _ = E i 0 * 0 * E 0 l := by rw [hx_sq_zero]
              _ = 0 := by rw [mul_zero, zero_mul]
          · rw [hE_mul, if_neg hjk]
            simp only [mul_zero, zero_mul]
  let xJ : Fin 2 → Fin 2 → idealSubmoduleF (F := F) J :=
    fun i j => ⟨xij i j, hxijJ i j⟩
  let Φ : Matrix (Fin 2) (Fin 2) F →ₗ[F] idealSubmoduleF (F := F) J :=
    { toFun := fun N =>
        ⟨∑ i : Fin 2, ∑ j : Fin 2, N i j • xij i j, by
          rw [mem_idealSubmoduleF]
          exact J.sum_mem (fun i _ => J.sum_mem (fun j _ => by
            rw [Algebra.smul_def]
            exact J.mul_mem_left (algebraMap F A (N i j)) (hxijJ i j)))⟩
      map_add' := by
        intro M N
        apply Subtype.ext
        change (∑ i : Fin 2, ∑ j : Fin 2, (M i j + N i j) • xij i j) =
          (∑ i : Fin 2, ∑ j : Fin 2, M i j • xij i j) +
            (∑ i : Fin 2, ∑ j : Fin 2, N i j • xij i j)
        simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c M
        apply Subtype.ext
        change (∑ i : Fin 2, ∑ j : Fin 2, ((c • M) i j) • xij i j) =
          c • (∑ i : Fin 2, ∑ j : Fin 2, M i j • xij i j)
        simp only [Matrix.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum] }
  have hxij_mem : ∀ i j, xij i j ∈ peirceSub (F := F) ep J i j :=
    fun i j => ⟨hxijJ i j, hxij_corner i j⟩
  have hΦ_surj : Function.Surjective Φ := by
    intro zJ
    let comp : Fin 2 → Fin 2 → A := fun i j =>
      ((peirceComponent (F := F) ep J hep_mul i j zJ :
        peirceSub (F := F) ep J i j) : A)
    have hcomp_mem : ∀ i j, comp i j ∈ peirceSub (F := F) ep J i j :=
      fun i j => (peirceComponent (F := F) ep J hep_mul i j zJ).2
    let c : Fin 2 → Fin 2 → F := fun i j =>
      Classical.choose (exists_smul_eq_of_finrank_eq_one (F := F)
        (W := peirceSub (F := F) ep J i j) (hcorner_dim1 i j)
        (x := xij i j) (hxij_mem i j) (hxij_ne i j)
        (y := comp i j) (hcomp_mem i j))
    have hc : ∀ i j, c i j • xij i j = comp i j := by
      intro i j
      exact Classical.choose_spec (exists_smul_eq_of_finrank_eq_one (F := F)
        (W := peirceSub (F := F) ep J i j) (hcorner_dim1 i j)
        (x := xij i j) (hxij_mem i j) (hxij_ne i j)
        (y := comp i j) (hcomp_mem i j))
    refine ⟨Matrix.of c, ?_⟩
    apply Subtype.ext
    change (∑ i : Fin 2, ∑ j : Fin 2, c i j • xij i j) = (zJ : A)
    calc (∑ i : Fin 2, ∑ j : Fin 2, c i j • xij i j)
        = ∑ i : Fin 2, ∑ j : Fin 2, comp i j := by
          refine Finset.sum_congr rfl (fun i _ =>
            Finset.sum_congr rfl (fun j _ => hc i j))
      _ = (zJ : A) :=
          sum_peirceComponent_eq (F := F) (e := ep) hep_mul hep_sum zJ
  have hmatdim : Module.finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by
    rw [Module.finrank_matrix, Module.finrank_self]
    norm_num
  have hfin_eq : Module.finrank F (Matrix (Fin 2) (Fin 2) F) =
      Module.finrank F (idealSubmoduleF (F := F) J) := by
    rw [hmatdim, hJdim]
  have hΦ_inj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hΦ_surj
  let Φe : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] idealSubmoduleF (F := F) J :=
    LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  have hJ2 : J * J = ⊥ := by
    rw [eq_bot_iff, Ideal.mul_le]
    intro y hy z hz
    rw [Ideal.mem_bot]
    obtain ⟨My, hMy⟩ := hΦ_surj ⟨y, hy⟩
    obtain ⟨Mz, hMz⟩ := hΦ_surj ⟨z, hz⟩
    have hyval : (∑ i : Fin 2, ∑ j : Fin 2, My i j • xij i j) = y := by
      have h := congrArg Subtype.val hMy
      change (∑ i : Fin 2, ∑ j : Fin 2, My i j • xij i j) = y at h
      exact h
    have hzval : (∑ i : Fin 2, ∑ j : Fin 2, Mz i j • xij i j) = z := by
      have h := congrArg Subtype.val hMz
      change (∑ i : Fin 2, ∑ j : Fin 2, Mz i j • xij i j) = z at h
      exact h
    rw [← hyval, ← hzval]
    have hprod_sum :
        (∑ i : Fin 2, ∑ j : Fin 2, My i j • xij i j) *
          (∑ k : Fin 2, ∑ l : Fin 2, Mz k l • xij k l) = 0 := by
      calc (∑ i : Fin 2, ∑ j : Fin 2, My i j • xij i j) *
            (∑ k : Fin 2, ∑ l : Fin 2, Mz k l • xij k l)
          = ∑ i : Fin 2, (∑ j : Fin 2, My i j • xij i j) *
              (∑ k : Fin 2, ∑ l : Fin 2, Mz k l • xij k l) := by
              rw [Finset.sum_mul]
        _ = ∑ i : Fin 2, ∑ j : Fin 2, (My i j • xij i j) *
              (∑ k : Fin 2, ∑ l : Fin 2, Mz k l • xij k l) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.sum_mul]
        _ = ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
              (My i j • xij i j) *
                (∑ l : Fin 2, Mz k l • xij k l) := by
              refine Finset.sum_congr rfl (fun i _ =>
                Finset.sum_congr rfl (fun j _ => ?_))
              rw [Finset.mul_sum]
        _ = ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
              (My i j • xij i j) * (Mz k l • xij k l) := by
              refine Finset.sum_congr rfl (fun i _ =>
                Finset.sum_congr rfl (fun j _ =>
                  Finset.sum_congr rfl (fun k _ => ?_)))
              rw [Finset.mul_sum]
        _ = 0 := by
              apply Finset.sum_eq_zero
              intro i _
              apply Finset.sum_eq_zero
              intro j _
              apply Finset.sum_eq_zero
              intro k _
              apply Finset.sum_eq_zero
              intro l _
              rw [smul_mul_smul_comm, hxij_mul, smul_zero]
    exact hprod_sum
  have hE_left_xij : ∀ k l i j : Fin 2,
      E k l * xij i j = if l = i then xij k j else 0 := by
    intro k l i j
    dsimp only [xij]
    calc E k l * (E i 0 * x * E 0 j)
        = (E k l * E i 0) * x * E 0 j := by noncomm_ring
      _ = (if l = i then E k 0 else 0) * x * E 0 j := by rw [hE_mul]
      _ = if l = i then E k 0 * x * E 0 j else 0 := by
          split_ifs with hli
          · rfl
          · simp only [zero_mul]
  have hE_right_xij : ∀ i j k l : Fin 2,
      xij i j * E k l = if j = k then xij i l else 0 := by
    intro i j k l
    dsimp only [xij]
    calc (E i 0 * x * E 0 j) * E k l
        = E i 0 * x * (E 0 j * E k l) := by noncomm_ring
      _ = E i 0 * x * (if j = k then E 0 l else 0) := by rw [hE_mul]
      _ = if j = k then E i 0 * x * E 0 l else 0 := by
          split_ifs with hjk
          · rfl
          · simp only [mul_zero]
  let inlHom : Matrix (Fin 2) (Fin 2) F →ₐ[F] BlockQuot F 0 :=
    (AlgEquiv.prodUnique (R := F) (A := Matrix (Fin 2) (Fin 2) F)
      (B := Fin 0 → F)).symm.toAlgHom
  let σM : Matrix (Fin 2) (Fin 2) F →ₐ[F] A := σ.comp inlHom
  have hσM_sum : ∀ M : Matrix (Fin 2) (Fin 2) F,
      σM M = ∑ i : Fin 2, ∑ j : Fin 2, M i j • E i j := by
    intro M
    have hBsum : inlHom M =
        ∑ i : Fin 2, ∑ j : Fin 2,
          M i j • Dim8Blocks.bE (F := F) (ι := Fin 0) i j := by
      change ((M, (0 : Fin 0 → F)) : BlockQuot F 0) =
        ∑ i : Fin 2, ∑ j : Fin 2,
          M i j • Dim8Blocks.bE (F := F) (ι := Fin 0) i j
      apply Prod.ext
      · have hmat_eq : (∑ i : Fin 2, ∑ j : Fin 2,
            (M i j • Dim8Blocks.bE (F := F) (ι := Fin 0) i j).1) = M := by
          calc (∑ i : Fin 2, ∑ j : Fin 2,
                (M i j • Dim8Blocks.bE (F := F) (ι := Fin 0) i j).1)
              = ∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (M i j) := by
                refine Finset.sum_congr rfl (fun i _ =>
                  Finset.sum_congr rfl (fun j _ => ?_))
                rw [Prod.smul_fst]
                ext a b
                simp only [Dim8Blocks.bE, Matrix.smul_apply, Matrix.single_apply,
                  smul_eq_mul, mul_ite, mul_one, mul_zero]
            _ = M := (Matrix.matrix_eq_sum_single M).symm
        change M = (∑ i : Fin 2, ∑ j : Fin 2,
          M i j • Dim8Blocks.bE (F := F) (ι := Fin 0) i j).1
        simp only [Prod.fst_sum]
        exact hmat_eq.symm
      · funext c
        exact Fin.elim0 c
    calc σM M = σ (inlHom M) := rfl
      _ = σ (∑ i : Fin 2, ∑ j : Fin 2,
            M i j • Dim8Blocks.bE (F := F) (ι := Fin 0) i j) := by rw [hBsum]
      _ = ∑ i : Fin 2, ∑ j : Fin 2, M i j • E i j := by
          simp only [map_sum, map_smul, E, liftE]
  have hΦ_left : ∀ (M N : Matrix (Fin 2) (Fin 2) F),
      σM M * (Φ N : A) = (Φ (M * N) : A) := by
    intro M N
    rw [hσM_sum M]
    calc (∑ k : Fin 2, ∑ l : Fin 2, M k l • E k l) *
          (∑ i : Fin 2, ∑ j : Fin 2, N i j • xij i j)
        = ∑ k : Fin 2, (∑ l : Fin 2, M k l • E k l) *
            (∑ i : Fin 2, ∑ j : Fin 2, N i j • xij i j) := by
            rw [Finset.sum_mul]
      _ = ∑ k : Fin 2, ∑ l : Fin 2, (M k l • E k l) *
            (∑ i : Fin 2, ∑ j : Fin 2, N i j • xij i j) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.sum_mul]
      _ = ∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2,
            (M k l • E k l) * (∑ j : Fin 2, N i j • xij i j) := by
            refine Finset.sum_congr rfl (fun k _ =>
              Finset.sum_congr rfl (fun l _ => ?_))
            rw [Finset.mul_sum]
      _ = ∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
            (M k l • E k l) * (N i j • xij i j) := by
            refine Finset.sum_congr rfl (fun k _ =>
              Finset.sum_congr rfl (fun l _ =>
                Finset.sum_congr rfl (fun i _ => ?_)))
            rw [Finset.mul_sum]
      _ = ∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
            if l = i then (M k l * N i j) • xij k j else 0 := by
            refine Finset.sum_congr rfl (fun k _ =>
              Finset.sum_congr rfl (fun l _ =>
                Finset.sum_congr rfl (fun i _ =>
                  Finset.sum_congr rfl (fun j _ => ?_))))
            rw [smul_mul_smul_comm, hE_left_xij]
            split_ifs with hli
            · rfl
            · rw [smul_zero]
      _ = ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
            (M k i * N i j) • xij k j := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            calc (∑ l : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
                    if l = i then (M k l * N i j) • xij k j else 0)
                = ∑ i : Fin 2, ∑ l : Fin 2, ∑ j : Fin 2,
                    if l = i then (M k l * N i j) • xij k j else 0 :=
                    Finset.sum_comm
              _ = ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
                    if l = i then (M k l * N i j) • xij k j else 0 := by
                    refine Finset.sum_congr rfl (fun i _ => ?_)
                    exact Finset.sum_comm
              _ = ∑ i : Fin 2, ∑ j : Fin 2,
                    (M k i * N i j) • xij k j := by
                    refine Finset.sum_congr rfl (fun i _ =>
                      Finset.sum_congr rfl (fun j _ => ?_))
                    rw [Finset.sum_eq_single i]
                    · rw [if_pos rfl]
                    · intro l _ hli
                      rw [if_neg hli]
                    · intro hi
                      exact absurd (Finset.mem_univ i) hi
      _ = ∑ k : Fin 2, ∑ j : Fin 2, ∑ i : Fin 2,
            (M k i * N i j) • xij k j := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            exact Finset.sum_comm
      _ = (Φ (M * N) : A) := by
            change (∑ k : Fin 2, ∑ j : Fin 2, ∑ i : Fin 2,
                (M k i * N i j) • xij k j) =
              ∑ k : Fin 2, ∑ j : Fin 2, (M * N) k j • xij k j
            refine Finset.sum_congr rfl (fun k _ =>
              Finset.sum_congr rfl (fun j _ => ?_))
            rw [Matrix.mul_apply, Finset.sum_smul]
  have hΦ_right : ∀ (M N : Matrix (Fin 2) (Fin 2) F),
      (Φ M : A) * σM N = (Φ (M * N) : A) := by
    intro M N
    rw [hσM_sum N]
    calc (∑ i : Fin 2, ∑ j : Fin 2, M i j • xij i j) *
          (∑ k : Fin 2, ∑ l : Fin 2, N k l • E k l)
        = ∑ i : Fin 2, (∑ j : Fin 2, M i j • xij i j) *
            (∑ k : Fin 2, ∑ l : Fin 2, N k l • E k l) := by
            rw [Finset.sum_mul]
      _ = ∑ i : Fin 2, ∑ j : Fin 2, (M i j • xij i j) *
            (∑ k : Fin 2, ∑ l : Fin 2, N k l • E k l) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.sum_mul]
      _ = ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
            (M i j • xij i j) * (∑ l : Fin 2, N k l • E k l) := by
            refine Finset.sum_congr rfl (fun i _ =>
              Finset.sum_congr rfl (fun j _ => ?_))
            rw [Finset.mul_sum]
      _ = ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
            (M i j • xij i j) * (N k l • E k l) := by
            refine Finset.sum_congr rfl (fun i _ =>
              Finset.sum_congr rfl (fun j _ =>
                Finset.sum_congr rfl (fun k _ => ?_)))
            rw [Finset.mul_sum]
      _ = ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
            if j = k then (M i j * N k l) • xij i l else 0 := by
            refine Finset.sum_congr rfl (fun i _ =>
              Finset.sum_congr rfl (fun j _ =>
                Finset.sum_congr rfl (fun k _ =>
                  Finset.sum_congr rfl (fun l _ => ?_))))
            rw [smul_mul_smul_comm, hE_right_xij]
            split_ifs with hjk
            · rfl
            · rw [smul_zero]
      _ = ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
            (M i j * N j l) • xij i l := by
            refine Finset.sum_congr rfl (fun i _ =>
              Finset.sum_congr rfl (fun j _ => ?_))
            rw [Finset.sum_eq_single j]
            · refine Finset.sum_congr rfl (fun l _ => ?_)
              rw [if_pos rfl]
            · intro k _ hkj
              apply Finset.sum_eq_zero
              intro l _
              rw [if_neg (Ne.symm hkj)]
            · intro hj
              exact absurd (Finset.mem_univ j) hj
      _ = ∑ i : Fin 2, ∑ l : Fin 2, ∑ j : Fin 2,
            (M i j * N j l) • xij i l := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            exact Finset.sum_comm
      _ = (Φ (M * N) : A) := by
            change (∑ i : Fin 2, ∑ l : Fin 2, ∑ j : Fin 2,
                (M i j * N j l) • xij i l) =
              ∑ i : Fin 2, ∑ l : Fin 2, (M * N) i l • xij i l
            refine Finset.sum_congr rfl (fun i _ =>
              Finset.sum_congr rfl (fun l _ => ?_))
            rw [Matrix.mul_apply, Finset.sum_smul]
  let πM : A →ₐ[F] Matrix (Fin 2) (Fin 2) F :=
    (AlgHom.fst F (Matrix (Fin 2) (Fin 2) F) (Fin 0 → F)).comp π
  have hπMσM : ∀ M : Matrix (Fin 2) (Fin 2) F, πM (σM M) = M := by
    intro M
    dsimp only [πM, σM, inlHom]
    change (π (σ ((AlgEquiv.prodUnique (R := F)
      (A := Matrix (Fin 2) (Fin 2) F) (B := Fin 0 → F)).symm M))).1 = M
    rw [hπσ]
    rfl
  have hσMπ : ∀ a : A, π (σM (πM a)) = π a := by
    intro a
    have h1 : π (σM (πM a)) = inlHom (πM a) := by
      dsimp only [σM]
      exact hπσ (inlHom (πM a))
    rw [h1]
    change ((πM a, (0 : Fin 0 → F)) : BlockQuot F 0) = π a
    apply Prod.ext
    · rfl
    · funext c
      exact Fin.elim0 c
  let jPart : A → idealSubmoduleF (F := F) J := fun a =>
    ⟨a - σM (πM a), by
      have hπj : π (a - σM (πM a)) = 0 := by
        rw [map_sub, hσMπ a, sub_self]
      have hmem : a - σM (πM a) ∈ RingHom.ker (π : A →+* BlockQuot F 0) := by
        rw [RingHom.mem_ker]
        exact hπj
      rw [hker] at hmem
      exact hmem⟩
  have jPart_add : ∀ a b : A, jPart (a + b) = jPart a + jPart b := by
    intro a b
    apply Subtype.ext
    change a + b - σM (πM (a + b)) =
      (a - σM (πM a)) + (b - σM (πM b))
    rw [map_add, map_add]
    abel
  have jPart_smul : ∀ (c : F) (a : A), jPart (c • a) = c • jPart a := by
    intro c a
    apply Subtype.ext
    change c • a - σM (πM (c • a)) = c • (a - σM (πM a))
    rw [map_smul, map_smul, smul_sub]
  have hmulJ0 : ∀ x y : A, x ∈ J → y ∈ J → x * y = 0 := by
    intro x y hx hy
    have hmem : x * y ∈ J * J := Ideal.mul_mem_mul hx hy
    rw [hJ2] at hmem
    exact Ideal.mem_bot.mp hmem
  have hΦ_symm_apply : ∀ z : idealSubmoduleF (F := F) J,
      Φ (Φe.symm z) = z := fun z => Φe.apply_symm_apply z
  have jPart_mul : ∀ a b : A, jPart (a * b) =
      (⟨σM (πM a) * (jPart b : A),
          J.mul_mem_left (σM (πM a)) (jPart b).2⟩ : idealSubmoduleF (F := F) J) +
        (⟨(jPart a : A) * σM (πM b),
          J.mul_mem_right (σM (πM b)) (jPart a).2⟩ : idealSubmoduleF (F := F) J) := by
    intro a b
    apply Subtype.ext
    change a * b - σM (πM (a * b)) =
      σM (πM a) * (jPart b : A) + (jPart a : A) * σM (πM b)
    have hπab : πM (a * b) = πM a * πM b := map_mul πM a b
    rw [hπab]
    have ha : a = σM (πM a) + (jPart a : A) := by
      change a = σM (πM a) + (a - σM (πM a))
      abel
    have hb : b = σM (πM b) + (jPart b : A) := by
      change b = σM (πM b) + (b - σM (πM b))
      abel
    have hja := (jPart a).2
    have hjb := (jPart b).2
    have hzero : (jPart a : A) * (jPart b : A) = 0 := hmulJ0 _ _ hja hjb
    have hab : a * b = (σM (πM a) + (jPart a : A)) *
        (σM (πM b) + (jPart b : A)) := congrArg₂ (fun x y => x * y) ha hb
    calc a * b - σM (πM a * πM b)
        = (σM (πM a) + (jPart a : A)) * (σM (πM b) + (jPart b : A)) -
            σM (πM a) * σM (πM b) := by
            rw [hab, map_mul]
        _ = σM (πM a) * (jPart b : A) + (jPart a : A) * σM (πM b) +
              (jPart a : A) * (jPart b : A) := by noncomm_ring
        _ = σM (πM a) * (jPart b : A) + (jPart a : A) * σM (πM b) := by
            rw [hzero, add_zero]
  have hcoord_mul : ∀ a b : A,
      Φe.symm (jPart (a * b)) =
        πM a * Φe.symm (jPart b) + Φe.symm (jPart a) * πM b := by
    intro a b
    let Na := Φe.symm (jPart a)
    let Nb := Φe.symm (jPart b)
    let T : Matrix (Fin 2) (Fin 2) F := πM a * Nb + Na * πM b
    have hT : Φe T = jPart (a * b) := by
      apply Subtype.ext
      change (Φ T : A) = (jPart (a * b) : A)
      calc (Φ T : A) = σM (πM a) * (Φ Nb : A) +
            (Φ Na : A) * σM (πM b) := by
            change (Φ (πM a * Nb + Na * πM b) : A) = _
            rw [map_add]
            change (Φ (πM a * Nb) : A) + (Φ (Na * πM b) : A) = _
            rw [← hΦ_left, ← hΦ_right]
        _ = σM (πM a) * (jPart b : A) + (jPart a : A) * σM (πM b) := by
            rw [hΦ_symm_apply (jPart b), hΦ_symm_apply (jPart a)]
        _ = (jPart (a * b) : A) := by
            rw [jPart_mul]
            rfl
    calc Φe.symm (jPart (a * b)) = Φe.symm (Φe T) := by rw [hT]
      _ = T := Φe.symm_apply_apply T
  let toFun : A → Models.D8 F := fun a =>
    Matrix.of fun i j => ((πM a) i j, (Φe.symm (jPart a)) i j)
  have hD8fst : ∀ a : A, Models.d8Fst F (toFun a) = πM a := by
    intro a
    ext i j
    rfl
  have hD8snd : ∀ a : A, Models.d8Snd F (toFun a) = Φe.symm (jPart a) := by
    intro a
    ext i j
    rfl
  have htoFun_add : ∀ a b : A, toFun (a + b) = toFun a + toFun b := by
    intro a b
    ext i j
    · change (πM (a + b)) i j = (πM a + πM b) i j
      rw [map_add]
    · change (Φe.symm (jPart (a + b))) i j =
        (Φe.symm (jPart a) + Φe.symm (jPart b)) i j
      rw [jPart_add, map_add]
  have htoFun_smul : ∀ (c : F) (a : A), toFun (c • a) = c • toFun a := by
    intro c a
    ext i j
    · change (πM (c • a)) i j = (c • πM a) i j
      rw [map_smul]
    · change (Φe.symm (jPart (c • a))) i j =
        (c • Φe.symm (jPart a)) i j
      rw [jPart_smul, map_smul]
  have htoFun_mul : ∀ a b : A, toFun (a * b) = toFun a * toFun b := by
    intro a b
    have hfst : Models.d8Fst F (toFun (a * b)) =
        Models.d8Fst F (toFun a * toFun b) := by
      rw [Models.d8Fst_mul, hD8fst (a * b), hD8fst a, hD8fst b, map_mul]
    have hsnd : Models.d8Snd F (toFun (a * b)) =
        Models.d8Snd F (toFun a * toFun b) := by
      rw [Models.d8Snd_mul, hD8snd (a * b), hD8fst a, hD8snd b,
        hD8snd a, hD8fst b]
      exact hcoord_mul a b
    ext i j
    · exact congrFun (congrFun hfst i) j
    · exact congrFun (congrFun hsnd i) j
  have htoFun_one : toFun 1 = 1 := by
    have hfst : Models.d8Fst F (toFun 1) = 1 := by
      rw [hD8fst, map_one]
    have hsnd : Models.d8Snd F (toFun 1) = 0 := by
      rw [hD8snd]
      have hj1 : jPart 1 = 0 := by
        apply Subtype.ext
        change (1 : A) - σM (πM 1) = 0
        rw [map_one, map_one, sub_self]
      rw [hj1, map_zero]
    ext i j
    · have h := congrFun (congrFun hfst i) j
      simp only [Models.d8Fst, Matrix.of_apply] at h
      have h2 : TrivSqZeroExt.fst ((1 : Models.D8 F) i j) =
          (1 : Matrix (Fin 2) (Fin 2) F) i j := by
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.one_apply, if_true, TrivSqZeroExt.fst_one]
        · simp only [Matrix.one_apply, if_neg hij, TrivSqZeroExt.fst_zero]
      rw [h2]
      exact h
    · have h := congrFun (congrFun hsnd i) j
      simp only [Models.d8Snd, Matrix.of_apply] at h
      have h2 : TrivSqZeroExt.snd ((1 : Models.D8 F) i j) =
          (0 : Matrix (Fin 2) (Fin 2) F) i j := by
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.one_apply, if_true, TrivSqZeroExt.snd_one,
            Matrix.zero_apply]
        · simp only [Matrix.one_apply, if_neg hij, TrivSqZeroExt.snd_zero,
            Matrix.zero_apply]
      rw [h2]
      exact h
  let toLin : A →ₗ[F] Models.D8 F :=
    { toFun := toFun
      map_add' := htoFun_add
      map_smul' := htoFun_smul }
  have htoLin_ker : ∀ a : A, toLin a = 0 → a = 0 := by
    intro a ha
    have hπMa : πM a = 0 := by
      have h : Models.d8Fst F (toFun a) = Models.d8Fst F (0 : Models.D8 F) := by
        change Models.d8Fst F (toLin a) = Models.d8Fst F 0
        rw [ha]
      rw [hD8fst a, Models.d8Fst_zero F] at h
      exact h
    have hjzero : jPart a = 0 := by
      have h : Models.d8Snd F (toFun a) = Models.d8Snd F (0 : Models.D8 F) := by
        change Models.d8Snd F (toLin a) = Models.d8Snd F 0
        rw [ha]
      rw [hD8snd a, Models.d8Snd_zero F] at h
      have h' := congrArg Φe h
      simpa only [Φe.apply_symm_apply, map_zero] using h'
    have hval : a - σM (πM a) = 0 := by
      have := congrArg Subtype.val hjzero
      exact this
    rw [hπMa, map_zero, sub_zero] at hval
    exact hval
  have htoLin_inj : Function.Injective toLin := by
    intro a b hab
    have hzero : toLin (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    have hsub := htoLin_ker (a - b) hzero
    exact sub_eq_zero.mp hsub
  have htoLin_surj : Function.Surjective toLin := by
    have hD8dim : Module.finrank F (Models.D8 F) = 8 :=
      Zpd.Dim8Defects.finrank_D8 (F := F)
    haveI : FiniteDimensional F (Models.D8 F) :=
      FiniteDimensional.of_finrank_pos (by rw [hD8dim]; norm_num)
    have hfin8 : Module.finrank F A = Module.finrank F (Models.D8 F) := by
      rw [hdim, hD8dim]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin8).mp htoLin_inj
  let toAlg : A →ₐ[F] Models.D8 F := AlgHom.ofLinearMap toLin htoFun_one htoFun_mul
  exact ⟨AlgEquiv.ofBijective toAlg ⟨htoLin_inj, htoLin_surj⟩⟩

end T0D8
