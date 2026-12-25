import Research.Zpd.Dim7GenNonnilR3


/-!
# The `(1,1,2,3)` Peirce case: canonical-framework reduction to `R3b`

This module redeclares the normalized bases and reindexed Peirce basis for
`(S,X,Y,C) = (1,1,2,3)` on the canonical `Dim7Peirce` carrier, then proves
`IsIso A R3b`.
-/

open LinearMap
open FiniteDimensional
open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

theorem r3_112_normalized_bases (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hS : Module.finrank K (ZpdPeirce.S (K := K) e) = 1)
    (hX : Module.finrank K (ZpdPeirce.X (K := K) e) = 1)
    (hY : Module.finrank K (ZpdPeirce.Y (K := K) e) = 2)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3) :
    ∃ (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
      (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
      (bY : Module.Basis (Fin 2) K (ZpdPeirce.Y (K := K) e))
      (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)),
      (bS 0 : AlgCarrier A) = e ∧
      (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) =
        (bC 0 : AlgCarrier A) ∧
      (bC 0 : AlgCarrier A) ≠ 0 ∧
      (bY 1 : AlgCarrier A) * (bX 0 : AlgCarrier A) = 0 := by
  let S := ZpdPeirce.S (K := K) e
  let X := ZpdPeirce.X (K := K) e
  let Y := ZpdPeirce.Y (K := K) e
  let C := ZpdPeirce.C (K := K) e
  obtain ⟨hXl, hCl, hYr, hCr, hC2, hYXdim⟩ :=
    r3_211_peirce_structure A e he hA hr hX
  have hYX_ne : ZpdPeirce.YX (K := K) e ≠ ⊥ := by
    intro hbot
    have hzero : Module.finrank K (ZpdPeirce.YX (K := K) e) = 0 :=
      (Submodule.finrank_eq_zero).mpr hbot
    rw [hYXdim] at hzero
    exact Nat.zero_ne_one hzero.symm
  obtain ⟨y, x, hyY, hxX, hxy⟩ :=
    exists_mul_ne_zero_of_mulSpan_ne_bot (K := K) hYX_ne
  let xX : X := ⟨x, hxX⟩
  have hxX_ne : xX ≠ 0 := by
    intro h0
    have hx0 : x = 0 := congrArg Subtype.val h0
    rw [hx0, mul_zero] at hxy
    exact hxy rfl
  let bX : Module.Basis (Fin 1) K X :=
    basisSingleton (Fin 1) (K := K) hX xX hxX_ne
  have hbX0 : (bX 0 : AlgCarrier A) = x := by simp [bX, xX]
  let yY : Y := ⟨y, hyY⟩
  have hbYx_ne : (yY : AlgCarrier A) * (bX 0 : AlgCarrier A) ≠ 0 := by
    simpa [hbX0, yY] using hxy
  -- the map `Y → YX`, `z ↦ z * x`, has one-dimensional range
  let ψ : Y →ₗ[K] AlgCarrier A := (LinearMap.mulRight K x).comp Y.subtype
  have hψ_apply (z : Y) : ψ z = (z : AlgCarrier A) * x := rfl
  have hrange_le : LinearMap.range ψ ≤ ZpdPeirce.YX (K := K) e := by
    rintro z ⟨u, rfl⟩
    exact ZpdPeirce.mul_mem_mulSpan u.2 hxX
  have hrange_ne : LinearMap.range ψ ≠ ⊥ := by
    intro hbot
    have hm : ψ yY ∈ LinearMap.range ψ := LinearMap.mem_range_self ψ yY
    rw [hbot, Submodule.mem_bot] at hm
    have hzero : y * x = 0 := by
      have h := hψ_apply yY
      rw [h] at hm
      simpa [yY] using hm
    exact hxy hzero
  have hrange_le_one : Module.finrank K (LinearMap.range ψ) ≤ 1 := by
    have h := Submodule.finrank_mono hrange_le
    rw [hYXdim] at h
    exact h
  have hrange_pos : 1 ≤ Module.finrank K (LinearMap.range ψ) :=
    Submodule.one_le_finrank_iff.mpr hrange_ne
  have hrange_dim : Module.finrank K (LinearMap.range ψ) = 1 :=
    le_antisymm hrange_le_one hrange_pos
  have hkerdim : Module.finrank K (LinearMap.ker ψ) = 1 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hrange_dim, hY] at hrank
    linarith
  let bk : Module.Basis (Fin 1) K (LinearMap.ker ψ) :=
    Module.finBasisOfFinrankEq K (LinearMap.ker ψ) hkerdim
  let y1Y : Y := (bk 0 : LinearMap.ker ψ).1
  have hy1_ne : y1Y ≠ 0 := by
    intro hzero
    have hbk0 : (bk 0 : LinearMap.ker ψ) = 0 := by
      apply Subtype.ext
      exact hzero
    exact Module.Basis.ne_zero bk 0 hbk0
  have hy1_kernel : ψ y1Y = 0 := (bk 0 : LinearMap.ker ψ).2
  have hy1_mul : (y1Y : AlgCarrier A) * x = 0 := by
    have h := hy1_kernel
    rwa [hψ_apply] at h
  have hnot_smul : ∀ c : K, c • y1Y ≠ yY := by
    intro c hc
    have hψc : ψ (c • y1Y) = 0 := by
      rw [map_smul, hy1_kernel, smul_zero]
    have hψy : ψ yY = y * x := by
      simpa [yY] using hψ_apply yY
    have hc' := congrArg ψ hc
    rw [hψc, hψy] at hc'
    exact hxy hc'.symm
  have hlin : LinearIndependent K ![yY, y1Y] :=
    linearIndependent_fin2_of_not_smul (K := K) yY y1Y hy1_ne hnot_smul
  let bY : Module.Basis (Fin 2) K Y :=
    basisOfLinearIndependentOfCardEqFinrank (K := K) (V := Y)
      (b := ![yY, y1Y]) hlin (by rw [Fintype.card_fin, hY])
  have hbY0 : (bY 0 : Y) = yY := by
    change (basisOfLinearIndependentOfCardEqFinrank (K := K)
      (b := ![yY, y1Y]) hlin _) 0 = yY
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero]
  have hbY1 : (bY 1 : Y) = y1Y := by
    change (basisOfLinearIndependentOfCardEqFinrank (K := K)
      (b := ![yY, y1Y]) hlin _) 1 = y1Y
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_one,
      Matrix.cons_val_zero]
  have hbX0_ne : (bX 0 : AlgCarrier A) ≠ 0 := by
    intro h0
    have : bX 0 = 0 := by apply Subtype.ext; exact h0
    exact Module.Basis.ne_zero bX 0 this
  have hYXeq : (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) ≠ 0 := by
    rw [hbY0]; exact hbYx_ne
  have hY1Xeq : (bY 1 : AlgCarrier A) * (bX 0 : AlgCarrier A) = 0 := by
    rw [hbY1, hbX0]; exact hy1_mul
  -- basis of `S`
  have heS : e ∈ S := (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have heS_ne : (⟨e, heS⟩ : S) ≠ 0 := by
    intro h0; exact hne (congrArg Subtype.val h0)
  let bS : Module.Basis (Fin 1) K S :=
    basisSingleton (Fin 1) (K := K) hS ⟨e, heS⟩ heS_ne
  have hbS0 : (bS 0 : AlgCarrier A) = e := by simp [bS]
  -- basis of `C` starting with `y * x`
  have hwC : (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) ∈ C :=
    ZpdPeirce.mul_mem_C_of_mem_Y_of_mem_X he (bY 0).2 (bX 0).2
  let wC : C := ⟨(bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A), hwC⟩
  have hwC_ne : wC ≠ 0 := by
    intro h0; exact hYXeq (congrArg Subtype.val h0)
  let bC : Module.Basis (Fin 3) K C :=
    basisFin3WithFirst (K := K) hr wC hwC_ne
  have hbC0 : (bC 0 : AlgCarrier A) =
      (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) :=
    congrArg Subtype.val (basisFin3WithFirst_zero (K := K) hr wC hwC_ne)
  have hbC_ne : (bC 0 : AlgCarrier A) ≠ 0 := by rwa [hbC0]
  exact ⟨bS, bX, bY, bC, hbS0, hbC0.symm, hbC_ne, hY1Xeq⟩

/-! ## Reindexed basis for the `(1,1,2,3)` case -/

def r3_112IndexEquiv :
    (Fin 1 ⊕ (Fin 1 ⊕ (Fin 2 ⊕ Fin 3))) ≃ Fin 7 :=
  (Equiv.sumCongr (Equiv.refl (Fin 1))
    ((Equiv.sumCongr (Equiv.refl (Fin 1)) finSumFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv

noncomputable def r3_112Basis {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 2) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    Module.Basis (Fin 7) K A :=
  (peirceBasisGen (K := K) e he bS bX bY bC).reindex r3_112IndexEquiv

@[simp] lemma r3_112Basis_zero {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 2) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_112Basis (K := K) e he bS bX bY bC 0 = (bS 0 : A) := by
  have hidx : r3_112IndexEquiv.symm (0 : Fin 7) = Sum.inl (0 : Fin 1) := by
    apply (r3_112IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext; rfl
  rw [r3_112Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_S (K := K) e he bS bX bY bC 0

@[simp] lemma r3_112Basis_one {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 2) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_112Basis (K := K) e he bS bX bY bC 1 = (bX 0 : A) := by
  have hidx : r3_112IndexEquiv.symm (1 : Fin 7) =
      Sum.inr (Sum.inl (0 : Fin 1)) := by
    apply (r3_112IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext; rfl
  rw [r3_112Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_X (K := K) e he bS bX bY bC 0

@[simp] lemma r3_112Basis_two {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 2) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_112Basis (K := K) e he bS bX bY bC 2 = (bY 0 : A) := by
  have hidx : r3_112IndexEquiv.symm (2 : Fin 7) =
      Sum.inr (Sum.inr (Sum.inl (0 : Fin 2))) := by
    apply (r3_112IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext; rfl
  rw [r3_112Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_Y (K := K) e he bS bX bY bC 0

@[simp] lemma r3_112Basis_three {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 2) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_112Basis (K := K) e he bS bX bY bC 3 = (bY 1 : A) := by
  have hidx : r3_112IndexEquiv.symm (3 : Fin 7) =
      Sum.inr (Sum.inr (Sum.inl (1 : Fin 2))) := by
    apply (r3_112IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext; rfl
  rw [r3_112Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_Y (K := K) e he bS bX bY bC 1

@[simp] lemma r3_112Basis_four {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 2) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_112Basis (K := K) e he bS bX bY bC 4 = (bC 0 : A) := by
  have hidx : r3_112IndexEquiv.symm (4 : Fin 7) =
      Sum.inr (Sum.inr (Sum.inr (0 : Fin 3))) := by
    apply (r3_112IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext; rfl
  rw [r3_112Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_C (K := K) e he bS bX bY bC 0

@[simp] lemma r3_112Basis_five {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 2) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_112Basis (K := K) e he bS bX bY bC 5 = (bC 1 : A) := by
  have hidx : r3_112IndexEquiv.symm (5 : Fin 7) =
      Sum.inr (Sum.inr (Sum.inr (1 : Fin 3))) := by
    apply (r3_112IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext; rfl
  rw [r3_112Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_C (K := K) e he bS bX bY bC 1

@[simp] lemma r3_112Basis_six {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 2) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_112Basis (K := K) e he bS bX bY bC 6 = (bC 2 : A) := by
  have hidx : r3_112IndexEquiv.symm (6 : Fin 7) =
      Sum.inr (Sum.inr (Sum.inr (2 : Fin 3))) := by
    apply (r3_112IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext; rfl
  rw [r3_112Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_C (K := K) e he bS bX bY bC 2

theorem isIso_R3b_of_112 (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hS : Module.finrank K (ZpdPeirce.S (K := K) e) = 1)
    (hX : Module.finrank K (ZpdPeirce.X (K := K) e) = 1)
    (hY : Module.finrank K (ZpdPeirce.Y (K := K) e) = 2)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3) :
    IsIso A (R3b (K := K)) := by
  let S := ZpdPeirce.S (K := K) e
  let X := ZpdPeirce.X (K := K) e
  let Y := ZpdPeirce.Y (K := K) e
  let C := ZpdPeirce.C (K := K) e
  obtain ⟨bS, bX, bY, bC, hbS0, hYx, hCne, hY1x⟩ :=
    r3_112_normalized_bases A e he hne hA hS hX hY hr
  obtain ⟨hXl, hCl, _hYr, _hCr, _hC2, _hYXdim⟩ :=
    r3_211_peirce_structure A e he hA hr hX
  let B : Module.Basis (Fin 7) K (AlgCarrier A) :=
    r3_112Basis (K := K) e he bS bX bY bC
  let wc : Fin 7 → AlgCarrier A := fun i => B i
  let w : Fin 7 → V7 K := fun i => toV A (wc i)
  have hw_li : LinearIndependent K w := by
    change LinearIndependent K (fun i => carrierEquiv A (B i))
    exact B.linearIndependent.map' (carrierEquiv A).toLinearMap
      (by rw [LinearMap.ker_eq_bot]; exact (carrierEquiv A).injective)
  have hv0 : wc 0 = e := by
    change (r3_112Basis (K := K) e he bS bX bY bC 0 : AlgCarrier A) = e
    rw [r3_112Basis_zero]
    exact hbS0
  have hv1 : wc 1 = (bX 0 : AlgCarrier A) := by
    change (r3_112Basis (K := K) e he bS bX bY bC 1 : AlgCarrier A) =
      (bX 0 : AlgCarrier A)
    rw [r3_112Basis_one]
  have hv2 : wc 2 = (bY 0 : AlgCarrier A) := by
    change (r3_112Basis (K := K) e he bS bX bY bC 2 : AlgCarrier A) =
      (bY 0 : AlgCarrier A)
    rw [r3_112Basis_two]
  have hv3 : wc 3 = (bY 1 : AlgCarrier A) := by
    change (r3_112Basis (K := K) e he bS bX bY bC 3 : AlgCarrier A) =
      (bY 1 : AlgCarrier A)
    rw [r3_112Basis_three]
  have hv4 : wc 4 = (bC 0 : AlgCarrier A) := by
    change (r3_112Basis (K := K) e he bS bX bY bC 4 : AlgCarrier A) =
      (bC 0 : AlgCarrier A)
    rw [r3_112Basis_four]
  have hv5 : wc 5 = (bC 1 : AlgCarrier A) := by
    change (r3_112Basis (K := K) e he bS bX bY bC 5 : AlgCarrier A) =
      (bC 1 : AlgCarrier A)
    rw [r3_112Basis_five]
  have hv6 : wc 6 = (bC 2 : AlgCarrier A) := by
    change (r3_112Basis (K := K) e he bS bX bY bC 6 : AlgCarrier A) =
      (bC 2 : AlgCarrier A)
    rw [r3_112Basis_six]
  have hm0S : wc 0 ∈ S := by
    rw [hv0]; exact (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have hm1X : wc 1 ∈ X := by rw [hv1]; exact (bX 0).2
  have hm2Y : wc 2 ∈ Y := by rw [hv2]; exact (bY 0).2
  have hm3Y : wc 3 ∈ Y := by rw [hv3]; exact (bY 1).2
  have hm4C : wc 4 ∈ C := by rw [hv4]; exact (bC 0).2
  have hm5C : wc 5 ∈ C := by rw [hv5]; exact (bC 1).2
  have hm6C : wc 6 ∈ C := by rw [hv6]; exact (bC 2).2
  have hXYzero : ∀ a b : AlgCarrier A, a ∈ X → b ∈ Y → a * b = 0 := by
    intro a b ha hb
    have ha' : a ∈ ZpdPeirce.Xl (K := K) e := by rw [hXl]; exact ha
    exact (mem_Xl_imp A e ha').2.1 b hb
  have hXCzero : ∀ a b : AlgCarrier A, a ∈ X → b ∈ C → a * b = 0 := by
    intro a b ha hb
    have ha' : a ∈ ZpdPeirce.Xl (K := K) e := by rw [hXl]; exact ha
    exact (mem_Xl_imp A e ha').2.2 b hb
  have hCYzero : ∀ a b : AlgCarrier A, a ∈ C → b ∈ Y → a * b = 0 := by
    intro a b ha hb
    have ha' : a ∈ ZpdPeirce.Cl (K := K) e := by rw [hCl]; exact ha
    exact (mem_Cl_imp A e ha').2.1 b hb
  have hCCzero : ∀ a b : AlgCarrier A, a ∈ C → b ∈ C → a * b = 0 := by
    intro a b ha hb
    have ha' : a ∈ ZpdPeirce.Cl (K := K) e := by rw [hCl]; exact ha
    exact (mem_Cl_imp A e ha').2.2 b hb
  have h00 : A.mul (toV A (wc 0)) (toV A (wc 0)) = toV A (wc 0) := by
    rw [← toV_mul]; exact congrArg (toV A) (by rw [hv0]; exact he)
  have h01 : A.mul (toV A (wc 0)) (toV A (wc 1)) = toV A (wc 1) := by
    rw [← toV_mul]; apply congrArg (toV A)
    rw [hv0]
    exact ((ZpdPeirce.mem_X_iff he (wc 1)).mp hm1X).1
  have h20 : A.mul (toV A (wc 2)) (toV A (wc 0)) = toV A (wc 2) := by
    rw [← toV_mul]; apply congrArg (toV A)
    rw [hv0]
    exact ((ZpdPeirce.mem_Y_iff he (wc 2)).mp hm2Y).2
  have h30 : A.mul (toV A (wc 3)) (toV A (wc 0)) = toV A (wc 3) := by
    rw [← toV_mul]; apply congrArg (toV A)
    rw [hv0]
    exact ((ZpdPeirce.mem_Y_iff he (wc 3)).mp hm3Y).2
  have h21 : A.mul (toV A (wc 2)) (toV A (wc 1)) = toV A (wc 4) := by
    rw [← toV_mul]; apply congrArg (toV A)
    rw [hv2, hv1, hv4]
    exact hYx
  have h31 : A.mul (toV A (wc 3)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]; apply congrArg (toV A)
    rw [hv3, hv1]
    exact hY1x
  have hp_0_2 : A.mul (toV A (wc 0)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_Y he hm0S hm2Y)
  have hp_0_3 : A.mul (toV A (wc 0)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_Y he hm0S hm3Y)
  have hp_0_4 : A.mul (toV A (wc 0)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hm0S hm4C)
  have hp_0_5 : A.mul (toV A (wc 0)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hm0S hm5C)
  have hp_0_6 : A.mul (toV A (wc 0)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hm0S hm6C)
  have hp_1_0 : A.mul (toV A (wc 1)) (toV A (wc 0)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_S he hm1X hm0S)
  have hp_1_1 : A.mul (toV A (wc 1)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_X he hm1X hm1X)
  have hp_1_2 : A.mul (toV A (wc 1)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hXYzero (wc 1) (wc 2) hm1X hm2Y)
  have hp_1_3 : A.mul (toV A (wc 1)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hXYzero (wc 1) (wc 3) hm1X hm3Y)
  have hp_1_4 : A.mul (toV A (wc 1)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hXCzero (wc 1) (wc 4) hm1X hm4C)
  have hp_1_5 : A.mul (toV A (wc 1)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hXCzero (wc 1) (wc 5) hm1X hm5C)
  have hp_1_6 : A.mul (toV A (wc 1)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hXCzero (wc 1) (wc 6) hm1X hm6C)
  have hp_2_2 : A.mul (toV A (wc 2)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_Y he hm2Y hm2Y)
  have hp_2_3 : A.mul (toV A (wc 2)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_Y he hm2Y hm3Y)
  have hp_2_4 : A.mul (toV A (wc 2)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hm2Y hm4C)
  have hp_2_5 : A.mul (toV A (wc 2)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hm2Y hm5C)
  have hp_2_6 : A.mul (toV A (wc 2)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hm2Y hm6C)
  have hp_3_2 : A.mul (toV A (wc 3)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_Y he hm3Y hm2Y)
  have hp_3_3 : A.mul (toV A (wc 3)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_Y he hm3Y hm3Y)
  have hp_3_4 : A.mul (toV A (wc 3)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hm3Y hm4C)
  have hp_3_5 : A.mul (toV A (wc 3)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hm3Y hm5C)
  have hp_3_6 : A.mul (toV A (wc 3)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hm3Y hm6C)
  have hp_4_0 : A.mul (toV A (wc 4)) (toV A (wc 0)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he hm4C hm0S)
  have hp_4_1 : A.mul (toV A (wc 4)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he hm4C hm1X)
  have hp_4_2 : A.mul (toV A (wc 4)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCYzero (wc 4) (wc 2) hm4C hm2Y)
  have hp_4_3 : A.mul (toV A (wc 4)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCYzero (wc 4) (wc 3) hm4C hm3Y)
  have hp_4_4 : A.mul (toV A (wc 4)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 4) (wc 4) hm4C hm4C)
  have hp_4_5 : A.mul (toV A (wc 4)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 4) (wc 5) hm4C hm5C)
  have hp_4_6 : A.mul (toV A (wc 4)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 4) (wc 6) hm4C hm6C)
  have hp_5_0 : A.mul (toV A (wc 5)) (toV A (wc 0)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he hm5C hm0S)
  have hp_5_1 : A.mul (toV A (wc 5)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he hm5C hm1X)
  have hp_5_2 : A.mul (toV A (wc 5)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCYzero (wc 5) (wc 2) hm5C hm2Y)
  have hp_5_3 : A.mul (toV A (wc 5)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCYzero (wc 5) (wc 3) hm5C hm3Y)
  have hp_5_4 : A.mul (toV A (wc 5)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 5) (wc 4) hm5C hm4C)
  have hp_5_5 : A.mul (toV A (wc 5)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 5) (wc 5) hm5C hm5C)
  have hp_5_6 : A.mul (toV A (wc 5)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 5) (wc 6) hm5C hm6C)
  have hp_6_0 : A.mul (toV A (wc 6)) (toV A (wc 0)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he hm6C hm0S)
  have hp_6_1 : A.mul (toV A (wc 6)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he hm6C hm1X)
  have hp_6_2 : A.mul (toV A (wc 6)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCYzero (wc 6) (wc 2) hm6C hm2Y)
  have hp_6_3 : A.mul (toV A (wc 6)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCYzero (wc 6) (wc 3) hm6C hm3Y)
  have hp_6_4 : A.mul (toV A (wc 6)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 6) (wc 4) hm6C hm4C)
  have hp_6_5 : A.mul (toV A (wc 6)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 6) (wc 5) hm6C hm5C)
  have hp_6_6 : A.mul (toV A (wc 6)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 6) (wc 6) hm6C hm6C)
  have hAeq : ∀ i j : Fin 7,
      A.mul (w i) (w j) =
        ∑ l : Fin 7, ((R3b (K := K)).n i j l : K) • w l := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [R3b, Alg7Gen.ofAlg7, Zpd.Dim7.R3b, Alg7.ofTable, nR3b, w, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, smul_zero, add_zero, zero_add,
        Fin.zero_eta, Fin.mk_one, Fin.succ_zero_eq_one, Fin.reduceSucc, Fin.reduceFinMk,
        h00, h01, h20, h30, h21, h31,
        h00, h01, hp_0_2, hp_0_3, hp_0_4, hp_0_5, hp_0_6, hp_1_0,
        hp_1_1, hp_1_2, hp_1_3, hp_1_4, hp_1_5, hp_1_6, h20, h21,
        hp_2_2, hp_2_3, hp_2_4, hp_2_5, hp_2_6, h30, h31, hp_3_2,
        hp_3_3, hp_3_4, hp_3_5, hp_3_6, hp_4_0, hp_4_1, hp_4_2, hp_4_3,
        hp_4_4, hp_4_5, hp_4_6, hp_5_0, hp_5_1, hp_5_2, hp_5_3, hp_5_4,
        hp_5_5, hp_5_6, hp_6_0, hp_6_1, hp_6_2, hp_6_3, hp_6_4, hp_6_5,
        hp_6_6
        ]
  exact isIso_of_basis_table A (R3b (K := K)) w hw_li hAeq

end ZpdGenNonnil
