import Research.Zpd.Dim7GenNonnilR3


/-!
# Isomorphism identifications for the `r = 3` Peirce cases

This file converts the normalized Peirce bases of the `(2,1,1)` and
`(1,2,1)` cases into the explicit structure-constant tables `R3a`, `R3d`,
and `R3c`.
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

/-! ## Index equivalences and reindexed Peirce bases -/

def r3_211IndexEquiv :
    (Fin 2 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin 3))) ≃ Fin 7 :=
  (Equiv.sumCongr (Equiv.refl (Fin 2))
    ((Equiv.sumCongr (Equiv.refl (Fin 1)) finSumFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv

def r3_121IndexEquiv :
    (Fin 1 ⊕ (Fin 2 ⊕ (Fin 1 ⊕ Fin 3))) ≃ Fin 7 :=
  (Equiv.sumCongr (Equiv.refl (Fin 1))
    ((Equiv.sumCongr (Equiv.refl (Fin 2)) finSumFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv

noncomputable def r3_211Basis {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 2) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    Module.Basis (Fin 7) K A :=
  (peirceBasisGen (K := K) e he bS bX bY bC).reindex r3_211IndexEquiv

noncomputable def r3_121Basis {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 2) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    Module.Basis (Fin 7) K A :=
  (peirceBasisGen (K := K) e he bS bX bY bC).reindex r3_121IndexEquiv

@[simp] lemma r3_211Basis_zero {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 2) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_211Basis (K := K) e he bS bX bY bC 0 = (bS 0 : A) := by
  have hidx : r3_211IndexEquiv.symm (0 : Fin 7) = Sum.inl (0 : Fin 2) := by
    apply (r3_211IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_211Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_S (K := K) e he bS bX bY bC 0

@[simp] lemma r3_211Basis_one {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 2) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_211Basis (K := K) e he bS bX bY bC 1 = (bS 1 : A) := by
  have hidx : r3_211IndexEquiv.symm (1 : Fin 7) = Sum.inl (1 : Fin 2) := by
    apply (r3_211IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_211Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_S (K := K) e he bS bX bY bC 1

@[simp] lemma r3_211Basis_two {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 2) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_211Basis (K := K) e he bS bX bY bC 2 = (bX 0 : A) := by
  have hidx : r3_211IndexEquiv.symm (2 : Fin 7) =
      Sum.inr (Sum.inl (0 : Fin 1)) := by
    apply (r3_211IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_211Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_X (K := K) e he bS bX bY bC 0

@[simp] lemma r3_211Basis_three {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 2) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_211Basis (K := K) e he bS bX bY bC 3 = (bY 0 : A) := by
  have hidx : r3_211IndexEquiv.symm (3 : Fin 7) =
      Sum.inr (Sum.inr (Sum.inl (0 : Fin 1))) := by
    apply (r3_211IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_211Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_Y (K := K) e he bS bX bY bC 0

@[simp] lemma r3_211Basis_four {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 2) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_211Basis (K := K) e he bS bX bY bC 4 = (bC 0 : A) := by
  have hidx : r3_211IndexEquiv.symm (4 : Fin 7) =
      Sum.inr (Sum.inr (Sum.inr (0 : Fin 3))) := by
    apply (r3_211IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_211Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_C (K := K) e he bS bX bY bC 0

@[simp] lemma r3_211Basis_five {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 2) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_211Basis (K := K) e he bS bX bY bC 5 = (bC 1 : A) := by
  have hidx : r3_211IndexEquiv.symm (5 : Fin 7) =
      Sum.inr (Sum.inr (Sum.inr (1 : Fin 3))) := by
    apply (r3_211IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_211Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_C (K := K) e he bS bX bY bC 1

@[simp] lemma r3_211Basis_six {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 2) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_211Basis (K := K) e he bS bX bY bC 6 = (bC 2 : A) := by
  have hidx : r3_211IndexEquiv.symm (6 : Fin 7) =
      Sum.inr (Sum.inr (Sum.inr (2 : Fin 3))) := by
    apply (r3_211IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_211Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_C (K := K) e he bS bX bY bC 2

@[simp] lemma r3_121Basis_zero {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 2) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_121Basis (K := K) e he bS bX bY bC 0 = (bS 0 : A) := by
  have hidx : r3_121IndexEquiv.symm (0 : Fin 7) = Sum.inl (0 : Fin 1) := by
    apply (r3_121IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_121Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_S (K := K) e he bS bX bY bC 0

@[simp] lemma r3_121Basis_one {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 2) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_121Basis (K := K) e he bS bX bY bC 1 = (bX 0 : A) := by
  have hidx : r3_121IndexEquiv.symm (1 : Fin 7) =
      Sum.inr (Sum.inl (0 : Fin 2)) := by
    apply (r3_121IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_121Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_X (K := K) e he bS bX bY bC 0

@[simp] lemma r3_121Basis_two {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 2) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_121Basis (K := K) e he bS bX bY bC 2 = (bX 1 : A) := by
  have hidx : r3_121IndexEquiv.symm (2 : Fin 7) =
      Sum.inr (Sum.inl (1 : Fin 2)) := by
    apply (r3_121IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_121Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_X (K := K) e he bS bX bY bC 1

@[simp] lemma r3_121Basis_three {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 2) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_121Basis (K := K) e he bS bX bY bC 3 = (bY 0 : A) := by
  have hidx : r3_121IndexEquiv.symm (3 : Fin 7) =
      Sum.inr (Sum.inr (Sum.inl (0 : Fin 1))) := by
    apply (r3_121IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_121Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_Y (K := K) e he bS bX bY bC 0

@[simp] lemma r3_121Basis_four {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 2) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_121Basis (K := K) e he bS bX bY bC 4 = (bC 0 : A) := by
  have hidx : r3_121IndexEquiv.symm (4 : Fin 7) =
      Sum.inr (Sum.inr (Sum.inr (0 : Fin 3))) := by
    apply (r3_121IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_121Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_C (K := K) e he bS bX bY bC 0

@[simp] lemma r3_121Basis_five {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 2) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_121Basis (K := K) e he bS bX bY bC 5 = (bC 1 : A) := by
  have hidx : r3_121IndexEquiv.symm (5 : Fin 7) =
      Sum.inr (Sum.inr (Sum.inr (1 : Fin 3))) := by
    apply (r3_121IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_121Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_C (K := K) e he bS bX bY bC 1

@[simp] lemma r3_121Basis_six {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 2) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)) :
    r3_121Basis (K := K) e he bS bX bY bC 6 = (bC 2 : A) := by
  have hidx : r3_121IndexEquiv.symm (6 : Fin 7) =
      Sum.inr (Sum.inr (Sum.inr (2 : Fin 3))) := by
    apply (r3_121IndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r3_121Basis, Module.Basis.reindex_apply, hidx]
  exact peirceBasisGen_apply_C (K := K) e he bS bX bY bC 2

/-! ## The `(1,2,1,3)` case is `R3c` -/

theorem isIso_R3c_of_121 (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hS : Module.finrank K (ZpdPeirce.S (K := K) e) = 1)
    (hX : Module.finrank K (ZpdPeirce.X (K := K) e) = 2)
    (hY : Module.finrank K (ZpdPeirce.Y (K := K) e) = 1)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3) :
    IsIso A (R3c (K := K)) := by
  let S := ZpdPeirce.S (K := K) e
  let X := ZpdPeirce.X (K := K) e
  let Y := ZpdPeirce.Y (K := K) e
  let C := ZpdPeirce.C (K := K) e
  obtain ⟨bS, bX, bY, bC, hbS0, hYx, hCne, hYx1⟩ :=
    r3_121_normalized_bases A e he hne hA hS hX hY hr
  obtain ⟨hYr, hCr, hC2, _⟩ := r3_121_peirce_structure A e he hA hr hY
  let B : Module.Basis (Fin 7) K (AlgCarrier A) :=
    r3_121Basis (K := K) e he bS bX bY bC
  let wc : Fin 7 → AlgCarrier A := fun i => B i
  let w : Fin 7 → V7 K := fun i => toV A (wc i)
  have hw_li : LinearIndependent K w := by
    change LinearIndependent K (fun i => carrierEquiv A (B i))
    exact B.linearIndependent.map' (carrierEquiv A).toLinearMap
      (by rw [LinearMap.ker_eq_bot]; exact (carrierEquiv A).injective)
  have hv0 : wc 0 = e := by
    change (r3_121Basis (K := K) e he bS bX bY bC 0 : AlgCarrier A) = e
    rw [r3_121Basis_zero]
    exact hbS0
  have hv1 : wc 1 = (bX 0 : AlgCarrier A) := by
    change (r3_121Basis (K := K) e he bS bX bY bC 1 : AlgCarrier A) =
      (bX 0 : AlgCarrier A)
    rw [r3_121Basis_one]
  have hv2 : wc 2 = (bX 1 : AlgCarrier A) := by
    change (r3_121Basis (K := K) e he bS bX bY bC 2 : AlgCarrier A) =
      (bX 1 : AlgCarrier A)
    rw [r3_121Basis_two]
  have hv3 : wc 3 = (bY 0 : AlgCarrier A) := by
    change (r3_121Basis (K := K) e he bS bX bY bC 3 : AlgCarrier A) =
      (bY 0 : AlgCarrier A)
    rw [r3_121Basis_three]
  have hv4 : wc 4 = (bC 0 : AlgCarrier A) := by
    change (r3_121Basis (K := K) e he bS bX bY bC 4 : AlgCarrier A) =
      (bC 0 : AlgCarrier A)
    rw [r3_121Basis_four]
  have hv5 : wc 5 = (bC 1 : AlgCarrier A) := by
    change (r3_121Basis (K := K) e he bS bX bY bC 5 : AlgCarrier A) =
      (bC 1 : AlgCarrier A)
    rw [r3_121Basis_five]
  have hv6 : wc 6 = (bC 2 : AlgCarrier A) := by
    change (r3_121Basis (K := K) e he bS bX bY bC 6 : AlgCarrier A) =
      (bC 2 : AlgCarrier A)
    rw [r3_121Basis_six]
  have hm0S : wc 0 ∈ S := by
    rw [hv0]
    exact (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have hm1X : wc 1 ∈ X := by rw [hv1]; exact (bX 0).2
  have hm2X : wc 2 ∈ X := by rw [hv2]; exact (bX 1).2
  have hm3Y : wc 3 ∈ Y := by rw [hv3]; exact (bY 0).2
  have hm4C : wc 4 ∈ C := by rw [hv4]; exact (bC 0).2
  have hm5C : wc 5 ∈ C := by rw [hv5]; exact (bC 1).2
  have hm6C : wc 6 ∈ C := by rw [hv6]; exact (bC 2).2
  have hXYzero : ∀ a b : AlgCarrier A, a ∈ X → b ∈ Y → a * b = 0 := by
    intro a b ha hb
    have hb' : b ∈ ZpdPeirce.Yr (K := K) e := by rw [hYr]; exact hb
    exact (mem_Yr_imp A e hb').2.1 a ha
  have hXCzero : ∀ a b : AlgCarrier A, a ∈ X → b ∈ C → a * b = 0 := by
    intro a b ha hb
    have hb' : b ∈ ZpdPeirce.Cr (K := K) e := by rw [hCr]; exact hb
    exact (mem_Cr_imp A e hb').2.1 a ha
  have hCYzero : ∀ a b : AlgCarrier A, a ∈ C → b ∈ Y → a * b = 0 := by
    intro a b ha hb
    have hb' : b ∈ ZpdPeirce.Yr (K := K) e := by rw [hYr]; exact hb
    exact (mem_Yr_imp A e hb').2.2 a ha
  have hCCzero : ∀ a b : AlgCarrier A, a ∈ C → b ∈ C → a * b = 0 := by
    intro a b ha hb
    exact mul_eq_zero_of_mem_C2_bot A e hC2 ha hb
  -- nonzero (and one extra zero) products among the seven basis vectors
  have h00 : A.mul (toV A (wc 0)) (toV A (wc 0)) = toV A (wc 0) := by
    rw [← toV_mul]
    exact congrArg (toV A) (by rw [hv0]; exact he)
  have h01 : A.mul (toV A (wc 0)) (toV A (wc 1)) = toV A (wc 1) := by
    rw [← toV_mul]
    apply congrArg (toV A)
    rw [hv0]
    exact ((ZpdPeirce.mem_X_iff he (wc 1)).mp hm1X).1
  have h02 : A.mul (toV A (wc 0)) (toV A (wc 2)) = toV A (wc 2) := by
    rw [← toV_mul]
    apply congrArg (toV A)
    rw [hv0]
    exact ((ZpdPeirce.mem_X_iff he (wc 2)).mp hm2X).1
  have h30 : A.mul (toV A (wc 3)) (toV A (wc 0)) = toV A (wc 3) := by
    rw [← toV_mul]
    apply congrArg (toV A)
    rw [hv0]
    exact ((ZpdPeirce.mem_Y_iff he (wc 3)).mp hm3Y).2
  have h31 : A.mul (toV A (wc 3)) (toV A (wc 1)) = toV A (wc 4) := by
    rw [← toV_mul]
    apply congrArg (toV A)
    rw [hv3, hv1, hv4]
    exact hYx
  have h32 : A.mul (toV A (wc 3)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    apply congrArg (toV A)
    rw [hv3, hv2]
    exact hYx1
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
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_X he hm1X hm2X)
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
  have hp_2_0 : A.mul (toV A (wc 2)) (toV A (wc 0)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_S he hm2X hm0S)
  have hp_2_1 : A.mul (toV A (wc 2)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_X he hm2X hm1X)
  have hp_2_2 : A.mul (toV A (wc 2)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_X he hm2X hm2X)
  have hp_2_3 : A.mul (toV A (wc 2)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hXYzero (wc 2) (wc 3) hm2X hm3Y)
  have hp_2_4 : A.mul (toV A (wc 2)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hXCzero (wc 2) (wc 4) hm2X hm4C)
  have hp_2_5 : A.mul (toV A (wc 2)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hXCzero (wc 2) (wc 5) hm2X hm5C)
  have hp_2_6 : A.mul (toV A (wc 2)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hXCzero (wc 2) (wc 6) hm2X hm6C)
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
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he hm4C hm2X)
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
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he hm5C hm2X)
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
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he hm6C hm2X)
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
        ∑ l : Fin 7, ((R3c (K := K)).n i j l : K) • w l := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [R3c, Alg7Gen.ofAlg7, Zpd.Dim7.R3c, Alg7.ofTable, nR3c, w, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, smul_zero, add_zero, zero_add,
        Fin.zero_eta, Fin.mk_one, Fin.succ_zero_eq_one, Fin.reduceSucc, Fin.reduceFinMk,
        h00, h01, h02, hp_0_3, hp_0_4, hp_0_5, hp_0_6, hp_1_0,
        hp_1_1, hp_1_2, hp_1_3, hp_1_4, hp_1_5, hp_1_6, hp_2_0, hp_2_1,
        hp_2_2, hp_2_3, hp_2_4, hp_2_5, hp_2_6, h30, h31, h32,
        hp_3_3, hp_3_4, hp_3_5, hp_3_6, hp_4_0, hp_4_1, hp_4_2, hp_4_3,
        hp_4_4, hp_4_5, hp_4_6, hp_5_0, hp_5_1, hp_5_2, hp_5_3, hp_5_4,
        hp_5_5, hp_5_6, hp_6_0, hp_6_1, hp_6_2, hp_6_3, hp_6_4, hp_6_5,
        hp_6_6]
  exact isIso_of_basis_table A (R3c (K := K)) w hw_li hAeq

end ZpdGenNonnil
