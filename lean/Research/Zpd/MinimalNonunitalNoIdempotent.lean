import Research.Zpd.MinimalNonunitalGeneralBoundsAssembly
import Research.Zpd.MinimalNonunitalCornerBridge
import Research.Zpd.MinimalNonunitalCornersR4
import Research.Zpd.MinimalNonunitalRubeiTensor

open scoped TensorProduct
open LinearMap BigOperators
open Research.Zpd ZpdPapers
open Zpd.PaperMinimalNonunital.Peirce
open Zpd.PaperMinimalNonunital.R2Form
open Zpd.PaperMinimalNonunital.Item10

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

namespace Zpd.PaperMinimalNonunital.NoIdempotent

universe u

variable {K : Type u} [Field K] {A : Type u} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

variable [FiniteDimensional K A]

instance cornerSubalgebraFiniteDimensional (e : A) :
    FiniteDimensional K (cornerSubalgebra (K := K) e) :=
  inferInstanceAs (FiniteDimensional K (cornerSubalgebra (K := K) e).toSubmodule)



/-- Peirce decomposition equivalence. -/
noncomputable def peirceEquiv (e : A) (he : IsIdem e) :
    A ≃ₗ[K] (A11 (K := K) e) × (A12 (K := K) e) ×
      (A21 (K := K) e) × (A22 (K := K) e) where
  toFun x := (⟨P11 (K := K) e x, P11_mem_A11 (K := K) he⟩,
    ⟨P12 (K := K) e x, P12_mem_A12 (K := K) he⟩,
    ⟨P21 (K := K) e x, P21_mem_A21 (K := K) he⟩,
    ⟨P22 (K := K) e x, P22_mem_A22 (K := K) he⟩)
  invFun y := (y.1 : A) + (y.2.1 : A) + (y.2.2.1 : A) + (y.2.2.2 : A)
  left_inv x := by
    simp only [LinearMap.map_add, LinearMap.id_apply]
    exact (P11_add_P12_add_P21_add_P22 (K := K) e x)
  right_inv y := by
    ext <;> simp only [LinearMap.map_add, LinearMap.id_apply]
    · -- P11 of sum = y.1
      have h1 : P11 (K := K) e (y.1 : A) = (y.1 : A) :=
        P11_eq_of_mem_A11 (K := K) y.1.2
      have h2 : P11 (K := K) e (y.2.1 : A) = 0 :=
        P11_eq_zero_of_mem_A12 (K := K) y.2.1.2
      have h3 : P11 (K := K) e (y.2.2.1 : A) = 0 :=
        P11_eq_zero_of_mem_A21 (K := K) y.2.2.1.2
      have h4 : P11 (K := K) e (y.2.2.2 : A) = 0 :=
        P11_eq_zero_of_mem_A22 (K := K) y.2.2.2.2
      rw [h1, h2, h3, h4, add_zero, add_zero, add_zero]
    · have h1 : P12 (K := K) e (y.1 : A) = 0 :=
        P12_eq_zero_of_mem_A11 (K := K) y.1.2
      have h2 : P12 (K := K) e (y.2.1 : A) = (y.2.1 : A) :=
        P12_eq_of_mem_A12 (K := K) y.2.1.2
      have h3 : P12 (K := K) e (y.2.2.1 : A) = 0 :=
        P12_eq_zero_of_mem_A21 (K := K) y.2.2.1.2
      have h4 : P12 (K := K) e (y.2.2.2 : A) = 0 :=
        P12_eq_zero_of_mem_A22 (K := K) y.2.2.2.2
      rw [h1, h2, h3, h4, zero_add, add_zero, add_zero]
    · have h1 : P21 (K := K) e (y.1 : A) = 0 :=
        P21_eq_zero_of_mem_A11 (K := K) y.1.2
      have h2 : P21 (K := K) e (y.2.1 : A) = 0 :=
        P21_eq_zero_of_mem_A12 (K := K) y.2.1.2
      have h3 : P21 (K := K) e (y.2.2.1 : A) = (y.2.2.1 : A) :=
        P21_eq_of_mem_A21 (K := K) y.2.2.1.2
      have h4 : P21 (K := K) e (y.2.2.2 : A) = 0 :=
        P21_eq_zero_of_mem_A22 (K := K) y.2.2.2.2
      rw [h1, h2, h3, h4, zero_add, zero_add, add_zero]
    · have h1 : P22 (K := K) e (y.1 : A) = 0 :=
        P22_eq_zero_of_mem_A11 (K := K) y.1.2
      have h2 : P22 (K := K) e (y.2.1 : A) = 0 :=
        P22_eq_zero_of_mem_A12 (K := K) y.2.1.2
      have h3 : P22 (K := K) e (y.2.2.1 : A) = 0 :=
        P22_eq_zero_of_mem_A21 (K := K) y.2.2.1.2
      have h4 : P22 (K := K) e (y.2.2.2 : A) = (y.2.2.2 : A) :=
        P22_eq_of_mem_A22 (K := K) y.2.2.2.2
      rw [h1, h2, h3, h4, zero_add, zero_add, zero_add]
  map_add' x y := by
    ext <;> simp only [LinearMap.map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      Subtype.coe_mk, Submodule.coe_add]
  map_smul' c x := by
    ext <;> simp only [LinearMap.map_smul, LinearMap.smul_apply, RingHom.id_apply, Prod.smul_fst,
      Prod.smul_snd, Subtype.coe_mk, Submodule.coe_smul]

lemma finrank_peirce_decomp (e : A) (he : IsIdem e) :
    Module.finrank K A = Module.finrank K (A11 (K := K) e) +
      Module.finrank K (A12 (K := K) e) + Module.finrank K (A21 (K := K) e) +
      Module.finrank K (A22 (K := K) e) := by
  rw [(peirceEquiv e he).finrank_eq]
  simp only [Module.finrank_prod]
  ac_rfl


/-! ## Peirce-supported forms -/

lemma cornerSquare_le_A22 (e : A) :
    cornerSquare (K := K) e ≤ A22 (K := K) e := by
  apply Submodule.span_le.mpr
  rintro t ⟨c, d, hc, hd, rfl⟩
  exact A22_mul_A22 (K := K) hc hd

def PeirceSupported (e : A) (B : A →ₗ[K] A →ₗ[K] K) : Prop :=
  ∀ u v : A, B u v = B (P21 (K := K) e u) (P12 (K := K) e v)

lemma peirceSupported_sub_factorized {e : A} (he : IsIdem e)
    {B : A →ₗ[K] A →ₗ[K] K} {η : A →ₗ[K] K}
    (h : PeirceFormAgreesExceptYX (K := K) e B η) :
    PeirceSupported (K := K) e (B - factorizedForm (K := K) η) := by
  set B' : A →ₗ[K] A →ₗ[K] K := B - factorizedForm (K := K) η
  have hB' : ∀ x y : A, B' x y = B x y - η (x * y) := by
    intro x y
    simp only [B', LinearMap.sub_apply, factorizedForm_apply]
  obtain ⟨h11_11, h11_12, h11_21, h11_22, h12_11, h12_12, h12_21, h12_22,
    h21_11, h21_21, h21_22, h22_11, h22_12, h22_21, h22_22⟩ := h
  intro u v
  have hu11 : P11 (K := K) e u ∈ A11 (K := K) e := P11_mem_A11 (K := K) he
  have hu12 : P12 (K := K) e u ∈ A12 (K := K) e := P12_mem_A12 (K := K) he
  have hu21 : P21 (K := K) e u ∈ A21 (K := K) e := P21_mem_A21 (K := K) he
  have hu22 : P22 (K := K) e u ∈ A22 (K := K) e := P22_mem_A22 (K := K) he
  have hv11 : P11 (K := K) e v ∈ A11 (K := K) e := P11_mem_A11 (K := K) he
  have hv12 : P12 (K := K) e v ∈ A12 (K := K) e := P12_mem_A12 (K := K) he
  have hv21 : P21 (K := K) e v ∈ A21 (K := K) e := P21_mem_A21 (K := K) he
  have hv22 : P22 (K := K) e v ∈ A22 (K := K) e := P22_mem_A22 (K := K) he
  have hz1111 : B' (P11 (K := K) e u) (P11 (K := K) e v) = 0 := by
    rw [hB', h11_11 _ _ hu11 hv11, sub_self]
  have hz1112 : B' (P11 (K := K) e u) (P12 (K := K) e v) = 0 := by
    rw [hB', h11_12 _ _ hu11 hv12, sub_self]
  have hz1121 : B' (P11 (K := K) e u) (P21 (K := K) e v) = 0 := by
    rw [hB', h11_21 _ _ hu11 hv21, sub_self]
  have hz1122 : B' (P11 (K := K) e u) (P22 (K := K) e v) = 0 := by
    rw [hB', h11_22 _ _ hu11 hv22, sub_self]
  have hz1211 : B' (P12 (K := K) e u) (P11 (K := K) e v) = 0 := by
    rw [hB', h12_11 _ _ hu12 hv11, sub_self]
  have hz1212 : B' (P12 (K := K) e u) (P12 (K := K) e v) = 0 := by
    rw [hB', h12_12 _ _ hu12 hv12, sub_self]
  have hz1221 : B' (P12 (K := K) e u) (P21 (K := K) e v) = 0 := by
    rw [hB', h12_21 _ _ hu12 hv21, sub_self]
  have hz1222 : B' (P12 (K := K) e u) (P22 (K := K) e v) = 0 := by
    rw [hB', h12_22 _ _ hu12 hv22, sub_self]
  have hz2111 : B' (P21 (K := K) e u) (P11 (K := K) e v) = 0 := by
    rw [hB', h21_11 _ _ hu21 hv11, sub_self]
  have hz2121 : B' (P21 (K := K) e u) (P21 (K := K) e v) = 0 := by
    rw [hB', h21_21 _ _ hu21 hv21, sub_self]
  have hz2122 : B' (P21 (K := K) e u) (P22 (K := K) e v) = 0 := by
    rw [hB', h21_22 _ _ hu21 hv22, sub_self]
  have hz2211 : B' (P22 (K := K) e u) (P11 (K := K) e v) = 0 := by
    rw [hB', h22_11 _ _ hu22 hv11, sub_self]
  have hz2212 : B' (P22 (K := K) e u) (P12 (K := K) e v) = 0 := by
    rw [hB', h22_12 _ _ hu22 hv12, sub_self]
  have hz2221 : B' (P22 (K := K) e u) (P21 (K := K) e v) = 0 := by
    rw [hB', h22_21 _ _ hu22 hv21, sub_self]
  have hz2222 : B' (P22 (K := K) e u) (P22 (K := K) e v) = 0 := by
    rw [hB', h22_22 _ _ hu22 hv22, sub_self]
  have hu : u = P11 (K := K) e u + P12 (K := K) e u +
      P21 (K := K) e u + P22 (K := K) e u :=
    (P11_add_P12_add_P21_add_P22 (K := K) e u).symm
  have hv : v = P11 (K := K) e v + P12 (K := K) e v +
      P21 (K := K) e v + P22 (K := K) e v :=
    (P11_add_P12_add_P21_add_P22 (K := K) e v).symm
  conv_lhs => rw [hu, hv]
  simp only [map_add, LinearMap.add_apply]
  rw [hz1111, hz1112, hz1121, hz1122,
    hz1211, hz1212, hz1221, hz1222, hz2111, hz2121, hz2122,
    hz2211, hz2212, hz2221, hz2222]
  abel


/-! ## The corner algebra and restricted forms -/

lemma finrank_cornerSubalgebra_eq (e : A) :
    Module.finrank K (cornerSubalgebra (K := K) e) =
      Module.finrank K (A22 (K := K) e) := rfl

example (e : A) (he : IsIdem e) (z : A) :
    (⟨P22 (K := K) e z, P22_mem_A22 (K := K) (e := e) (x := z) he⟩ : cornerSubalgebra (K := K) e) =
      ⟨P22 (K := K) e z, P22_mem_A22 (K := K) (e := e) (x := z) he⟩ := rfl

-- restriction of B to C
noncomputable def restrictForm (e : A) (B : A →ₗ[K] A →ₗ[K] K) :
    (cornerSubalgebra (K := K) e) →ₗ[K] (cornerSubalgebra (K := K) e) →ₗ[K] K :=
  { toFun := fun c => (B (c : A)).comp (cornerSubalgebra (K := K) e).toSubmodule.subtype
    map_add' := by
      intro c1 c2
      ext d
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        NonUnitalSubalgebra.coe_add, map_add]
    map_smul' := by
      intro r c
      ext d
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        NonUnitalSubalgebra.coe_smul, map_smul, RingHom.id_apply, smul_eq_mul] }

lemma restrictForm_apply (e : A) (B : A →ₗ[K] A →ₗ[K] K)
    (c d : cornerSubalgebra (K := K) e) :
    restrictForm (K := K) e B c d = B (c : A) (d : A) := rfl

lemma cornerSubalgebra_mul_coe (e : A) (c d : cornerSubalgebra (K := K) e) :
    ((c * d : cornerSubalgebra (K := K) e) : A) = (c : A) * (d : A) := rfl

-- IsR2Form restriction
lemma isR2Form_restrictForm (e : A) {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B) :
    IsR2Form (restrictForm (K := K) e B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c d hcd
    rw [restrictForm_apply]
    apply hB.1
    have hcd' : (c : A) * (d : A) = 0 := by
      rw [← cornerSubalgebra_mul_coe (K := K) e c d]
      exact congrArg (fun z : cornerSubalgebra (K := K) e => (z : A)) hcd
    exact hcd'
  · intro c1 d1 c2 d2 hsum
    rw [restrictForm_apply, restrictForm_apply]
    apply hB.2.1
    have hsum' : (c1 : A) * (d1 : A) + (c2 : A) * (d2 : A) = 0 := by
      rw [← cornerSubalgebra_mul_coe (K := K) e c1 d1, ← cornerSubalgebra_mul_coe (K := K) e c2 d2]
      exact congrArg (fun z : cornerSubalgebra (K := K) e => (z : A)) hsum
    exact hsum'
  · intro c d z
    rw [restrictForm_apply, restrictForm_apply]
    have hmul : ((c * d : cornerSubalgebra (K := K) e) : A) = (c : A) * (d : A) := rfl
    have hmul2 : ((d * z : cornerSubalgebra (K := K) e) : A) = (d : A) * (z : A) := rfl
    rw [hmul, hmul2]
    exact hB.2.2 (c : A) (d : A) (z : A)

-- convert MinimalF.IsFactorized to R2Form.IsFactorized
lemma isFactorized_of_mf {V : Type*} [NonUnitalRing V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} (h : Zpd.MinimalF.IsFactorized B) : IsFactorized B := h

lemma mf_isFactorized_of {V : Type*} [NonUnitalRing V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} (h : IsFactorized B) : Zpd.MinimalF.IsFactorized B := h

-- check factorization extraction
example (e : A) (he : IsIdem e) (B : A →ₗ[K] A →ₗ[K] K) (hB : IsR2Form B)
    (hzpd : IsZPDAlgebra (K := K)
      (A := Matrix (Fin 2) (Fin 2) (cornerSubalgebra (K := K) e))) :
    ∃ η22 : A →ₗ[K] K, ∀ c d : A, c ∈ A22 (K := K) e → d ∈ A22 (K := K) e →
      B c d = η22 (c * d) := by
  let C := cornerSubalgebra (K := K) e
  have hR : ZpdPapers.Rn (K := K) (A := C) 2 =
      LinearMap.ker (mulMap (K := K) (A := C)) :=
    (ZpdPapers.matrix_isZPD_iff (K := K) (A := C) 2 (by norm_num)).mp hzpd
  have hfac := (Zpd.MinimalF.Rn_two_eq_ker_iff_forall_isFactorized (K := K) (A := C)).mp hR
  have hBc : Zpd.MinimalF.IsR2Form (restrictForm (K := K) e B) :=
    ⟨(isR2Form_restrictForm (K := K) e hB).1,
     (isR2Form_restrictForm (K := K) e hB).2.1,
     (isR2Form_restrictForm (K := K) e hB).2.2⟩
  obtain ⟨ηC, hηC⟩ := isFactorized_of_mf (K := K) (hfac (restrictForm (K := K) e B) hBc)
  -- define P22C : A →ₗ[K] C
  let P22C : A →ₗ[K] C :=
    { toFun := fun z => ⟨P22 (K := K) e z, P22_mem_A22 (K := K) (e := e) (x := z) he⟩
      map_add' := by
        intro z1 z2
        apply Subtype.ext
        simp only [NonUnitalSubalgebra.coe_add, map_add]
      map_smul' := by
        intro r z
        apply Subtype.ext
        simp only [NonUnitalSubalgebra.coe_smul, map_smul, RingHom.id_apply] }
  refine ⟨ηC.comp P22C, ?_⟩
  intro c d hc hd
  have hcdmem : c * d ∈ A22 (K := K) e := A22_mul_A22 (K := K) hc hd
  have hPa : P22 (K := K) e (c * d) = c * d := P22_eq_of_mem_A22 (K := K) hcdmem
  have h1 : (ηC.comp P22C) (c * d) = ηC ⟨c * d, hcdmem⟩ := by
    simp only [LinearMap.comp_apply, P22C]
    congr 1
    apply Subtype.ext
    exact hPa
  rw [h1]
  -- ηC ⟨c*d,_⟩ = B c d
  have hcC : (⟨c, hc⟩ : C) = ⟨c, hc⟩ := rfl
  have hdC : (⟨d, hd⟩ : C) = ⟨d, hd⟩ := rfl
  have hη := hηC (⟨c, hc⟩ : C) (⟨d, hd⟩ : C)
  have hmulC : ((⟨c, hc⟩ : C) * ⟨d, hd⟩ : C) = ⟨c * d, hcdmem⟩ := by
    apply Subtype.ext
    rfl
  rw [← hmulC]
  rw [← restrictForm_apply (K := K) e B ⟨c, hc⟩ ⟨d, hd⟩]
  exact hη


/-! ## Elementary dimension bounds for the Peirce spaces -/

lemma finrank_A11_pos {e : A} (he : IsIdem e) (hne : e ≠ 0) :
    0 < Module.finrank K (A11 (K := K) e) := by
  have heA11 : e ∈ A11 (K := K) e := by
    rw [mem_A11]
    exact ⟨he, he⟩
  have hnebot : A11 (K := K) e ≠ ⊥ := by
    intro hbot
    have hmem : e ∈ (⊥ : Submodule K A) := by rwa [← hbot]
    exact hne ((Submodule.mem_bot K).mp hmem)
  by_contra h
  have hzero : Module.finrank K (A11 (K := K) e) = 0 := Nat.eq_zero_of_not_pos h
  exact hnebot ((Submodule.finrank_eq_zero).mp hzero)

lemma finrank_A22_lt_of_idem {e : A} (he : IsIdem e) (hne : e ≠ 0) :
    Module.finrank K (A22 (K := K) e) < Module.finrank K A := by
  have hpos : 0 < Module.finrank K (A11 (K := K) e) := finrank_A11_pos (K := K) he hne
  have hdec := finrank_peirce_decomp (K := K) e he
  have h12 := Nat.zero_le (Module.finrank K (A12 (K := K) e))
  have h21 := Nat.zero_le (Module.finrank K (A21 (K := K) e))
  have hlt : Module.finrank K (A22 (K := K) e) < Module.finrank K A := by
    rw [hdec]
    exact Nat.lt_add_of_pos_left (Nat.add_pos_left (Nat.add_pos_left hpos (Module.finrank K (A12 (K := K) e))) (Module.finrank K (A21 (K := K) e)))
  exact hlt

lemma finrank_cornerSubalgebra_lt_of_idem {e : A} (he : IsIdem e) (hne : e ≠ 0) :
    Module.finrank K (cornerSubalgebra (K := K) e) < Module.finrank K A := by
  rw [finrank_cornerSubalgebra_eq]
  exact finrank_A22_lt_of_idem (K := K) he hne

/-- A nilpotent one-dimensional algebra squares to zero: if every element of
`A22 e` is nilpotent and `cornerSquare e ≠ ⊥`, then `dim A22 e ≥ 2`. -/
lemma two_le_finrank_A22_of_cornerSquare_ne_bot {e : A}
    (hCnil : ∀ c : A, c ∈ A22 (K := K) e →
      ∃ m : ℕ, 1 ≤ m ∧ Zpd.MinimalF.aPow c m = 0)
    (hC2ne : cornerSquare (K := K) e ≠ ⊥) :
    2 ≤ Module.finrank K (A22 (K := K) e) := by
  by_contra hnot2
  have hle1 : Module.finrank K (A22 (K := K) e) ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hnot2)
  have hne0 : Module.finrank K (A22 (K := K) e) ≠ 0 := by
    intro h0
    apply hC2ne
    have hbot : A22 (K := K) e = ⊥ := (Submodule.finrank_eq_zero).mp h0
    have hle := cornerSquare_le_A22 (K := K) e
    rw [hbot] at hle
    exact le_antisymm hle bot_le
  have hfin1 : Module.finrank K (A22 (K := K) e) = 1 :=
    le_antisymm hle1 (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne0))
  have hCne : A22 (K := K) e ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank K (A22 (K := K) e) = 0 := by
      rw [hbot]
      exact finrank_bot K A
    rw [hfin1] at h0
    exact Nat.one_ne_zero h0
  obtain ⟨c0, hc0, hc0ne⟩ : ∃ c0 : A, c0 ∈ A22 (K := K) e ∧ c0 ≠ 0 := by
    by_contra hno
    apply hCne
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    by_contra hxne
    exact hno ⟨x, hx, hxne⟩
  have hspan : ∀ w : A, w ∈ A22 (K := K) e → ∃ α : K, w = α • c0 := by
    intro w hw
    have hc0' : (⟨c0, hc0⟩ : A22 (K := K) e) ≠ 0 := by
      intro h
      exact hc0ne (congrArg Subtype.val h)
    have htop : K ∙ (⟨c0, hc0⟩ : A22 (K := K) e) = ⊤ :=
      (finrank_eq_one_iff_of_ne_zero (K := K) (⟨c0, hc0⟩ : A22 (K := K) e) hc0').mp hfin1
    have hmem : (⟨w, hw⟩ : A22 (K := K) e) ∈ K ∙ (⟨c0, hc0⟩ : A22 (K := K) e) := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem
    refine ⟨α, ?_⟩
    have := congrArg Subtype.val hα
    simpa only [Submodule.coe_smul, Submodule.coe_subtype] using this.symm
  -- `c0 * c0` is a multiple of `c0`; nilpotence forces the scalar to vanish
  have hc0sq_mem : c0 * c0 ∈ A22 (K := K) e := A22_mul_A22 (K := K) hc0 hc0
  obtain ⟨lam, hlam⟩ := hspan (c0 * c0) hc0sq_mem
  have hpow : ∀ k : ℕ, 1 ≤ k →
      Zpd.MinimalF.aPow c0 k = (lam ^ (k - 1)) • c0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        simp only [Nat.sub_self, pow_zero, one_smul]
        exact Zpd.MinimalF.aPow_one c0
    | succ k hk ih =>
        rw [Zpd.MinimalF.aPow_succ_eq_mul_left c0 hk, ih]
        calc c0 * ((lam ^ (k - 1)) • c0)
            = (lam ^ (k - 1)) • (c0 * c0) := by
                rw [mul_smul_comm]
          _ = (lam ^ (k - 1)) • (lam • c0) := by rw [hlam]
          _ = ((lam ^ (k - 1)) * lam) • c0 := by rw [smul_smul]
          _ = (lam ^ (k + 1 - 1)) • c0 := by
                congr 1
                rw [Nat.add_sub_cancel, ← Nat.sub_add_cancel hk]
                exact (pow_succ lam (k - 1)).symm
  obtain ⟨m, hm1, hm0⟩ := hCnil c0 hc0
  have hpowm := hpow m hm1
  rw [hm0] at hpowm
  have hlamzero : lam = 0 := by
    by_contra hlamne
    have hpowne : lam ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hlamne
    have : (lam ^ (m - 1)) • c0 ≠ 0 := smul_ne_zero hpowne hc0ne
    exact this hpowm.symm
  have hc0sq : c0 * c0 = 0 := by
    rw [hlam, hlamzero]
    simp only [zero_smul]
  have hprod_zero : ∀ u v : A, u ∈ A22 (K := K) e → v ∈ A22 (K := K) e → u * v = 0 := by
    intro u v hu hv
    obtain ⟨α, rfl⟩ := hspan u hu
    obtain ⟨β, rfl⟩ := hspan v hv
    rw [Zpd.MinimalF.smul_mul_smul_eq, hc0sq, smul_zero]
  apply hC2ne
  apply le_antisymm ?_ bot_le
  apply Submodule.span_le.mpr
  rintro t ⟨c, d, hc, hd, rfl⟩
  exact hprod_zero c d hc hd

/-! ## The range of the Peirce multiplication map -/

lemma range_peirceTau_le_A22 (e : A) :
    LinearMap.range (peirceTau (K := K) e) ≤ A22 (K := K) e := by
  intro t ht
  rw [LinearMap.mem_range] at ht
  obtain ⟨z, rfl⟩ := ht
  induction z using TensorProduct.induction_on with
  | tmul y x =>
      have h := A21_mul_A12 (K := K) y.2 x.2
      simpa only [peirceTau, LinearMap.comp_apply, peirceIncl, TensorProduct.map_tmul,
        Submodule.coe_subtype, mulMap_tmul] using h
  | zero =>
      simp only [map_zero, Submodule.zero_mem]
  | add y x ihy ihx =>
      rw [map_add]
      exact Submodule.add_mem _ ihy ihx

lemma one_le_finrank_A21_A12_of_range_ne_bot {e : A}
    (hne : LinearMap.range (peirceTau (K := K) e) ≠ ⊥) :
    1 ≤ Module.finrank K (A21 (K := K) e) ∧
      1 ≤ Module.finrank K (A12 (K := K) e) := by
  haveI hYfin : FiniteDimensional K (A21 (K := K) e) := inferInstance
  haveI hXfin : FiniteDimensional K (A12 (K := K) e) := inferInstance
  have hle : Module.finrank K (LinearMap.range (peirceTau (K := K) e)) ≤
      Module.finrank K (A21 (K := K) e) * Module.finrank K (A12 (K := K) e) := by
    calc Module.finrank K (LinearMap.range (peirceTau (K := K) e))
        ≤ Module.finrank K ((A21 (K := K) e) ⊗[K] (A12 (K := K) e)) :=
          LinearMap.finrank_range_le (peirceTau (K := K) e)
      _ = Module.finrank K (A21 (K := K) e) * Module.finrank K (A12 (K := K) e) :=
          Module.finrank_tensorProduct
  have hpos : 0 < Module.finrank K (LinearMap.range (peirceTau (K := K) e)) := by
    have hne0 : Module.finrank K (LinearMap.range (peirceTau (K := K) e)) ≠ 0 := by
      intro h0
      exact hne ((Submodule.finrank_eq_zero (S := LinearMap.range (peirceTau (K := K) e))).mp h0)
    exact Nat.pos_of_ne_zero hne0
  have hprodpos : 0 < Module.finrank K (A21 (K := K) e) *
      Module.finrank K (A12 (K := K) e) := lt_of_lt_of_le hpos hle
  constructor
  · by_contra h
    have hY0 : Module.finrank K (A21 (K := K) e) = 0 :=
      Nat.lt_one_iff.mp (Nat.lt_of_not_ge h)
    rw [hY0, zero_mul] at hprodpos
    exact lt_irrefl 0 hprodpos
  · by_contra h
    have hX0 : Module.finrank K (A12 (K := K) e) = 0 :=
      Nat.lt_one_iff.mp (Nat.lt_of_not_ge h)
    rw [hX0, mul_zero] at hprodpos
    exact lt_irrefl 0 hprodpos

/-! ## A Peirce-supported nonfactorized form from minimality -/

lemma isZPD_corner_of_minimal
    (hmin : ∀ (D : Zpd.MinimalF.CounterAlg K), D.IsCounterexample →
      Module.finrank K A ≤ Module.finrank K D.carrier)
    {e : A} (he : IsIdem e) (hne : e ≠ 0) :
    IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) (cornerSubalgebra (K := K) e)) := by
  by_contra hnot
  let D : Zpd.MinimalF.CounterAlg K :=
    { carrier := cornerSubalgebra (K := K) e
      ring := inferInstance
      module := inferInstance
      tower := inferInstance
      comm := inferInstance
      finite := inferInstance }
  have hD : D.IsCounterexample := hnot
  have hle : Module.finrank K A ≤ Module.finrank K D.carrier := hmin D hD
  have hlt : Module.finrank K D.carrier < Module.finrank K A :=
    finrank_cornerSubalgebra_lt_of_idem (K := K) he hne
  exact (Nat.not_le_of_gt hlt) hle

lemma exists_supported_form_of_minimal
    (hnot : ¬ IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) A))
    (hmin : ∀ (D : Zpd.MinimalF.CounterAlg K), D.IsCounterexample →
      Module.finrank K A ≤ Module.finrank K D.carrier)
    {e : A} (he : IsIdem e) (hne : e ≠ 0) :
    ∃ B' : A →ₗ[K] A →ₗ[K] K,
      IsR2Form B' ∧ ¬ IsFactorized B' ∧
      PeirceSupported (K := K) e B' ∧
      (∀ c d : A, c ∈ A22 (K := K) e → d ∈ A22 (K := K) e → B' c d = 0) := by
  classical
  have hRne : ZpdPapers.Rn (K := K) (A := A) 2 ≠
      LinearMap.ker (mulMap (K := K) (A := A)) := by
    intro hR
    exact hnot ((ZpdPapers.matrix_isZPD_iff (K := K) (A := A) 2 (by norm_num)).mpr hR)
  have hRlt : ZpdPapers.Rn (K := K) (A := A) 2 <
      LinearMap.ker (mulMap (K := K) (A := A)) :=
    lt_of_le_of_ne (ZpdPapers.Rn_le_ker (K := K) (A := A) 2) hRne
  obtain ⟨B, hBmf, hBnotmf⟩ :=
    Zpd.MinimalF.exists_isR2Form_not_factorized_of_Rn_lt (K := K) (A := A) hRlt
  have hB : IsR2Form B := ⟨hBmf.zero_prod, hBmf.two_prod, hBmf.assoc⟩
  have hBnot : ¬ IsFactorized B := hBnotmf
  -- extract factorization of `B` on the corner `C = A22 e`
  have hzpdC := isZPD_corner_of_minimal (K := K) hmin he hne
  let C := cornerSubalgebra (K := K) e
  have hR_C : ZpdPapers.Rn (K := K) (A := C) 2 =
      LinearMap.ker (mulMap (K := K) (A := C)) :=
    (ZpdPapers.matrix_isZPD_iff (K := K) (A := C) 2 (by norm_num)).mp hzpdC
  have hfacC :=
    (Zpd.MinimalF.Rn_two_eq_ker_iff_forall_isFactorized (K := K) (A := C)).mp hR_C
  have hBc : Zpd.MinimalF.IsR2Form (restrictForm (K := K) e B) :=
    let h := isR2Form_restrictForm (K := K) e hB
    ⟨h.1, h.2.1, h.2.2⟩
  obtain ⟨ηC, hηC⟩ :=
    isFactorized_of_mf (K := K) (hfacC (restrictForm (K := K) e B) hBc)
  let P22C : A →ₗ[K] C :=
    { toFun := fun z => ⟨P22 (K := K) e z, P22_mem_A22 (K := K) (e := e) (x := z) he⟩
      map_add' := by
        intro z1 z2
        apply Subtype.ext
        simp only [NonUnitalSubalgebra.coe_add, map_add]
      map_smul' := by
        intro r z
        apply Subtype.ext
        simp only [NonUnitalSubalgebra.coe_smul, map_smul, RingHom.id_apply] }
  have hCfac : ∃ η22 : A →ₗ[K] K, ∀ c d : A,
      c ∈ A22 (K := K) e → d ∈ A22 (K := K) e → B c d = η22 (c * d) := by
    refine ⟨ηC.comp P22C, ?_⟩
    intro c d hc hd
    have hcdmem : c * d ∈ A22 (K := K) e := A22_mul_A22 (K := K) hc hd
    have hPa : P22 (K := K) e (c * d) = c * d := P22_eq_of_mem_A22 (K := K) hcdmem
    have h1 : (ηC.comp P22C) (c * d) = ηC ⟨c * d, hcdmem⟩ := by
      simp only [LinearMap.comp_apply, P22C]
      congr 1
      apply Subtype.ext
      exact hPa
    rw [h1]
    have hcC : c ∈ C := by
      change c ∈ A22 (K := K) e
      exact hc
    have hdC : d ∈ C := by
      change d ∈ A22 (K := K) e
      exact hd
    have hcdC : c * d ∈ C := by
      change c * d ∈ A22 (K := K) e
      exact hcdmem
    have hmulC : ((⟨c, hcC⟩ : C) * ⟨d, hdC⟩ : C) = ⟨c * d, hcdC⟩ := by
      apply Subtype.ext
      rfl
    rw [← hmulC]
    exact hηC (⟨c, hcC⟩ : C) (⟨d, hdC⟩ : C)
  obtain ⟨η, hη⟩ := lem_peirce_b (K := K) he hB hCfac
  let B' : A →ₗ[K] A →ₗ[K] K := B - factorizedForm (K := K) η
  have hF : IsFactorized (factorizedForm (K := K) η) :=
    ⟨η, fun x y => factorizedForm_apply (K := K) η x y⟩
  have hB' : IsR2Form B' := hB.sub (isR2Form_factorized (K := K) hF)
  have hB'not : ¬ IsFactorized B' := by
    intro hfac
    apply hBnot
    rcases hfac with ⟨η', hη'⟩
    refine ⟨η' + η, ?_⟩
    intro x y
    have h1 : B' x y = B x y - η (x * y) := by
      simp only [B', LinearMap.sub_apply, factorizedForm_apply]
    rw [hη' x y] at h1
    rw [LinearMap.add_apply, h1]
    exact (sub_add_cancel (B x y) (η (x * y))).symm
  have hsupp : PeirceSupported (K := K) e B' :=
    peirceSupported_sub_factorized (K := K) he hη
  refine ⟨B', hB', hB'not, hsupp, ?_⟩
  intro c d hc hd
  rw [hsupp c d, P21_eq_zero_of_mem_A22 (K := K) hc, P12_eq_zero_of_mem_A22 (K := K) hd]
  simp only [map_zero]

/-- The `(2,2)`-component of a product depends only on the `(2,1)`- and
`(1,2)`-components and on the `(2,2)`-components of the factors. -/
lemma P22_mul_eq {e : A} (he : IsIdem e) (x y : A) :
    P22 (K := K) e (x * y) =
      P21 (K := K) e x * P12 (K := K) e y +
        P22 (K := K) e x * P22 (K := K) e y := by
  simp only [P12_apply, P21_apply, P22_apply]
  simp only [mul_assoc]
  noncomm_ring
  simp only [idem_mul_mul he, mul_mul_idem he]
  abel

lemma peirceTau_tmul (e : A) (y : A21 (K := K) e) (x : A12 (K := K) e) :
    peirceTau (K := K) e (y ⊗ₜ[K] x) = (y : A) * (x : A) := by
  simp only [peirceTau, LinearMap.comp_apply, peirceIncl, TensorProduct.map_tmul,
    mulMap_tmul, Submodule.coe_subtype]

lemma peirceBeta_tmul (B : A →ₗ[K] A →ₗ[K] K) (e : A)
    (y : A21 (K := K) e) (x : A12 (K := K) e) :
    peirceBeta (K := K) B e (y ⊗ₜ[K] x) = B (y : A) (x : A) := by
  simp only [peirceBeta, Blin, LinearMap.comp_apply, peirceIncl,
    TensorProduct.map_tmul, Submodule.coe_subtype, TensorProduct.lift.tmul]

/-- Left multiplication by an element of `C = A22 e` as an endomorphism of
`Y = A21 e`. -/
noncomputable def cornerMulLeftY (e c : A) (hc : c ∈ A22 (K := K) e) :
    A21 (K := K) e →ₗ[K] A21 (K := K) e :=
  ((LinearMap.mulLeft K c).comp (A21 (K := K) e).subtype).codRestrict
    (A21 (K := K) e) (fun y => A22_mul_A21 (K := K) hc y.2)

@[simp] lemma cornerMulLeftY_apply (e c : A) (hc : c ∈ A22 (K := K) e)
    (y : A21 (K := K) e) :
    (cornerMulLeftY (K := K) e c hc y : A) = c * (y : A) := rfl

/-- Right multiplication by an element of `C = A22 e` as an endomorphism of
`X = A12 e`. -/
noncomputable def cornerMulRightX (e c : A) (hc : c ∈ A22 (K := K) e) :
    A12 (K := K) e →ₗ[K] A12 (K := K) e :=
  ((LinearMap.mulRight K c).comp (A12 (K := K) e).subtype).codRestrict
    (A12 (K := K) e) (fun x => A12_mul_A22 (K := K) x.2 hc)

@[simp] lemma cornerMulRightX_apply (e c : A) (hc : c ∈ A22 (K := K) e)
    (x : A12 (K := K) e) :
    (cornerMulRightX (K := K) e c hc x : A) = (x : A) * c := rfl

/-- Second half of `lem:peirce-defect`.  If `B` is an `R_2`-form supported on
`Y × X = A21 × A12` and its restriction to `Y × X` factors through
`τ : Y ⊗ X → A`, then the induced functional `ψ` on `I = range τ` satisfies
`ψ(y x) = B y x`, `ψ(CI) = ψ(IC) = 0`, and non-factorization of `B` yields
`t ∈ I ∩ C²` with `ψ(t) ≠ 0`. -/
theorem exists_defect_part2_supported {e : A} (he : IsIdem e)
    {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B)
    (hsupp : PeirceSupported (K := K) e B)
    (hfac : LinearMap.ker (peirceTau (K := K) e) ≤
      LinearMap.ker (peirceBeta (K := K) B e))
    (hnonfac : ¬ IsFactorized B) :
    ∃ ψ : (LinearMap.range (peirceTau (K := K) e)) →ₗ[K] K,
      (∀ (y : A21 (K := K) e) (x : A12 (K := K) e)
          (h : (y : A) * (x : A) ∈ LinearMap.range (peirceTau (K := K) e)),
        ψ ⟨(y : A) * (x : A), h⟩ = B (y : A) (x : A)) ∧
      (∀ c : A, c ∈ A22 (K := K) e →
        ∀ i : A, i ∈ LinearMap.range (peirceTau (K := K) e) →
        ∀ (h : c * i ∈ LinearMap.range (peirceTau (K := K) e)),
          ψ ⟨c * i, h⟩ = 0) ∧
      (∀ c : A, c ∈ A22 (K := K) e →
        ∀ i : A, i ∈ LinearMap.range (peirceTau (K := K) e) →
        ∀ (h : i * c ∈ LinearMap.range (peirceTau (K := K) e)),
          ψ ⟨i * c, h⟩ = 0) ∧
      (∃ t : A,
        (∃ ht : t ∈ LinearMap.range (peirceTau (K := K) e),
          t ∈ cornerSquare (K := K) e ∧ ψ ⟨t, ht⟩ ≠ 0)) := by
  classical
  let Y := A21 (K := K) e
  let X := A12 (K := K) e
  let C : Submodule K A := A22 (K := K) e
  let τ : Y ⊗[K] X →ₗ[K] A := peirceTau (K := K) e
  let β : Y ⊗[K] X →ₗ[K] K := peirceBeta (K := K) B e
  let βBar : ((Y ⊗[K] X) ⧸ LinearMap.ker τ) →ₗ[K] K :=
    Submodule.liftQ (LinearMap.ker τ) β hfac
  let eτ : ((Y ⊗[K] X) ⧸ LinearMap.ker τ) ≃ₗ[K] LinearMap.range τ :=
    τ.quotKerEquivRange
  let ψ : LinearMap.range τ →ₗ[K] K :=
    βBar.comp (eτ.symm : LinearMap.range τ →ₗ[K]
      ((Y ⊗[K] X) ⧸ LinearMap.ker τ))
  have hψ_tau : ∀ z : Y ⊗[K] X,
      ψ ⟨τ z, ⟨z, rfl⟩⟩ = β z := by
    intro z
    have hsymm : eτ.symm ⟨τ z, ⟨z, rfl⟩⟩ =
        Submodule.Quotient.mk (p := LinearMap.ker τ) z := by
      apply eτ.injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [LinearMap.quotKerEquivRange_apply_mk]
    change βBar (eτ.symm ⟨τ z, ⟨z, rfl⟩⟩) = β z
    rw [hsymm]
    change (Submodule.liftQ (LinearMap.ker τ) β hfac) (Submodule.Quotient.mk z) = β z
    rw [Submodule.liftQ_apply]
  have hψ_yx : ∀ (y : Y) (x : X)
      (h : (y : A) * (x : A) ∈ LinearMap.range τ),
      ψ ⟨(y : A) * (x : A), h⟩ = B (y : A) (x : A) := by
    intro y x h
    have hz := hψ_tau (y ⊗ₜ[K] x)
    have hτz : τ (y ⊗ₜ[K] x) = (y : A) * (x : A) := peirceTau_tmul (K := K) e y x
    have hsub : (⟨τ (y ⊗ₜ[K] x), ⟨y ⊗ₜ[K] x, rfl⟩⟩ : LinearMap.range τ) =
        ⟨(y : A) * (x : A), h⟩ := Subtype.ext hτz
    rw [hsub] at hz
    have hβz : β (y ⊗ₜ[K] x) = B (y : A) (x : A) := peirceBeta_tmul (K := K) B e y x
    rw [hβz] at hz
    exact hz
  -- Vanishing of `ψ` on `C I` and `I C`
  have hCzero : ∀ c d : A, c ∈ A22 (K := K) e → d ∈ A22 (K := K) e →
      B c d = 0 := by
    intro c d hc hd
    rw [hsupp c d, P21_eq_zero_of_mem_A22 (K := K) hc,
      P12_eq_zero_of_mem_A22 (K := K) hd]
    simp only [map_zero]
  have hpart1 := lem_peirce_defect_part1 (K := K) (e := e) he hB hCzero
  have hCI : ∀ c : A, c ∈ A22 (K := K) e →
      ∀ i : A, i ∈ LinearMap.range τ →
      ∀ (h : c * i ∈ LinearMap.range τ), ψ ⟨c * i, h⟩ = 0 := by
    intro c hc i hi h
    rcases hi with ⟨z, rfl⟩
    let lY : Y →ₗ[K] Y := cornerMulLeftY (K := K) e c hc
    let lYX : Y ⊗[K] X →ₗ[K] Y ⊗[K] X :=
      TensorProduct.map lY (LinearMap.id : X →ₗ[K] X)
    have hcomp : τ.comp lYX = (LinearMap.mulLeft K c).comp τ := by
      apply TensorProduct.ext'
      intro y x
      simp only [LinearMap.comp_apply, lYX, TensorProduct.map_tmul, LinearMap.id_apply,
        lY, cornerMulLeftY_apply, LinearMap.mulLeft_apply]
      rw [peirceTau_tmul, peirceTau_tmul]
      rw [cornerMulLeftY_apply, mul_assoc]
    have hτl : ∀ w : Y ⊗[K] X, τ (lYX w) = c * τ w := by
      intro w
      have := congrArg (fun f : Y ⊗[K] X →ₗ[K] A => f w) hcomp
      simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply] using this
    have hβzero : β.comp lYX = 0 := by
      apply TensorProduct.ext'
      intro y x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, lYX, TensorProduct.map_tmul,
        LinearMap.id_apply, lY, cornerMulLeftY_apply, β, peirceBeta_tmul]
      exact hpart1.1 c y x hc y.2 x.2
    have hβl : β (lYX z) = 0 := by
      have h0 := congrArg (fun f : Y ⊗[K] X →ₗ[K] K => f z) hβzero
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h0
    have hsub : (⟨c * τ z, h⟩ : LinearMap.range τ) =
        ⟨τ (lYX z), ⟨lYX z, rfl⟩⟩ := by
      apply Subtype.ext
      exact (hτl z).symm
    rw [hsub, hψ_tau, hβl]
  have hIC : ∀ c : A, c ∈ A22 (K := K) e →
      ∀ i : A, i ∈ LinearMap.range τ →
      ∀ (h : i * c ∈ LinearMap.range τ), ψ ⟨i * c, h⟩ = 0 := by
    intro c hc i hi h
    rcases hi with ⟨z, rfl⟩
    let rX : X →ₗ[K] X := cornerMulRightX (K := K) e c hc
    let rYX : Y ⊗[K] X →ₗ[K] Y ⊗[K] X :=
      TensorProduct.map (LinearMap.id : Y →ₗ[K] Y) rX
    have hcomp : τ.comp rYX = (LinearMap.mulRight K c).comp τ := by
      apply TensorProduct.ext'
      intro y x
      simp only [LinearMap.comp_apply, rYX, TensorProduct.map_tmul, LinearMap.id_apply,
        rX, cornerMulRightX_apply, LinearMap.mulRight_apply]
      rw [peirceTau_tmul, peirceTau_tmul]
      rw [cornerMulRightX_apply, mul_assoc]
    have hτr : ∀ w : Y ⊗[K] X, τ (rYX w) = τ w * c := by
      intro w
      have := congrArg (fun f : Y ⊗[K] X →ₗ[K] A => f w) hcomp
      simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply] using this
    have hβzero : β.comp rYX = 0 := by
      apply TensorProduct.ext'
      intro y x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, rYX, TensorProduct.map_tmul,
        LinearMap.id_apply, rX, cornerMulRightX_apply, β, peirceBeta_tmul]
      exact hpart1.2.1 c y x hc y.2 x.2
    have hβr : β (rYX z) = 0 := by
      have h0 := congrArg (fun f : Y ⊗[K] X →ₗ[K] K => f z) hβzero
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h0
    have hsub : (⟨τ z * c, h⟩ : LinearMap.range τ) =
        ⟨τ (rYX z), ⟨rYX z, rfl⟩⟩ := by
      apply Subtype.ext
      exact (hτr z).symm
    rw [hsub, hψ_tau, hβr]
  -- Non-factorization gives t in I ∩ C^2
  have hnonfac_t : ∃ t : A,
      (∃ ht : t ∈ LinearMap.range τ,
        t ∈ cornerSquare (K := K) e ∧ ψ ⟨t, ht⟩ ≠ 0) := by
    by_contra hno
    have hψzero : ∀ (t : A) (ht : t ∈ LinearMap.range τ),
        t ∈ cornerSquare (K := K) e → ψ ⟨t, ht⟩ = 0 := by
      intro t ht htC
      by_contra hne
      exact hno ⟨t, ht, htC, hne⟩
    -- Assume ψ vanishes on I ∩ C^2 and derive that B is factorized.
    -- First, the projection identities for the `(2,2)`-component.
    let pY : A →ₗ[K] Y :=
      (P21 (K := K) e).codRestrict Y
        (fun x => P21_mem_A21 (K := K) he (x := x))
    let pX : A →ₗ[K] X :=
      (P12 (K := K) e).codRestrict X
        (fun x => P12_mem_A12 (K := K) he (x := x))
    let mapYX : A ⊗[K] A →ₗ[K] Y ⊗[K] X := TensorProduct.map pY pX
    let map22 : A ⊗[K] A →ₗ[K] A ⊗[K] A :=
      TensorProduct.map (P22 (K := K) e) (P22 (K := K) e)
    have hP22_mu : (P22 (K := K) e).comp (mulMap (K := K) (A := A)) =
        τ.comp mapYX + (mulMap (K := K) (A := A)).comp map22 := by
      apply TensorProduct.ext'
      intro x y
      simp only [LinearMap.comp_apply, LinearMap.add_apply, mapYX, map22, pY, pX,
        TensorProduct.map_tmul, LinearMap.codRestrict_apply, Submodule.coe_subtype,
        mulMap_tmul]
      rw [peirceTau_tmul]
      exact P22_mul_eq (K := K) he x y
    have hmul22_mem : ∀ z : A ⊗[K] A,
        mulMap (K := K) (A := A) (map22 z) ∈ cornerSquare (K := K) e := by
      intro z
      let q : A →ₗ[K] A ⧸ cornerSquare (K := K) e :=
        Submodule.mkQ (cornerSquare (K := K) e)
      have hqzero : q.comp ((mulMap (K := K) (A := A)).comp map22) = 0 := by
        apply TensorProduct.ext'
        intro x y
        simp only [LinearMap.comp_apply, map22, TensorProduct.map_tmul, mulMap_tmul,
          LinearMap.zero_apply, q]
        exact (Submodule.Quotient.mk_eq_zero (cornerSquare (K := K) e)).mpr
          (mul_mem_cornerSquare (K := K) (P22_mem_A22 (K := K) he (x := x))
            (P22_mem_A22 (K := K) he (x := y)))
      have h0 := congrArg (fun f : A ⊗[K] A →ₗ[K] A ⧸ cornerSquare (K := K) e => f z) hqzero
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, q] at h0
      exact (Submodule.Quotient.mk_eq_zero (cornerSquare (K := K) e)).mp h0
    have hbeta_mapYX : β.comp mapYX = Blin B := by
      apply TensorProduct.ext'
      intro x y
      simp only [LinearMap.comp_apply, mapYX, pY, pX, TensorProduct.map_tmul,
        LinearMap.codRestrict_apply, Submodule.coe_subtype, β, peirceBeta_tmul,
        Blin_tmul]
      exact (hsupp x y).symm
    apply hnonfac
    rw [isFactorized_iff_vanishes_ker]
    intro z hz
    have hμz : mulMap (K := K) (A := A) z = 0 := LinearMap.mem_ker.mp hz
    have hP22zero : P22 (K := K) e (mulMap (K := K) (A := A) z) = 0 := by
      rw [hμz, map_zero]
    have hrel : τ (mapYX z) + mulMap (K := K) (A := A) (map22 z) = 0 := by
      have h := congrArg (fun f : A ⊗[K] A →ₗ[K] A => f z) hP22_mu
      simp only [LinearMap.comp_apply, LinearMap.add_apply] at h
      rw [← h, hP22zero]
    have hmemC2 : τ (mapYX z) ∈ cornerSquare (K := K) e := by
      have hv : mulMap (K := K) (A := A) (map22 z) ∈ cornerSquare (K := K) e :=
        hmul22_mem z
      have hneg : τ (mapYX z) = - mulMap (K := K) (A := A) (map22 z) :=
        eq_neg_of_add_eq_zero_left hrel
      rw [hneg]
      exact Submodule.neg_mem _ hv
    have hmemI : τ (mapYX z) ∈ LinearMap.range τ := ⟨mapYX z, rfl⟩
    have hψ0 : ψ ⟨τ (mapYX z), hmemI⟩ = 0 := hψzero _ hmemI hmemC2
    have hψβ : ψ ⟨τ (mapYX z), hmemI⟩ = β (mapYX z) := hψ_tau (mapYX z)
    have hβB : β (mapYX z) = Blin B z := by
      have h := congrArg (fun f : A ⊗[K] A →ₗ[K] K => f z) hbeta_mapYX
      simpa only [LinearMap.comp_apply] using h
    rw [← hβB, ← hψβ]
    exact hψ0
  exact ⟨ψ, hψ_yx, hCI, hIC, hnonfac_t⟩


/-! ## Small linear-algebra helpers -/

/-- In a one-dimensional vector space, every vector is a scalar multiple of
any fixed nonzero vector. -/
lemma exists_smul_eq_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (hS : Module.finrank K S = 1)
    {t : V} (ht : t ∈ S) (htne : t ≠ 0) :
    ∀ u ∈ S, ∃ c : K, u = c • t := by
  have ht' : (⟨t, ht⟩ : S) ≠ 0 := by
    intro h
    exact htne (congrArg Subtype.val h)
  have htop : K ∙ (⟨t, ht⟩ : S) = ⊤ :=
    (finrank_eq_one_iff_of_ne_zero (K := K) (⟨t, ht⟩ : S) ht').mp hS
  intro u hu
  have hmem : (⟨u, hu⟩ : S) ∈ K ∙ (⟨t, ht⟩ : S) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa only [Submodule.coe_smul, Submodule.coe_subtype] using this.symm

/-- If `Y` is one-dimensional with nonzero vector `y0`, every tensor in
`Y ⊗ X` is of the form `y0 ⊗ x`. -/
lemma exists_tmul_eq_of_finrank_eq_one_left
    {Y X : Type*} [AddCommGroup Y] [Module K Y] [AddCommGroup X] [Module K X]
    (hY : Module.finrank K Y = 1) {y0 : Y} (hy0 : y0 ≠ 0) (z : Y ⊗[K] X) :
    ∃ x : X, z = y0 ⊗ₜ[K] x := by
  classical
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one K hy0
  let φ : Y ⊗[K] X →ₗ[K] X :=
    (TensorProduct.lid K X).toLinearMap.comp (TensorProduct.map ℓ (LinearMap.id : X →ₗ[K] X))
  have hφ : ∀ (y : Y) (x : X), φ (y ⊗ₜ[K] x) = ℓ y • x := by
    intro y x
    simp only [φ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul]
  refine ⟨φ z, ?_⟩
  induction z using TensorProduct.induction_on with
  | tmul y x =>
      rw [hφ]
      have htop : K ∙ y0 = ⊤ := (finrank_eq_one_iff_of_ne_zero (K := K) y0 hy0).mp hY
      have hmem : y ∈ K ∙ y0 := by
        rw [htop]
        exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      rw [← hc]
      simp only [map_smul, hℓ, smul_eq_mul, mul_one, one_mul, TensorProduct.smul_tmul]
  | zero =>
      simp only [map_zero, TensorProduct.tmul_zero]
  | add z1 z2 ih1 ih2 =>
      rw [map_add, TensorProduct.tmul_add, ← ih1, ← ih2]

/-- Nonfactorization of a Peirce-supported form gives a nonzero value on
`A21 × A12`. -/
lemma exists_Peirce_apply_ne_zero {e : A} (he : IsIdem e)
    {B : A →ₗ[K] A →ₗ[K] K}
    (hsupp : PeirceSupported (K := K) e B) (hnot : ¬ IsFactorized B) :
    ∃ y x : A, y ∈ A21 (K := K) e ∧ x ∈ A12 (K := K) e ∧ B y x ≠ 0 := by
  by_contra hno
  apply hnot
  refine ⟨0, ?_⟩
  intro u v
  rw [hsupp u v]
  have hzero : B (P21 (K := K) e u) (P12 (K := K) e v) = 0 := by
    by_contra hne
    exact hno ⟨P21 (K := K) e u, P12 (K := K) e v,
      P21_mem_A21 (K := K) he, P12_mem_A12 (K := K) he, hne⟩
  rw [hzero, LinearMap.zero_apply]

/-- The functional `ψ` on `range τ` associated with a Peirce-supported form
that factors through `τ` satisfies `ψ(τ z) = β z` for all `z`. -/
lemma psi_tau_eq_beta {e : A} {B : A →ₗ[K] A →ₗ[K] K}
    {ψ : LinearMap.range (peirceTau (K := K) e) →ₗ[K] K}
    (hψyx : ∀ (y : A21 (K := K) e) (x : A12 (K := K) e)
      (h : (y : A) * (x : A) ∈ LinearMap.range (peirceTau (K := K) e)),
        ψ ⟨(y : A) * (x : A), h⟩ = B (y : A) (x : A))
    (z : (A21 (K := K) e) ⊗[K] (A12 (K := K) e)) :
    ψ ⟨peirceTau (K := K) e z, ⟨z, rfl⟩⟩ =
      peirceBeta (K := K) B e z := by
  induction z using TensorProduct.induction_on with
  | tmul y x =>
      have hsub : (⟨peirceTau (K := K) e (y ⊗ₜ[K] x),
          ⟨y ⊗ₜ[K] x, rfl⟩⟩ : LinearMap.range (peirceTau (K := K) e)) =
          ⟨(y : A) * (x : A), ⟨y ⊗ₜ[K] x, rfl⟩⟩ := by
        apply Subtype.ext
        exact peirceTau_tmul (K := K) e y x
      rw [hsub, hψyx y x ⟨y ⊗ₜ[K] x, rfl⟩, peirceBeta_tmul]
  | zero =>
      have h0 : (⟨peirceTau (K := K) e (0 : (A21 (K := K) e) ⊗[K] (A12 (K := K) e)),
          ⟨0, rfl⟩⟩ : LinearMap.range (peirceTau (K := K) e)) = 0 := by
        apply Subtype.ext
        exact map_zero _
      rw [h0, map_zero, map_zero]
  | add z1 z2 ih1 ih2 =>
      have hsub : (⟨peirceTau (K := K) e (z1 + z2),
          ⟨z1 + z2, rfl⟩⟩ : LinearMap.range (peirceTau (K := K) e)) =
          (⟨peirceTau (K := K) e z1, ⟨z1, rfl⟩⟩ : LinearMap.range (peirceTau (K := K) e)) +
          ⟨peirceTau (K := K) e z2, ⟨z2, rfl⟩⟩ := by
        apply Subtype.ext
        simp only [map_add, Submodule.coe_add]
      rw [hsub, map_add, map_add, ih1, ih2]

/-- If a nilpotent element `c` acts on a one-dimensional invariant submodule
`S` on the left, then it acts by zero. -/
lemma left_action_eq_zero_of_finrank_eq_one
    (S : Submodule K A) (hS : Module.finrank K S = 1)
    {c : A} (hSc : ∀ s : A, s ∈ S → c * s ∈ S)
    (hnil : ∃ m : ℕ, 1 ≤ m ∧ Zpd.MinimalF.aPow c m = 0) :
    ∀ s : A, s ∈ S → c * s = 0 := by
  classical
  by_cases hSbot : S = ⊥
  · intro s hs
    have hs0 : s = 0 := (Submodule.mem_bot K).mp (by rwa [hSbot] at hs)
    rw [hs0, mul_zero]
  have hnontriv : Nontrivial S := by
    by_contra hnt
    haveI : Subsingleton S := not_nontrivial_iff_subsingleton.mp hnt
    have hS0 : Module.finrank K S = 0 := Module.finrank_zero_of_subsingleton
    rw [hS] at hS0
    exact Nat.one_ne_zero hS0
  obtain ⟨s0, hs0ne⟩ := exists_ne (0 : S)
  have hs0mem : (s0 : A) ∈ S := s0.2
  have hs0Ane : (s0 : A) ≠ 0 := by
    intro h
    exact hs0ne (Subtype.ext h)
  have hspan : ∀ s : A, s ∈ S → ∃ β : K, s = β • (s0 : A) := by
    intro s hs
    obtain ⟨β, hβ⟩ := exists_smul_eq_of_finrank_eq_one (K := K) S hS hs0mem hs0Ane s hs
    exact ⟨β, hβ⟩
  have hcs0 : c * (s0 : A) ∈ S := hSc (s0 : A) hs0mem
  obtain ⟨α, hα⟩ := hspan (c * (s0 : A)) hcs0
  have hpow : ∀ k : ℕ, 1 ≤ k →
      Zpd.MinimalF.aPow c k * (s0 : A) = (α ^ k) • (s0 : A) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        simpa only [pow_one, Zpd.MinimalF.aPow_one] using hα
    | succ k hk ih =>
        rw [Zpd.MinimalF.aPow_succ_eq_mul_left c hk, mul_assoc, ih]
        calc c * ((α ^ k) • (s0 : A)) = (α ^ k) • (c * (s0 : A)) := by
              rw [mul_smul_comm]
          _ = (α ^ k) • (α • (s0 : A)) := by rw [hα]
          _ = (α ^ k * α) • (s0 : A) := by rw [smul_smul]
          _ = (α ^ (k + 1)) • (s0 : A) := by rw [pow_succ]
  obtain ⟨m, hm1, hm0⟩ := hnil
  have hpowm := hpow m hm1
  rw [hm0, zero_mul] at hpowm
  have hαzero : α = 0 := by
    by_contra hαne
    have hpowne : α ^ m ≠ 0 := pow_ne_zero m hαne
    have : (α ^ m) • (s0 : A) ≠ 0 := smul_ne_zero hpowne hs0Ane
    exact this hpowm.symm
  have hcs0zero : c * (s0 : A) = 0 := by
    rw [hα, hαzero, zero_smul]
  intro s hs
  obtain ⟨β, hβ⟩ := hspan s hs
  rw [hβ, mul_smul_comm, hcs0zero, smul_zero]

/-- If a nilpotent element `c` acts on a one-dimensional invariant submodule
`S` on the right, then it acts by zero. -/
lemma right_action_eq_zero_of_finrank_eq_one
    (S : Submodule K A) (hS : Module.finrank K S = 1)
    {c : A} (hSc : ∀ s : A, s ∈ S → s * c ∈ S)
    (hnil : ∃ m : ℕ, 1 ≤ m ∧ Zpd.MinimalF.aPow c m = 0) :
    ∀ s : A, s ∈ S → s * c = 0 := by
  classical
  by_cases hSbot : S = ⊥
  · intro s hs
    have hs0 : s = 0 := (Submodule.mem_bot K).mp (by rwa [hSbot] at hs)
    rw [hs0, zero_mul]
  have hnontriv : Nontrivial S := by
    by_contra hnt
    haveI : Subsingleton S := not_nontrivial_iff_subsingleton.mp hnt
    have hS0 : Module.finrank K S = 0 := Module.finrank_zero_of_subsingleton
    rw [hS] at hS0
    exact Nat.one_ne_zero hS0
  obtain ⟨s0, hs0ne⟩ := exists_ne (0 : S)
  have hs0mem : (s0 : A) ∈ S := s0.2
  have hs0Ane : (s0 : A) ≠ 0 := by
    intro h
    exact hs0ne (Subtype.ext h)
  have hspan : ∀ s : A, s ∈ S → ∃ β : K, s = β • (s0 : A) := by
    intro s hs
    obtain ⟨β, hβ⟩ := exists_smul_eq_of_finrank_eq_one (K := K) S hS hs0mem hs0Ane s hs
    exact ⟨β, hβ⟩
  have hs0c : (s0 : A) * c ∈ S := hSc (s0 : A) hs0mem
  obtain ⟨α, hα⟩ := hspan ((s0 : A) * c) hs0c
  have hpow : ∀ k : ℕ, 1 ≤ k →
      (s0 : A) * Zpd.MinimalF.aPow c k = (α ^ k) • (s0 : A) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        simpa only [pow_one, Zpd.MinimalF.aPow_one] using hα
    | succ k hk ih =>
        rw [Zpd.MinimalF.aPow_succ_eq_mul_right c hk]
        calc (s0 : A) * (Zpd.MinimalF.aPow c k * c)
            = ((s0 : A) * Zpd.MinimalF.aPow c k) * c := (mul_assoc _ _ _).symm
          _ = ((α ^ k) • (s0 : A)) * c := by rw [ih]
          _ = (α ^ k) • ((s0 : A) * c) := by rw [smul_mul_assoc]
          _ = (α ^ k) • (α • (s0 : A)) := by rw [hα]
          _ = (α ^ k * α) • (s0 : A) := by rw [smul_smul]
          _ = (α ^ (k + 1)) • (s0 : A) := by rw [pow_succ]
  obtain ⟨m, hm1, hm0⟩ := hnil
  have hpowm := hpow m hm1
  rw [hm0, mul_zero] at hpowm
  have hαzero : α = 0 := by
    by_contra hαne
    have hpowne : α ^ m ≠ 0 := pow_ne_zero m hαne
    have : (α ^ m) • (s0 : A) ≠ 0 := smul_ne_zero hpowne hs0Ane
    exact this hpowm.symm
  have hs0czero : (s0 : A) * c = 0 := by
    rw [hα, hαzero, zero_smul]
  intro s hs
  obtain ⟨β, hβ⟩ := hspan s hs
  rw [hβ, smul_mul_assoc, hs0czero, smul_zero]

/-! ## The corner-dimension cases -/

lemma contradiction_r2
    {e : A} (he : IsIdem e)
    (hr : Module.finrank K (A22 (K := K) e) = 2)
    (hcorner2 : Module.finrank K (A22 (K := K) e) = 2 →
      ∃ a : A, a ∈ A22 (K := K) e ∧ a * a ≠ 0 ∧ a * a * a = 0 ∧
        a ∉ (K ∙ (a * a)) ∧
        ∀ u : A, u ∈ A22 (K := K) e → ∃ μ ν : K, u = μ • a + ν • (a * a))
    {B' : A →ₗ[K] A →ₗ[K] K} (hB' : IsR2Form B')
    (hB'not : ¬ IsFactorized B')
    (hsupp : PeirceSupported (K := K) e B')
    (hB'Czero : ∀ c d : A, c ∈ A22 (K := K) e → d ∈ A22 (K := K) e → B' c d = 0)
    {ψ : LinearMap.range (peirceTau (K := K) e) →ₗ[K] K}
    (hCI : ∀ c : A, c ∈ A22 (K := K) e →
      ∀ i : A, i ∈ LinearMap.range (peirceTau (K := K) e) →
      ∀ (h : c * i ∈ LinearMap.range (peirceTau (K := K) e)),
        ψ ⟨c * i, h⟩ = 0)
    {t : A} (htI : t ∈ LinearMap.range (peirceTau (K := K) e))
    (htC2 : t ∈ cornerSquare (K := K) e)
    (hψtne : ψ ⟨t, htI⟩ ≠ 0) : False := by
  classical
  obtain ⟨a, haC, ha2ne, ha3, _ha_notspan, hspan⟩ := hcorner2 hr
  have ha3' : a * (a * a) = 0 := by
    rw [← mul_assoc, ha3]
  have ha4 : (a * a) * (a * a) = 0 := by
    rw [← mul_assoc (a * a) a a, ha3, zero_mul]
  have hCsq_eq : cornerSquare (K := K) e = K ∙ (a * a) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨c, d, hc, hd, rfl⟩
      obtain ⟨μ, ν, rfl⟩ := hspan c hc
      obtain ⟨μ', ν', rfl⟩ := hspan d hd
      have hprod : (μ • a + ν • (a * a)) * (μ' • a + ν' • (a * a)) =
          (μ * μ') • (a * a) := by
        rw [add_mul, mul_add, mul_add]
        simp only [Zpd.MinimalF.smul_mul_smul_eq, ha3, ha3', ha4, smul_zero, add_zero, zero_add]
      refine Submodule.mem_span_singleton.mpr ⟨μ * μ', ?_⟩
      exact hprod.symm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact mul_mem_cornerSquare (K := K) haC haC
  have ht_ne : t ≠ 0 := by
    intro h0
    apply hψtne
    have hsub : (⟨t, htI⟩ : LinearMap.range (peirceTau (K := K) e)) = 0 := by
      apply Subtype.ext
      exact h0
    rw [hsub, map_zero]
  have ht_span : t ∈ K ∙ (a * a) := by
    rw [← hCsq_eq]
    exact htC2
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp ht_span
  have hlam_ne : lam ≠ 0 := by
    intro h0
    apply ht_ne
    rw [← hlam, h0, zero_smul]
  have hIle : LinearMap.range (peirceTau (K := K) e) ≤ A22 (K := K) e :=
    range_peirceTau_le_A22 e
  have hIle2 : Module.finrank K (LinearMap.range (peirceTau (K := K) e)) ≤ 2 := by
    have h1 : Module.finrank K (LinearMap.range (peirceTau (K := K) e)) ≤
        Module.finrank K (A22 (K := K) e) := Submodule.finrank_mono hIle
    rw [hr] at h1
    exact h1
  have hIge1 : 1 ≤ Module.finrank K (LinearMap.range (peirceTau (K := K) e)) := by
    have hIne : LinearMap.range (peirceTau (K := K) e) ≠ ⊥ := by
      intro hbot
      apply ht_ne
      have hmem : t ∈ (⊥ : Submodule K A) := by rwa [hbot] at htI
      exact (Submodule.mem_bot K).mp hmem
    by_contra hlt
    have hzero : Module.finrank K (LinearMap.range (peirceTau (K := K) e)) = 0 :=
      Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt)
    exact hIne ((Submodule.finrank_eq_zero).mp hzero)
  have hIcases : Module.finrank K (LinearMap.range (peirceTau (K := K) e)) = 1 ∨
      Module.finrank K (LinearMap.range (peirceTau (K := K) e)) = 2 := by
    rcases Nat.lt_or_ge (Module.finrank K (LinearMap.range (peirceTau (K := K) e))) 2 with hlt2 | hge2
    · left
      exact le_antisymm (Nat.lt_succ_iff.mp hlt2) hIge1
    · right
      exact le_antisymm hIle2 hge2
  rcases hIcases with hI1 | hI2
  · -- dim I = 1: I = cornerSquare = K a^2
    have hIeqC : LinearMap.range (peirceTau (K := K) e) = cornerSquare (K := K) e := by
      rw [hCsq_eq]
      apply le_antisymm
      · intro u hu
        obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (K := K)
          (LinearMap.range (peirceTau (K := K) e)) hI1 htI ht_ne u hu
        rw [hc, Submodule.mem_span_singleton]
        refine ⟨c * lam, ?_⟩
        rw [← smul_smul, hlam]
      · intro u hu
        rw [Submodule.mem_span_singleton] at hu
        obtain ⟨c, rfl⟩ := hu
        have hEq : c • (a * a) = (c * lam⁻¹) • t := by
          calc c • (a * a) = ((c * lam⁻¹) * lam) • (a * a) := by
                rw [mul_assoc, inv_mul_cancel₀ hlam_ne, mul_one]
            _ = (c * lam⁻¹) • (lam • (a * a)) := by rw [smul_smul]
            _ = (c * lam⁻¹) • t := by rw [hlam]
        rw [hEq]
        exact Submodule.smul_mem _ _ htI
    obtain ⟨y0, x0, hy0, hx0, hBne⟩ :=
      exists_Peirce_apply_ne_zero (K := K) he hsupp hB'not
    let y0s : A21 (K := K) e := ⟨y0, hy0⟩
    let x0s : A12 (K := K) e := ⟨x0, hx0⟩
    have hmulI : y0 * x0 ∈ LinearMap.range (peirceTau (K := K) e) := by
      refine LinearMap.mem_range.mpr ⟨y0s ⊗ₜ[K] x0s, ?_⟩
      exact peirceTau_tmul (K := K) e y0s x0s
    have hmulC : y0 * x0 ∈ K ∙ (a * a) := by
      rw [← hCsq_eq]
      rw [← hIeqC]
      exact hmulI
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmulC
    have hsum : y0 * x0 + (-(c • a)) * a = 0 := by
      have hneg : (-(c • a)) * a = -(c • (a * a)) := by
        rw [neg_mul, smul_mul_assoc]
      rw [hneg, ← hc]
      exact add_neg_cancel _
    have h4 := hB'.2.1 y0 x0 (-(c • a)) a hsum
    have hBa : B' a a = 0 := hB'Czero a a haC haC
    have hBca : B' (-(c • a)) a = 0 := by
      have hca : (-(c • a)) = (-c) • a := by rw [neg_smul]
      rw [hca, map_smul, LinearMap.smul_apply, hBa, smul_zero]
    rw [hBca, add_zero] at h4
    exact hBne h4
  · -- dim I = 2: I = A22 and ψ(a * a) = 0, hence ψ(t) = 0
    have hIeqA22 : LinearMap.range (peirceTau (K := K) e) = A22 (K := K) e :=
      Submodule.eq_of_le_of_finrank_eq hIle (by rw [hI2, hr])
    have haI : a ∈ LinearMap.range (peirceTau (K := K) e) := by
      rw [hIeqA22]
      exact haC
    have haaI : a * a ∈ LinearMap.range (peirceTau (K := K) e) := by
      rw [hIeqA22]
      exact A22_mul_A22 (K := K) haC haC
    have hψaa0 : ψ ⟨a * a, haaI⟩ = 0 := hCI a haC a haI haaI
    have hsub : (⟨t, htI⟩ : LinearMap.range (peirceTau (K := K) e)) =
        lam • (⟨a * a, haaI⟩ : LinearMap.range (peirceTau (K := K) e)) := by
      apply Subtype.ext
      simp only [Submodule.coe_smul, Submodule.coe_subtype]
      exact hlam.symm
    have hψt0 : ψ ⟨t, htI⟩ = 0 := by
      rw [hsub, map_smul, hψaa0, smul_zero]
    exact hψtne hψt0

/-! ## Preparatory lemmas for `lem:no-idempotent` -/

/-- Coercion of a list product from a nonunital subalgebra to the ambient
algebra. -/
lemma listProd_subtype_coe (C : NonUnitalSubalgebra K A) (l : List C) :
    (((Zpd.MinimalF.listProd l : C) : A)) =
      Zpd.MinimalF.listProd (l.map (fun x : C => (x : A))) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
      cases t with
      | nil => rfl
      | cons y u =>
          have hne : (y :: u : List C) ≠ [] := List.cons_ne_nil y u
          have hneA : List.map (fun z : C => (z : A)) (y :: u) ≠ [] := by
            rw [List.map_cons]
            exact List.cons_ne_nil _ _
          rw [Zpd.MinimalF.listProd_cons_of_ne_nil hne]
          rw [NonUnitalSubalgebra.coe_mul]
          rw [ih]
          simp only [List.map_cons] at hneA
          simp only [List.map_cons]
          rw [Zpd.MinimalF.listProd_cons_of_ne_nil hneA]

/-- Coercion of powers from a nonunital subalgebra to the ambient algebra. -/
lemma aPow_subtype_coe (C : NonUnitalSubalgebra K A) (c : C) (m : ℕ) :
    (((Zpd.MinimalF.aPow c m : C) : A)) = Zpd.MinimalF.aPow (c : A) m := by
  unfold Zpd.MinimalF.aPow
  rw [listProd_subtype_coe, List.map_replicate]

lemma exists_ne_zero_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module K V]
    (h : Module.finrank K V = 1) : ∃ v : V, v ≠ 0 := by
  by_contra hno
  have hzero : ∀ v : V, v = 0 := by
    intro v
    by_contra hv
    exact hno ⟨v, hv⟩
  haveI : Subsingleton V := ⟨fun x y => by rw [hzero x, hzero y]⟩
  have h0 : Module.finrank K V = 0 := Module.finrank_zero_of_subsingleton
  rw [h] at h0
  exact Nat.one_ne_zero h0

/-- Dimension bound for the non-`A11` Peirce summands: since `dim A11 >= 1`
and `dim A <= 7`, the remaining three summands have total dimension at most
`6`. -/
lemma dim_add_le_six {e : A} (he : IsIdem e) (hne : e ≠ 0)
    (hdim : Module.finrank K A ≤ 7) :
    Module.finrank K (A12 (K := K) e) + Module.finrank K (A21 (K := K) e) +
      Module.finrank K (A22 (K := K) e) ≤ 6 := by
  let a11 := Module.finrank K (A11 (K := K) e)
  let a12 := Module.finrank K (A12 (K := K) e)
  let a21 := Module.finrank K (A21 (K := K) e)
  let a22 := Module.finrank K (A22 (K := K) e)
  have hpos : 0 < a11 := finrank_A11_pos (K := K) he hne
  have hdec : Module.finrank K A = a11 + a12 + a21 + a22 :=
    finrank_peirce_decomp (K := K) e he
  have h1 : 1 + (a12 + a21 + a22) ≤ a11 + (a12 + a21 + a22) :=
    Nat.add_le_add_right (Nat.succ_le_of_lt hpos) _
  have h2 : a11 + (a12 + a21 + a22) = Module.finrank K A := by
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact hdec.symm
  have h3 : 1 + (a12 + a21 + a22) ≤ 7 :=
    le_trans h1 (le_trans (le_of_eq h2) hdim)
  have h4 : a12 + a21 + a22 ≤ 6 := by
    have h3' : 1 + (a12 + a21 + a22) ≤ 1 + 6 := h3
    exact (Nat.add_le_add_iff_left).mp h3'
  exact h4

/-- If both `A12` and `A21` are nonzero, the corner dimension is at most `4`. -/
lemma le_four_of_peirce_dims {e : A} (he : IsIdem e) (hne : e ≠ 0)
    (hdim : Module.finrank K A ≤ 7)
    (hY : 1 ≤ Module.finrank K (A21 (K := K) e))
    (hX : 1 ≤ Module.finrank K (A12 (K := K) e)) :
    Module.finrank K (A22 (K := K) e) ≤ 4 := by
  let a12 := Module.finrank K (A12 (K := K) e)
  let a21 := Module.finrank K (A21 (K := K) e)
  let a22 := Module.finrank K (A22 (K := K) e)
  have hsum : (a12 + a21) + a22 ≤ 6 := dim_add_le_six (K := K) (A := A) he hne hdim
  have h2le : 2 ≤ a12 + a21 := by
    have h := Nat.add_le_add hX hY
    exact h
  have h2a22 : 2 + a22 ≤ (a12 + a21) + a22 := Nat.add_le_add_right h2le a22
  have h52 : 2 + a22 ≤ 6 := le_trans h2a22 hsum
  have h52' : 2 + a22 ≤ 2 + 4 := h52
  exact (Nat.add_le_add_iff_left).mp h52'

lemma eq_one_or_eq_one_of_one_le_add_le_three {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ 3) : a = 1 ∨ b = 1 := by
  rcases Nat.lt_or_ge a 2 with ha1 | ha2
  · left
    exact le_antisymm (Nat.lt_succ_iff.mp ha1) ha
  · right
    have h2b : 2 + b ≤ a + b := Nat.add_le_add_right ha2 b
    have h2b3 : 2 + b ≤ 3 := le_trans h2b h
    have hb1 : b ≤ 1 := by
      have : 2 + b ≤ 2 + 1 := h2b3
      exact (Nat.add_le_add_iff_left).mp this
    exact le_antisymm hb1 hb

lemma eq_one_and_eq_one_of_one_le_add_le_two {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ 2) : a = 1 ∧ b = 1 := by
  have h2 : 2 ≤ a + b := Nat.add_le_add ha hb
  have hsum : a + b = 2 := le_antisymm h h2
  constructor
  · have ha1 : a ≤ 1 := by
      have hle : a + 1 ≤ a + b := Nat.add_le_add_left hb a
      rw [hsum] at hle
      have hle' : a + 1 ≤ 1 + 1 := hle
      exact (Nat.add_le_add_iff_right).mp hle'
    exact le_antisymm ha1 ha
  · have hb1 : b ≤ 1 := by
      have hle : 1 + b ≤ a + b := Nat.add_le_add_right ha b
      rw [hsum] at hle
      have hle' : 1 + b ≤ 1 + 1 := hle
      exact (Nat.add_le_add_iff_left).mp hle'
    exact le_antisymm hb1 hb

/-- The rank of `τ : Y ⊗ X → A` is at most `dim Y * dim X`. -/
lemma finrank_range_peirceTau_le (e : A) :
    Module.finrank K (LinearMap.range (peirceTau (K := K) e)) ≤
      Module.finrank K (A21 (K := K) e) * Module.finrank K (A12 (K := K) e) := by
  calc Module.finrank K (LinearMap.range (peirceTau (K := K) e))
      ≤ Module.finrank K ((A21 (K := K) e) ⊗[K] (A12 (K := K) e)) :=
        LinearMap.finrank_range_le (peirceTau (K := K) e)
    _ = Module.finrank K (A21 (K := K) e) * Module.finrank K (A12 (K := K) e) :=
        Module.finrank_tensorProduct


/-- Every nonzero idempotent can be enlarged (by adding an orthogonal
idempotent in its corner) until the corner `A22 e` is nilpotent. -/
lemma exists_idempotent_with_nilpotent_corner
    (h : ∃ e : A, e * e = e ∧ e ≠ 0) :
    ∃ e : A, e * e = e ∧ e ≠ 0 ∧
      Zpd.MinimalF.IsNilpotentAlg (K := K) (A := cornerSubalgebra (K := K) e) := by
  classical
  let P : ℕ → Prop := fun n => ∃ e : A, e * e = e ∧ e ≠ 0 ∧
      Module.finrank K (A22 (K := K) e) = n
  have hP : ∃ n, P n := by
    rcases h with ⟨e, he, hne⟩
    exact ⟨_, e, he, hne, rfl⟩
  obtain ⟨e, he, hne, hfin⟩ := Nat.find_spec hP
  have hnoCorner : ∀ f : A, f ∈ A22 (K := K) e → f * f = f → f = 0 := by
    intro f hf hff
    by_contra hfne
    have hf1 : e * f = 0 := ((mem_A22 (K := K)).mp hf).1
    have hf2 : f * e = 0 := ((mem_A22 (K := K)).mp hf).2
    let E : A := e + f
    have hEidem : E * E = E := by
      have hcalc : (e + f) * (e + f) = e * e + e * f + f * e + f * f := by
        noncomm_ring
      rw [hcalc, he, hf1, hf2, hff]
      abel
      rfl
    have hEne : E ≠ 0 := by
      intro h0
      have hEf : E * f = f := by
        dsimp only [E]
        rw [add_mul, hf1, hff, zero_add]
      rw [h0, zero_mul] at hEf
      exact hfne hEf.symm
    have hEef : e * (e + f) = e := by
      rw [mul_add, he, hf1, add_zero]
    have hEee : (e + f) * e = e := by
      rw [add_mul, he, hf2, add_zero]
    have hsub : A22 (K := K) E ≤ A22 (K := K) e := by
      intro x hx
      rw [mem_A22] at hx ⊢
      constructor
      · calc e * x = (e * E) * x := by rw [hEef]
          _ = e * (E * x) := mul_assoc e E x
          _ = e * 0 := by rw [hx.1]
          _ = 0 := mul_zero e
      · calc x * e = x * (E * e) := by rw [hEee]
          _ = (x * E) * e := (mul_assoc x E e).symm
          _ = 0 * e := by rw [hx.2]
          _ = 0 := zero_mul e
    have hstrict : A22 (K := K) E ≠ A22 (K := K) e := by
      intro heq
      have hfE : f ∈ A22 (K := K) E := by rw [heq]; exact hf
      have hEf0 : E * f = 0 := ((mem_A22 (K := K)).mp hfE).1
      have hEf : E * f = f := by
        dsimp only [E]
        rw [add_mul, hf1, hff, zero_add]
      exact hfne (hEf.symm.trans hEf0)
    have hlt : Module.finrank K (A22 (K := K) E) < Module.finrank K (A22 (K := K) e) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hsub hstrict)
    have hle : Nat.find hP ≤ Module.finrank K (A22 (K := K) E) :=
      Nat.find_min' hP ⟨E, hEidem, hEne, rfl⟩
    rw [← hfin] at hle
    exact (Nat.not_le_of_gt hlt) hle
  have hCno : ∀ f : cornerSubalgebra (K := K) e, f * f = f → f = 0 := by
    intro f hff
    have hfA : (f : A) * (f : A) = (f : A) := by
      have hh := congrArg (fun z : cornerSubalgebra (K := K) e => (z : A)) hff
      simpa only [NonUnitalSubalgebra.coe_mul] using hh
    have hf0 : (f : A) = 0 := hnoCorner (f : A) f.2 hfA
    exact Subtype.ext hf0
  have hnil : Zpd.MinimalF.IsNilpotentAlg (K := K) (A := cornerSubalgebra (K := K) e) :=
    Zpd.MinimalF.Assembly.isNilpotentAlg_of_no_idempotent (K := K)
      (A := cornerSubalgebra (K := K) e) hCno
  exact ⟨e, he, hne, hnil⟩

/-- From nilpotence of the corner algebra we get nilpotence of every ambient
element of `A22 e`, in the `aPow` form used by `two_le_finrank_A22...`. -/
lemma aPow_eq_zero_of_mem_corner
    {e : A} (hnil : Zpd.MinimalF.IsNilpotentAlg (K := K) (A := cornerSubalgebra (K := K) e))
    {c : A} (hc : c ∈ A22 (K := K) e) :
    ∃ m : ℕ, 1 ≤ m ∧ Zpd.MinimalF.aPow c m = 0 := by
  rcases hnil with ⟨m, hm1, hm0⟩
  refine ⟨m, hm1, ?_⟩
  let cC : cornerSubalgebra (K := K) e := ⟨c, hc⟩
  have hzeroC : Zpd.MinimalF.aPow cC m = 0 :=
    Zpd.MinimalF.aPow_eq_zero_of_pow_eq_bot (K := K)
      (A := cornerSubalgebra (K := K) e) (hmzero := hm0) (k := m) le_rfl
  have hzeroA : (((Zpd.MinimalF.aPow cC m : cornerSubalgebra (K := K) e) : A)) = 0 := by
    rw [hzeroC]
    rfl
  rw [aPow_subtype_coe] at hzeroA
  exact hzeroA


/-- Two products with the same value have equal `R_2`-form values (identity
(4.4)). -/
lemma B_eq_of_mul_eq {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B)
    {a b c d : A} (h : a * b = c * d) : B a b = B c d := by
  have hsum : a * b + (-c) * d = 0 := by
    rw [neg_mul, h]
    exact add_neg_cancel _
  have h4 := hB.2.1 a b (-c) d hsum
  have hneg : B (-c) d = - B c d := by
    have hc' : (-c : A) = (-1 : K) • c := by rw [neg_one_smul]
    rw [hc', map_smul, LinearMap.smul_apply, neg_one_smul]
  rw [hneg] at h4
  have h0 : B a b - B c d = 0 := by
    simpa only [sub_eq_add_neg] using h4
  exact sub_eq_zero.mp h0

/-- Symmetric one-dimensional tensor decomposition: if `X` is one-dimensional
with nonzero vector `x0`, every tensor in `Y ⊗ X` is of the form `y ⊗ x0`. -/
lemma exists_tmul_eq_of_finrank_eq_one_right
    {Y X : Type*} [AddCommGroup Y] [Module K Y] [AddCommGroup X] [Module K X]
    (hX : Module.finrank K X = 1) {x0 : X} (hx0 : x0 ≠ 0) (z : Y ⊗[K] X) :
    ∃ y : Y, z = y ⊗ₜ[K] x0 := by
  let e : Y ⊗[K] X ≃ₗ[K] X ⊗[K] Y := TensorProduct.comm K Y X
  obtain ⟨y, hy⟩ := exists_tmul_eq_of_finrank_eq_one_left (K := K)
    (Y := X) (X := Y) hX hx0 (e z)
  refine ⟨y, ?_⟩
  apply e.injective
  rw [hy]
  exact (TensorProduct.comm_tmul (R := K) (M := Y) (N := X) y x0).symm

/-- Contradiction from two single-product representations of the same
`t ∈ I ∩ C²`, one with factors in `Y × X` and one with factors in `C × C`. -/
lemma contradiction_of_single_products
    {e : A} {B' : A →ₗ[K] A →ₗ[K] K} (hB' : IsR2Form B')
    (hB'Czero : ∀ c d : A, c ∈ A22 (K := K) e → d ∈ A22 (K := K) e → B' c d = 0)
    {ψ : LinearMap.range (peirceTau (K := K) e) →ₗ[K] K}
    (hψ_yx : ∀ (y : A21 (K := K) e) (x : A12 (K := K) e)
        (h : (y : A) * (x : A) ∈ LinearMap.range (peirceTau (K := K) e)),
      ψ ⟨(y : A) * (x : A), h⟩ = B' (y : A) (x : A))
    {t : A} (htI : t ∈ LinearMap.range (peirceTau (K := K) e))
    (hψtne : ψ ⟨t, htI⟩ ≠ 0)
    {yA xA : A} (hy : yA ∈ A21 (K := K) e) (hx : xA ∈ A12 (K := K) e)
    {c d : A} (hc : c ∈ A22 (K := K) e) (hd : d ∈ A22 (K := K) e)
    (hxy : yA * xA = t) (hcd : c * d = t) : False := by
  let y : A21 (K := K) e := ⟨yA, hy⟩
  let x : A12 (K := K) e := ⟨xA, hx⟩
  have hmem : (y : A) * (x : A) ∈ LinearMap.range (peirceTau (K := K) e) := by
    rw [hxy]
    exact htI
  have hψeq : ψ ⟨t, htI⟩ = B' yA xA := by
    have h1 := hψ_yx y x hmem
    have hsub : (⟨t, htI⟩ : LinearMap.range (peirceTau (K := K) e)) =
        ⟨(y : A) * (x : A), hmem⟩ := Subtype.ext hxy.symm
    rw [hsub, h1]
  have hBzero : B' yA xA = 0 := by
    have hprod : yA * xA = c * d := hxy.trans hcd.symm
    rw [B_eq_of_mul_eq (K := K) (A := A) hB' hprod]
    exact hB'Czero c d hc hd
  exact hψtne (hψeq.trans hBzero)

/-- Case `r = 3` of `lem:no-idempotent`. -/
lemma contradiction_r3
    {e : A} (he : IsIdem e) (hne : e ≠ 0) (hdim7 : Module.finrank K A ≤ 7)
    (hr : Module.finrank K (A22 (K := K) e) = 3)
    (hnil : Zpd.MinimalF.IsNilpotentAlg (K := K) (A := cornerSubalgebra (K := K) e))
    (hsq : cornerSquare (K := K) e ≠ ⊥)
    {B' : A →ₗ[K] A →ₗ[K] K} (hB' : IsR2Form B')
    (hB'Czero : ∀ c d : A, c ∈ A22 (K := K) e → d ∈ A22 (K := K) e → B' c d = 0)
    {ψ : LinearMap.range (peirceTau (K := K) e) →ₗ[K] K}
    (hψ_yx : ∀ (y : A21 (K := K) e) (x : A12 (K := K) e)
        (h : (y : A) * (x : A) ∈ LinearMap.range (peirceTau (K := K) e)),
      ψ ⟨(y : A) * (x : A), h⟩ = B' (y : A) (x : A))
    {t : A} (htI : t ∈ LinearMap.range (peirceTau (K := K) e)) (ht_ne : t ≠ 0)
    (htC2 : t ∈ cornerSquare (K := K) e) (hψtne : ψ ⟨t, htI⟩ ≠ 0) : False := by
  have hIne : LinearMap.range (peirceTau (K := K) e) ≠ ⊥ := by
    intro hbot
    have hmem : t ∈ (⊥ : Submodule K A) := by rwa [hbot] at htI
    exact ht_ne ((Submodule.mem_bot K).mp hmem)
  obtain ⟨hY, hX⟩ := one_le_finrank_A21_A12_of_range_ne_bot (K := K) (e := e) hIne
  have hsum3 : Module.finrank K (A12 (K := K) e) + Module.finrank K (A21 (K := K) e) ≤ 3 := by
    have h := dim_add_le_six (K := K) (A := A) he hne hdim7
    rw [hr] at h
    have h' : (Module.finrank K (A12 (K := K) e) + Module.finrank K (A21 (K := K) e)) + 3 ≤ 3 + 3 := h
    exact (Nat.add_le_add_iff_right).mp h'
  have hsum3' : Module.finrank K (A21 (K := K) e) + Module.finrank K (A12 (K := K) e) ≤ 3 := by
    rwa [Nat.add_comm] at hsum3
  have hdimC : Module.finrank K (cornerSubalgebra (K := K) e) = 3 := by
    rw [finrank_cornerSubalgebra_eq]
    exact hr
  have hsingle := corner_nilpotent_r3_singleProduct (K := K) (A := A) (e := e)
    he hnil hdimC hsq
  obtain ⟨c, d, hc, hd, hcd⟩ := hsingle t htC2
  rcases eq_one_or_eq_one_of_one_le_add_le_three hY hX hsum3' with hY1 | hX1
  · obtain ⟨y0, hy0ne⟩ := exists_ne_zero_of_finrank_eq_one (K := K)
      (V := A21 (K := K) e) hY1
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp htI
    obtain ⟨x, hxeq⟩ := exists_tmul_eq_of_finrank_eq_one_left (K := K)
      (Y := A21 (K := K) e) (X := A12 (K := K) e) hY1 hy0ne z
    have htx : t = (y0 : A) * (x : A) := by
      rw [← hz, hxeq]
      exact peirceTau_tmul (K := K) e y0 x
    exact contradiction_of_single_products (K := K) (A := A) (e := e)
      hB' hB'Czero hψ_yx htI hψtne y0.2 x.2 hc hd htx.symm hcd
  · obtain ⟨x0, hx0ne⟩ := exists_ne_zero_of_finrank_eq_one (K := K)
      (V := A12 (K := K) e) hX1
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp htI
    obtain ⟨y, hyeq⟩ := exists_tmul_eq_of_finrank_eq_one_right (K := K)
      (Y := A21 (K := K) e) (X := A12 (K := K) e) hX1 hx0ne z
    have htx : t = (y : A) * (x0 : A) := by
      rw [← hz, hyeq]
      exact peirceTau_tmul (K := K) e y x0
    exact contradiction_of_single_products (K := K) (A := A) (e := e)
      hB' hB'Czero hψ_yx htI hψtne y.2 x0.2 hc hd htx.symm hcd


/-- Case `r = 4` of `lem:no-idempotent`. -/
lemma contradiction_r4
    {e : A} (he : IsIdem e) (hne : e ≠ 0) (hdim7 : Module.finrank K A ≤ 7)
    (hr : Module.finrank K (A22 (K := K) e) = 4)
    (hnil : Zpd.MinimalF.IsNilpotentAlg (K := K) (A := cornerSubalgebra (K := K) e))
    (hsq : cornerSquare (K := K) e ≠ ⊥)
    {B' : A →ₗ[K] A →ₗ[K] K} (hB' : IsR2Form B')
    (hB'Czero : ∀ c d : A, c ∈ A22 (K := K) e → d ∈ A22 (K := K) e → B' c d = 0)
    {ψ : LinearMap.range (peirceTau (K := K) e) →ₗ[K] K}
    (hψ_yx : ∀ (y : A21 (K := K) e) (x : A12 (K := K) e)
        (h : (y : A) * (x : A) ∈ LinearMap.range (peirceTau (K := K) e)),
      ψ ⟨(y : A) * (x : A), h⟩ = B' (y : A) (x : A))
    {t : A} (htI : t ∈ LinearMap.range (peirceTau (K := K) e)) (ht_ne : t ≠ 0)
    (htC2 : t ∈ cornerSquare (K := K) e) (hψtne : ψ ⟨t, htI⟩ ≠ 0) : False := by
  have hIne : LinearMap.range (peirceTau (K := K) e) ≠ ⊥ := by
    intro hbot
    have hmem : t ∈ (⊥ : Submodule K A) := by rwa [hbot] at htI
    exact ht_ne ((Submodule.mem_bot K).mp hmem)
  obtain ⟨hY, hX⟩ := one_le_finrank_A21_A12_of_range_ne_bot (K := K) (e := e) hIne
  have hsum4 : Module.finrank K (A12 (K := K) e) + Module.finrank K (A21 (K := K) e) ≤ 2 := by
    have h := dim_add_le_six (K := K) (A := A) he hne hdim7
    rw [hr] at h
    have h' : (Module.finrank K (A12 (K := K) e) + Module.finrank K (A21 (K := K) e)) + 4 ≤ 4 + 2 := h
    exact (Nat.add_le_add_iff_right).mp h'
  have hsum4' : Module.finrank K (A21 (K := K) e) + Module.finrank K (A12 (K := K) e) ≤ 2 := by
    rwa [Nat.add_comm] at hsum4
  obtain ⟨hY1, hX1⟩ := eq_one_and_eq_one_of_one_le_add_le_two hY hX hsum4'
  -- nilpotent `C` acts by zero on the one-dimensional Peirce spaces
  have hCY : ∀ c : A, c ∈ A22 (K := K) e →
      ∀ y : A, y ∈ A21 (K := K) e → c * y = 0 := by
    intro c hc y hy
    have hnilc : ∃ m : ℕ, 1 ≤ m ∧ Zpd.MinimalF.aPow c m = 0 :=
      aPow_eq_zero_of_mem_corner (K := K) (A := A) (e := e) hnil hc
    have hSc : ∀ s : A, s ∈ A21 (K := K) e → c * s ∈ A21 (K := K) e :=
      fun s hs => A22_mul_A21 (K := K) hc hs
    exact left_action_eq_zero_of_finrank_eq_one (K := K) (S := A21 (K := K) e)
      hY1 hSc hnilc y hy
  have hXC : ∀ c : A, c ∈ A22 (K := K) e →
      ∀ x : A, x ∈ A12 (K := K) e → x * c = 0 := by
    intro c hc x hx
    have hnilc : ∃ m : ℕ, 1 ≤ m ∧ Zpd.MinimalF.aPow c m = 0 :=
      aPow_eq_zero_of_mem_corner (K := K) (A := A) (e := e) hnil hc
    have hSc : ∀ s : A, s ∈ A12 (K := K) e → s * c ∈ A12 (K := K) e :=
      fun s hs => A12_mul_A22 (K := K) hs hc
    exact right_action_eq_zero_of_finrank_eq_one (K := K) (S := A12 (K := K) e)
      hX1 hSc hnilc x hx
  -- associativity yields `C I = I C = 0`
  have hCIzero : ∀ c : A, c ∈ A22 (K := K) e →
      ∀ i : A, i ∈ LinearMap.range (peirceTau (K := K) e) → c * i = 0 := by
    intro c hc i hi
    obtain ⟨z, rfl⟩ := hi
    induction z using TensorProduct.induction_on with
    | tmul y x =>
        rw [peirceTau_tmul, ← mul_assoc, hCY c hc (y : A) y.2, zero_mul]
    | zero => rw [map_zero, mul_zero]
    | add z1 z2 ih1 ih2 => rw [map_add, mul_add, ih1, ih2, add_zero]
  have hICzero : ∀ c : A, c ∈ A22 (K := K) e →
      ∀ i : A, i ∈ LinearMap.range (peirceTau (K := K) e) → i * c = 0 := by
    intro c hc i hi
    obtain ⟨z, rfl⟩ := hi
    induction z using TensorProduct.induction_on with
    | tmul y x =>
        rw [peirceTau_tmul, mul_assoc, hXC c hc (x : A) x.2, mul_zero]
    | zero => rw [map_zero, zero_mul]
    | add z1 z2 ih1 ih2 => rw [map_add, add_mul, ih1, ih2, add_zero]
  have htA22 : t ∈ A22 (K := K) e := cornerSquare_le_A22 (K := K) e htC2
  let tC : cornerSubalgebra (K := K) e := ⟨t, htA22⟩
  have hannah : tC ∈ Zpd.MinimalF.Corners.ann (K := K) (A := cornerSubalgebra (K := K) e) := by
    rw [Zpd.MinimalF.Corners.mem_ann_subalgebra_iff]
    constructor
    · intro y
      exact hICzero (y : A) y.2 t htI
    · intro y
      exact hCIzero (y : A) y.2 t htI
  have hdimC : Module.finrank K (cornerSubalgebra (K := K) e) = 4 := by
    rw [finrank_cornerSubalgebra_eq]
    exact hr
  have hsqC : Zpd.MinimalF.powSubmodule (K := K) (A := cornerSubalgebra (K := K) e) 2 ≠ ⊥ :=
    (cornerSquare_ne_bot_iff (K := K) e).mp hsq
  have ht2C : tC ∈ Zpd.MinimalF.powSubmodule (K := K) (A := cornerSubalgebra (K := K) e) 2 := by
    have hmem := htC2
    rw [cornerSquare_eq_map_powSubmodule_two (K := K) e] at hmem
    rcases Submodule.mem_map.mp hmem with ⟨u, hu2, huval⟩
    have huval' : (u : A) = t := by simpa only [cornerIncl_apply] using huval
    have huc : u = tC := Subtype.ext huval'
    rwa [huc] at hu2
  obtain ⟨xC, yC, hxyC⟩ :=
    Zpd.MinimalF.Corners.nilpotent_corners_r4_subalgebra (K := K) (A := A)
      (cornerSubalgebra (K := K) e) hnil hdimC hsqC hannah ht2C
  have hcd : (xC : A) * (yC : A) = t := by
    have hval := congrArg (fun z : cornerSubalgebra (K := K) e => (z : A)) hxyC
    simpa only [NonUnitalSubalgebra.coe_mul, tC] using hval
  -- one-dimensional `Y` gives `t = y0 * x`
  obtain ⟨y0, hy0ne⟩ := exists_ne_zero_of_finrank_eq_one (K := K)
    (V := A21 (K := K) e) hY1
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp htI
  obtain ⟨x, hxeq⟩ := exists_tmul_eq_of_finrank_eq_one_left (K := K)
    (Y := A21 (K := K) e) (X := A12 (K := K) e) hY1 hy0ne z
  have htx : t = (y0 : A) * (x : A) := by
    rw [← hz, hxeq]
    exact peirceTau_tmul (K := K) e y0 x
  exact contradiction_of_single_products (K := K) (A := A) (e := e)
    hB' hB'Czero hψ_yx htI hψtne y0.2 x.2 xC.2 yC.2 htx.symm hcd


/-- **Lemma `lem:no-idempotent`** (minimal form): a counterexample `A` of
dimension at most `7` which is minimal among all counterexamples has no
nonzero idempotent. -/
theorem no_idempotent_of_minimal
    (hdim7 : Module.finrank K A ≤ 7)
    (hnot : ¬ IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) A))
    (hmin : ∀ (D : Zpd.MinimalF.CounterAlg K), D.IsCounterexample →
      Module.finrank K A ≤ Module.finrank K D.carrier)
    {e : A} (he : e * e = e) : e = 0 := by
  by_contra hne
  obtain ⟨e, he, hne, hnil⟩ :=
    exists_idempotent_with_nilpotent_corner (K := K) (A := A) ⟨e, he, hne⟩
  obtain ⟨B', hB', hB'not, hsupp, hB'Czero⟩ :=
    exists_supported_form_of_minimal (K := K) (A := A) hnot hmin he hne
  -- The defect bound rules out the case where `B'` is not factoring through `τ`.
  have hfac : LinearMap.ker (peirceTau (K := K) e) ≤
      LinearMap.ker (peirceBeta (K := K) B' e) := by
    by_contra hnotfac
    have hIbound : 5 ≤ Module.finrank K (LinearMap.range (peirceTau (K := K) e)) :=
      Zpd.PaperMinimalNonunital.Item10.lem_peirce_defect_bound_unconditional
        (K := K) (A := A) he hB' hnotfac
    have hIne : LinearMap.range (peirceTau (K := K) e) ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank K (LinearMap.range (peirceTau (K := K) e)) = 0 := by
        rw [hbot]
        exact finrank_bot K A
      rw [h0] at hIbound
      exact (Nat.not_succ_le_zero 4) hIbound
    obtain ⟨hY, hX⟩ := one_le_finrank_A21_A12_of_range_ne_bot (K := K) (e := e) hIne
    have hIleC : Module.finrank K (LinearMap.range (peirceTau (K := K) e)) ≤
        Module.finrank K (A22 (K := K) e) :=
      Submodule.finrank_mono (range_peirceTau_le_A22 (K := K) (A := A) (e := e))
    have hCge5 : 5 ≤ Module.finrank K (A22 (K := K) e) := le_trans hIbound hIleC
    have hCle4 : Module.finrank K (A22 (K := K) e) ≤ 4 :=
      le_four_of_peirce_dims (K := K) (A := A) he hne hdim7 hY hX
    have h54 : 5 ≤ 4 := le_trans hCge5 hCle4
    exact (Nat.not_succ_le_self 4) h54
  obtain ⟨ψ, hψ_yx, hCI, hIC, ⟨t, htI, htC2, hψtne⟩⟩ :=
    exists_defect_part2_supported (K := K) (A := A) (e := e)
      he hB' hsupp hfac hB'not
  have ht_ne : t ≠ 0 := by
    intro h0
    apply hψtne
    have hsub : (⟨t, htI⟩ : LinearMap.range (peirceTau (K := K) e)) = 0 := Subtype.ext h0
    rw [hsub, map_zero]
  have hIne : LinearMap.range (peirceTau (K := K) e) ≠ ⊥ := by
    intro hbot
    have hmem : t ∈ (⊥ : Submodule K A) := by rwa [hbot] at htI
    exact ht_ne ((Submodule.mem_bot K).mp hmem)
  obtain ⟨hY, hX⟩ := one_le_finrank_A21_A12_of_range_ne_bot (K := K) (e := e) hIne
  have hC2ne : cornerSquare (K := K) e ≠ ⊥ := by
    intro hbot
    have hmem : t ∈ (⊥ : Submodule K A) := by rwa [hbot] at htC2
    exact ht_ne ((Submodule.mem_bot K).mp hmem)
  have hr_ge2 : 2 ≤ Module.finrank K (A22 (K := K) e) :=
    two_le_finrank_A22_of_cornerSquare_ne_bot (K := K) (e := e)
      (fun c hc => aPow_eq_zero_of_mem_corner (K := K) (A := A) (e := e) hnil hc) hC2ne
  have hr_le4 : Module.finrank K (A22 (K := K) e) ≤ 4 :=
    le_four_of_peirce_dims (K := K) (A := A) he hne hdim7 hY hX
  have hr_cases : Module.finrank K (A22 (K := K) e) = 2 ∨
      Module.finrank K (A22 (K := K) e) = 3 ∨
      Module.finrank K (A22 (K := K) e) = 4 := by
    rcases Nat.lt_or_ge (Module.finrank K (A22 (K := K) e)) 3 with hlt3 | hge3
    · left
      exact le_antisymm (Nat.lt_succ_iff.mp hlt3) hr_ge2
    · rcases Nat.lt_or_ge (Module.finrank K (A22 (K := K) e)) 4 with hlt4 | hge4
      · right
        left
        exact le_antisymm (Nat.lt_succ_iff.mp hlt4) hge3
      · right
        right
        exact le_antisymm hr_le4 hge4
  rcases hr_cases with hr2 | hr3 | hr4
  · -- `r = 2`
    obtain ⟨a, haC, ha2ne, ha3, _hCsqEq, hspanA, _hsingleA⟩ :=
      corner_nilpotent_r2 (K := K) (A := A) (e := e) he hnil
        (by rw [finrank_cornerSubalgebra_eq]; exact hr2) hC2ne
    have ha3' : a * a * a = 0 := by
      rw [mul_assoc]
      exact ha3
    have ha_notspan : a ∉ (K ∙ (a * a)) := by
      intro hspan
      rw [Submodule.mem_span_singleton] at hspan
      obtain ⟨lam, hlam⟩ := hspan
      have hsqzero : a * a = 0 := by
        have hh := congrArg (fun x : A => x * a) hlam.symm
        rw [smul_mul_assoc, mul_assoc, ha3] at hh
        simpa only [smul_zero] using hh
      exact ha2ne hsqzero
    have hcorner2 : Module.finrank K (A22 (K := K) e) = 2 →
        ∃ a : A, a ∈ A22 (K := K) e ∧ a * a ≠ 0 ∧ a * a * a = 0 ∧
          a ∉ (K ∙ (a * a)) ∧
          ∀ u : A, u ∈ A22 (K := K) e → ∃ μ ν : K, u = μ • a + ν • (a * a) := by
      intro _
      exact ⟨a, haC, ha2ne, ha3', ha_notspan, hspanA⟩
    exact contradiction_r2 (K := K) (A := A) (e := e)
      he hr2 hcorner2 hB' hB'not hsupp hB'Czero hCI htI htC2 hψtne
  · -- `r = 3`
    exact contradiction_r3 (K := K) (A := A) (e := e)
      he hne hdim7 hr3 hnil hC2ne hB' hB'Czero hψ_yx htI ht_ne htC2 hψtne
  · -- `r = 4`
    exact contradiction_r4 (K := K) (A := A) (e := e)
      he hne hdim7 hr4 hnil hC2ne hB' hB'Czero hψ_yx htI ht_ne htC2 hψtne


end Zpd.PaperMinimalNonunital.NoIdempotent

namespace Zpd.MinimalF.Assembly

universe u

/-- `lem:no-idempotent` in the bundled form: under `d_min(K) ≤ 7`, every
minimal counterexample has no nonzero idempotent. -/
theorem no_idempotent_of_dMin_le_seven {K : Type u} [Field K]
    (hle : dMin K ≤ 7) : NoIdempotentMinCounterexample K := by
  intro C hdim hce e he
  have hdim7 : Module.finrank K C.carrier ≤ 7 := by
    rw [hdim]
    exact hle
  have hmin : ∀ (D : CounterAlg K), D.IsCounterexample →
      Module.finrank K C.carrier ≤ Module.finrank K D.carrier := by
    intro D hD
    have hleD : dMin K ≤ Module.finrank K D.carrier :=
      Zpd.MinimalF.dMin_le (K := K) ⟨D, rfl, hD⟩
    rw [hdim]
    exact hleD
  exact Zpd.PaperMinimalNonunital.NoIdempotent.no_idempotent_of_minimal
    (K := K) (A := C.carrier) hdim7 hce hmin he

/-- The lower bound `7 ≤ d_min(K)` is now unconditional. -/
theorem seven_le_dMin_unconditional {K : Type u} [Field K] : 7 ≤ dMin K := by
  by_contra hlt7
  have hle7 : dMin K ≤ 7 := le_of_lt (Nat.lt_of_not_ge hlt7)
  have hno : NoIdempotentMinCounterexample K :=
    no_idempotent_of_dMin_le_seven (K := K) hle7
  exact hlt7 (seven_le_dMin_of_no_idempotent (K := K) hno
    (fun A _ _ _ _ _ h => isNilpotentAlg_of_no_idempotent (K := K) (A := A) h))

/-- `thm:general-bounds` unconditionally: `7 ≤ d_min(K) ≤ 8`, and every
seven-dimensional counterexample is nilpotent with `dim A² = 5`. -/
theorem thm_general_bounds_unconditional {K : Type u} [Field K] :
    7 ≤ dMin K ∧ dMin K ≤ 8 ∧
      (∀ C : CounterAlg K, Module.finrank K C.carrier = 7 →
        C.IsCounterexample →
          IsNilpotentAlg (K := K) (A := C.carrier) ∧
            Module.finrank K (powSubmodule (K := K) (A := C.carrier) 2) = 5) := by
  have hseven_min : 7 ≤ dMin K := seven_le_dMin_unconditional (K := K)
  have hseven : ∀ d : ℕ, HasCounterexampleDim K d → 7 ≤ d := by
    intro d hd
    exact le_trans hseven_min (dMin_le hd)
  refine ⟨hseven_min, dMin_le_eight K, ?_⟩
  intro C hdim7 hnot
  have hdmin_le7 : dMin K ≤ 7 := dMin_le (K := K) ⟨C, hdim7, hnot⟩
  have hdmin_eq7 : dMin K = 7 := le_antisymm hdmin_le7 hseven_min
  have hno7 : NoIdempotentMinCounterexample K :=
    no_idempotent_of_dMin_le_seven (K := K) (le_of_eq hdmin_eq7)
  exact dim7_structure_of_no_idempotent (K := K) hno7
    (fun A _ _ _ _ _ h => isNilpotentAlg_of_no_idempotent (K := K) (A := A) h)
    hseven C hdim7 hnot

/-- `thm:dmin-eight` unconditionally: `d_min(K) = 8` for every field. -/
theorem thm_dmin_eight_unconditional {K : Type u} [Field K] : dMin K = 8 := by
  have hmain := thm_general_bounds_unconditional (K := K)
  have hseven_min : 7 ≤ dMin K := hmain.1
  have hseven : ∀ d : ℕ, HasCounterexampleDim K d → 7 ≤ d := by
    intro d hd
    exact le_trans hseven_min (dMin_le hd)
  have hstruct := hmain.2.2
  have htwogen : ∀ C : CounterAlg K, gen (K := K) (A := C.carrier) ≤ 2 →
      ¬ C.IsCounterexample := by
    intro C hgen hce
    have hBy : ∃ d : ℕ, d ≤ 2 ∧
        ZpdPapers.IsGenBy (K := K) (A := C.carrier) d :=
      ⟨ZpdPapers.gen (K := K) (A := C.carrier), hgen,
        ZpdPapers.isGenBy_gen (K := K) (A := C.carrier)⟩
    exact hce (ZpdPapers.two_gen_matrix_two_isZPD (K := K) (A := C.carrier) hBy)
  exact Zpd.MinimalF.dMin_eq_eight_of_general_bounds_structure K hseven hstruct htwogen

end Zpd.MinimalF.Assembly

namespace Zpd.PaperMinimalNonunital

/-- Paper wrapper for `thm:general-bounds` (unconditional). -/
theorem paper_thm_general_bounds (K : Type*) [Field K] :
    7 ≤ Zpd.MinimalF.dMin K ∧ Zpd.MinimalF.dMin K ≤ 8 ∧
      (∀ C : Zpd.MinimalF.CounterAlg K, Module.finrank K C.carrier = 7 →
        C.IsCounterexample →
          Zpd.MinimalF.IsNilpotentAlg (K := K) (A := C.carrier) ∧
            Module.finrank K (Zpd.MinimalF.powSubmodule (K := K) (A := C.carrier) 2) = 5) :=
  Zpd.MinimalF.Assembly.thm_general_bounds_unconditional (K := K)

/-- Paper wrapper for `thm:dmin-eight` (unconditional). -/
theorem paper_thm_dmin_eight (K : Type*) [Field K] :
    Zpd.MinimalF.dMin K = 8 :=
  Zpd.MinimalF.Assembly.thm_dmin_eight_unconditional (K := K)

end Zpd.PaperMinimalNonunital

