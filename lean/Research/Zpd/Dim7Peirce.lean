import Research.Zpd.Dim7Opposite

/-!
# Peirce decomposition and dimension bounds for non-nilpotent 7-dimensional algebras

This file formalizes the Peirce decomposition part of the proof of
`thm:nonnilpotent` in `papers/zpd-affine-rank-dim7.tex`.

For a finite-dimensional associative (not necessarily unital) `K`-algebra `A`
and an idempotent `e : A`, we define the four Peirce subspaces
`S = eAe`, `X = eAf`, `Y = fAe`, `C = fAf` purely in terms of the left and
right multiplication maps by `e`.  No unitization is required.

The file proves:
* `peirceEquiv : A ≃ₗ[K] S × X × Y × C` and the Peirce multiplication table;
* descriptions of `A^2` and the annihilators in Peirce components;
* the dimension inequalities (3.2), (3.5), (3.6) of the paper;
* the numerical case restrictions for `r = dim C`.
-/

open LinearMap

namespace ZpdPeirce

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

section Basic

/-- Left multiplication by `e`. -/
noncomputable abbrev Le (e : A) : A →ₗ[K] A := LinearMap.mulLeft K e

/-- Right multiplication by `e`. -/
noncomputable abbrev Re (e : A) : A →ₗ[K] A := LinearMap.mulRight K e

@[simp] lemma Le_apply (e x : A) : Le (K := K) e x = e * x := rfl
@[simp] lemma Re_apply (e x : A) : Re (K := K) e x = x * e := rfl

/-- The `eAe` Peirce projection `x ↦ e * x * e`. -/
noncomputable def pS (e : A) : A →ₗ[K] A := (Re (K := K) e).comp (Le (K := K) e)

/-- The `eA(1-e)` Peirce projection `x ↦ e * x - e * x * e`. -/
noncomputable def pX (e : A) : A →ₗ[K] A := (Le (K := K) e) - pS (K := K) e

/-- The `(1-e)Ae` Peirce projection `x ↦ x * e - e * x * e`. -/
noncomputable def pY (e : A) : A →ₗ[K] A := (Re (K := K) e) - pS (K := K) e

/-- The `(1-e)A(1-e)` Peirce projection. -/
noncomputable def pC (e : A) : A →ₗ[K] A :=
  LinearMap.id - (Le (K := K) e) - (Re (K := K) e) + pS (K := K) e

@[simp] lemma pS_apply (e x : A) : pS (K := K) e x = e * x * e := by
  simp only [pS, LinearMap.comp_apply, Le_apply, Re_apply]

@[simp] lemma pX_apply (e x : A) : pX (K := K) e x = e * x - e * x * e := by
  simp only [pX, pS_apply, LinearMap.sub_apply, Le_apply]

@[simp] lemma pY_apply (e x : A) : pY (K := K) e x = x * e - e * x * e := by
  simp only [pY, pS_apply, LinearMap.sub_apply, Re_apply]

@[simp] lemma pC_apply (e x : A) : pC (K := K) e x = x - e * x - x * e + e * x * e := by
  simp only [pC, pS_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.id_apply, Le_apply, Re_apply]

lemma pS_add_pX_pY_pC (e x : A) :
    pS (K := K) e x + pX (K := K) e x + pY (K := K) e x + pC (K := K) e x = x := by
  simp only [pS_apply, pX_apply, pY_apply, pC_apply]
  abel

lemma e_mul_pS (he : e * e = e) (x : A) : e * pS (K := K) e x = pS (K := K) e x := by
  rw [pS_apply, ← mul_assoc e (e * x) e, ← mul_assoc e e x, he]

lemma pS_mul_e (he : e * e = e) (x : A) : pS (K := K) e x * e = pS (K := K) e x := by
  rw [pS_apply, mul_assoc (e * x) e e, he]

lemma e_mul_pX (he : e * e = e) (x : A) : e * pX (K := K) e x = pX (K := K) e x := by
  rw [pX_apply, mul_sub, ← mul_assoc e e x, he]
  rw [← mul_assoc e (e * x) e, ← mul_assoc e e x, he]

lemma pX_mul_e (he : e * e = e) (x : A) : pX (K := K) e x * e = 0 := by
  rw [pX_apply, sub_mul, mul_assoc (e * x) e e, he, sub_self]

lemma e_mul_pY (he : e * e = e) (x : A) : e * pY (K := K) e x = 0 := by
  rw [pY_apply, mul_sub]
  simp only [mul_assoc]
  rw [← mul_assoc e e (x * e), he, sub_self]

lemma pY_mul_e (he : e * e = e) (x : A) : pY (K := K) e x * e = pY (K := K) e x := by
  rw [pY_apply, sub_mul, mul_assoc x e e, he, mul_assoc (e * x) e e, he]

lemma e_mul_pC (he : e * e = e) (x : A) : e * pC (K := K) e x = 0 := by
  rw [pC_apply]
  simp only [mul_add, mul_sub, mul_assoc]
  rw [← mul_assoc e e x, he, ← mul_assoc e e (x * e), he]
  abel

lemma pC_mul_e (he : e * e = e) (x : A) : pC (K := K) e x * e = 0 := by
  rw [pC_apply, add_mul, sub_mul, sub_mul]
  simp only [mul_assoc, he]
  abel

/-- `S = eAe`. -/
noncomputable def S (e : A) : Submodule K A := LinearMap.range (pS (K := K) e)

/-- `X = eA(1-e)`. -/
noncomputable def X (e : A) : Submodule K A := LinearMap.range (pX (K := K) e)

/-- `Y = (1-e)Ae`. -/
noncomputable def Y (e : A) : Submodule K A := LinearMap.range (pY (K := K) e)

/-- `C = (1-e)A(1-e)`. -/
noncomputable def C (e : A) : Submodule K A := LinearMap.range (pC (K := K) e)

lemma mem_S_iff (he : e * e = e) (x : A) :
    x ∈ S (K := K) e ↔ e * x = x ∧ x * e = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e_mul_pS he y, pS_mul_e he y⟩
  · rintro ⟨h1, h2⟩
    refine ⟨x, ?_⟩
    rw [pS_apply, h1, h2]

lemma mem_X_iff (he : e * e = e) (x : A) :
    x ∈ X (K := K) e ↔ e * x = x ∧ x * e = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e_mul_pX he y, pX_mul_e he y⟩
  · rintro ⟨h1, h2⟩
    refine ⟨x, ?_⟩
    rw [pX_apply, h1, h2, sub_zero]

lemma mem_Y_iff (he : e * e = e) (x : A) :
    x ∈ Y (K := K) e ↔ e * x = 0 ∧ x * e = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e_mul_pY he y, pY_mul_e he y⟩
  · rintro ⟨h1, h2⟩
    refine ⟨x, ?_⟩
    rw [pY_apply, h1, h2, zero_mul, sub_zero]

lemma mem_C_iff (he : e * e = e) (x : A) :
    x ∈ C (K := K) e ↔ e * x = 0 ∧ x * e = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e_mul_pC he y, pC_mul_e he y⟩
  · rintro ⟨h1, h2⟩
    refine ⟨x, ?_⟩
    rw [pC_apply, h1, h2]
    simp only [zero_mul, sub_zero, add_zero]

lemma pS_of_mem_S (he : e * e = e) {x : A} (hx : x ∈ S (K := K) e) : pS (K := K) e x = x := by
  obtain ⟨h1, h2⟩ := (mem_S_iff he x).mp hx
  rw [pS_apply, h1, h2]

lemma pX_of_mem_X (he : e * e = e) {x : A} (hx : x ∈ X (K := K) e) : pX (K := K) e x = x := by
  obtain ⟨h1, h2⟩ := (mem_X_iff he x).mp hx
  rw [pX_apply, h1, h2, sub_zero]

lemma pY_of_mem_Y (he : e * e = e) {x : A} (hx : x ∈ Y (K := K) e) : pY (K := K) e x = x := by
  obtain ⟨h1, h2⟩ := (mem_Y_iff he x).mp hx
  rw [pY_apply, h1, h2, zero_mul, sub_zero]

lemma pC_of_mem_C (he : e * e = e) {x : A} (hx : x ∈ C (K := K) e) : pC (K := K) e x = x := by
  obtain ⟨h1, h2⟩ := (mem_C_iff he x).mp hx
  rw [pC_apply, h1, h2]
  simp only [zero_mul, sub_zero, add_zero]

end Basic


section Projections

lemma pS_pS (he : e * e = e) (x : A) : pS (K := K) e (pS (K := K) e x) = pS (K := K) e x := by
  rw [pS_apply, e_mul_pS he, pS_mul_e he]

lemma pX_pX (he : e * e = e) (x : A) : pX (K := K) e (pX (K := K) e x) = pX (K := K) e x :=
  pX_of_mem_X he ⟨x, rfl⟩

lemma pY_pY (he : e * e = e) (x : A) : pY (K := K) e (pY (K := K) e x) = pY (K := K) e x :=
  pY_of_mem_Y he ⟨x, rfl⟩

lemma pC_pC (he : e * e = e) (x : A) : pC (K := K) e (pC (K := K) e x) = pC (K := K) e x :=
  pC_of_mem_C he ⟨x, rfl⟩

lemma pS_pX (he : e * e = e) (x : A) : pS (K := K) e (pX (K := K) e x) = 0 := by
  rw [pS_apply, mul_assoc, pX_mul_e he, mul_zero]

lemma pS_pY (he : e * e = e) (x : A) : pS (K := K) e (pY (K := K) e x) = 0 := by
  rw [pS_apply, e_mul_pY he, zero_mul]

lemma pS_pC (he : e * e = e) (x : A) : pS (K := K) e (pC (K := K) e x) = 0 := by
  rw [pS_apply, e_mul_pC he, zero_mul]

lemma pX_pS (he : e * e = e) (x : A) : pX (K := K) e (pS (K := K) e x) = 0 := by
  rw [pX_apply, e_mul_pS he, pS_mul_e he, sub_self]

lemma pX_pY (he : e * e = e) (x : A) : pX (K := K) e (pY (K := K) e x) = 0 := by
  rw [pX_apply, e_mul_pY he, zero_mul, sub_zero]

lemma pX_pC (he : e * e = e) (x : A) : pX (K := K) e (pC (K := K) e x) = 0 := by
  rw [pX_apply, e_mul_pC he, zero_mul, sub_zero]

lemma pY_pS (he : e * e = e) (x : A) : pY (K := K) e (pS (K := K) e x) = 0 := by
  rw [pY_apply, pS_mul_e he, e_mul_pS he, pS_mul_e he, sub_self]

lemma pY_pX (he : e * e = e) (x : A) : pY (K := K) e (pX (K := K) e x) = 0 := by
  rw [pY_apply, pX_mul_e he, e_mul_pX he, pX_mul_e he, sub_self]

lemma pY_pC (he : e * e = e) (x : A) : pY (K := K) e (pC (K := K) e x) = 0 := by
  rw [pY_apply, pC_mul_e he, e_mul_pC he, zero_mul, sub_zero]

lemma pC_pS (he : e * e = e) (x : A) : pC (K := K) e (pS (K := K) e x) = 0 := by
  rw [pC_apply, e_mul_pS he, pS_mul_e he]
  abel

lemma pC_pX (he : e * e = e) (x : A) : pC (K := K) e (pX (K := K) e x) = 0 := by
  rw [pC_apply, e_mul_pX he, pX_mul_e he]
  simp only [zero_mul, sub_self, sub_zero, add_zero]

lemma pC_pY (he : e * e = e) (x : A) : pC (K := K) e (pY (K := K) e x) = 0 := by
  rw [pC_apply, e_mul_pY he, pY_mul_e he]
  simp only [zero_mul, sub_zero, zero_sub, zero_add]
  abel

lemma pS_eq_zero_of_mem_X (he : e * e = e) {x : A} (hx : x ∈ X (K := K) e) :
    pS (K := K) e x = 0 := by
  obtain ⟨h1, h2⟩ := (mem_X_iff he x).mp hx
  rw [pS_apply, h1, h2]

lemma pS_eq_zero_of_mem_Y (he : e * e = e) {x : A} (hx : x ∈ Y (K := K) e) :
    pS (K := K) e x = 0 := by
  obtain ⟨h1, _⟩ := (mem_Y_iff he x).mp hx
  rw [pS_apply, h1, zero_mul]

lemma pS_eq_zero_of_mem_C (he : e * e = e) {x : A} (hx : x ∈ C (K := K) e) :
    pS (K := K) e x = 0 := by
  obtain ⟨h1, _⟩ := (mem_C_iff he x).mp hx
  rw [pS_apply, h1, zero_mul]

lemma pX_eq_zero_of_mem_S (he : e * e = e) {x : A} (hx : x ∈ S (K := K) e) :
    pX (K := K) e x = 0 := by
  obtain ⟨h1, h2⟩ := (mem_S_iff he x).mp hx
  rw [pX_apply, h1, h2, sub_self]

lemma pX_eq_zero_of_mem_Y (he : e * e = e) {x : A} (hx : x ∈ Y (K := K) e) :
    pX (K := K) e x = 0 := by
  obtain ⟨h1, _⟩ := (mem_Y_iff he x).mp hx
  rw [pX_apply, h1, zero_mul, sub_self]

lemma pX_eq_zero_of_mem_C (he : e * e = e) {x : A} (hx : x ∈ C (K := K) e) :
    pX (K := K) e x = 0 := by
  obtain ⟨h1, _⟩ := (mem_C_iff he x).mp hx
  rw [pX_apply, h1, zero_mul, sub_self]

lemma pY_eq_zero_of_mem_S (he : e * e = e) {x : A} (hx : x ∈ S (K := K) e) :
    pY (K := K) e x = 0 := by
  obtain ⟨h1, h2⟩ := (mem_S_iff he x).mp hx
  rw [pY_apply, h1, h2, sub_self]

lemma pY_eq_zero_of_mem_X (he : e * e = e) {x : A} (hx : x ∈ X (K := K) e) :
    pY (K := K) e x = 0 := by
  obtain ⟨h1, h2⟩ := (mem_X_iff he x).mp hx
  rw [pY_apply, h1, h2, sub_self]

lemma pY_eq_zero_of_mem_C (he : e * e = e) {x : A} (hx : x ∈ C (K := K) e) :
    pY (K := K) e x = 0 := by
  obtain ⟨h1, h2⟩ := (mem_C_iff he x).mp hx
  rw [pY_apply, h1, h2, zero_mul, sub_self]

lemma pC_eq_zero_of_mem_S (he : e * e = e) {x : A} (hx : x ∈ S (K := K) e) :
    pC (K := K) e x = 0 := by
  obtain ⟨h1, h2⟩ := (mem_S_iff he x).mp hx
  rw [pC_apply, h1, h2]
  abel

lemma pC_eq_zero_of_mem_X (he : e * e = e) {x : A} (hx : x ∈ X (K := K) e) :
    pC (K := K) e x = 0 := by
  obtain ⟨h1, h2⟩ := (mem_X_iff he x).mp hx
  rw [pC_apply, h1, h2]
  abel

lemma pC_eq_zero_of_mem_Y (he : e * e = e) {x : A} (hx : x ∈ Y (K := K) e) :
    pC (K := K) e x = 0 := by
  obtain ⟨h1, h2⟩ := (mem_Y_iff he x).mp hx
  rw [pC_apply, h1, h2, zero_mul]
  abel

end Projections

section Decomposition

/-- Sum map from the four Peirce components to `A`. -/
noncomputable def peirceSum (e : A) : (S (K := K) e × X (K := K) e × Y (K := K) e × C (K := K) e) →ₗ[K] A where
  toFun t := (t.1 : A) + (t.2.1 : A) + (t.2.2.1 : A) + (t.2.2.2 : A)
  map_add' t u := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    abel
  map_smul' c t := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_add,
      RingHom.id_apply]

@[simp] lemma peirceSum_apply (e : A)
    (t : S (K := K) e × X (K := K) e × Y (K := K) e × C (K := K) e) :
    peirceSum e t = (t.1 : A) + (t.2.1 : A) + (t.2.2.1 : A) + (t.2.2.2 : A) := rfl

lemma peirceSum_eq_zero_iff (e : A) (he : e * e = e)
    (t : S (K := K) e × X (K := K) e × Y (K := K) e × C (K := K) e) :
    peirceSum e t = 0 ↔ t = 0 := by
  constructor
  · intro h
    have hs : (t.1 : A) = 0 := by
      have h1 := congrArg (pS (K := K) e) h
      simp only [peirceSum_apply, map_add, map_zero, pS_of_mem_S he t.1.2,
        pS_eq_zero_of_mem_X he t.2.1.2, pS_eq_zero_of_mem_Y he t.2.2.1.2,
        pS_eq_zero_of_mem_C he t.2.2.2.2, add_zero, zero_add] at h1
      exact h1
    have hx : (t.2.1 : A) = 0 := by
      have h1 := congrArg (pX (K := K) e) h
      simp only [peirceSum_apply, map_add, map_zero, pX_eq_zero_of_mem_S he t.1.2,
        pX_of_mem_X he t.2.1.2, pX_eq_zero_of_mem_Y he t.2.2.1.2,
        pX_eq_zero_of_mem_C he t.2.2.2.2, add_zero, zero_add] at h1
      exact h1
    have hy : (t.2.2.1 : A) = 0 := by
      have h1 := congrArg (pY (K := K) e) h
      simp only [peirceSum_apply, map_add, map_zero, pY_eq_zero_of_mem_S he t.1.2,
        pY_eq_zero_of_mem_X he t.2.1.2, pY_of_mem_Y he t.2.2.1.2,
        pY_eq_zero_of_mem_C he t.2.2.2.2, add_zero, zero_add] at h1
      exact h1
    have hc : (t.2.2.2 : A) = 0 := by
      have h1 := congrArg (pC (K := K) e) h
      simp only [peirceSum_apply, map_add, map_zero, pC_eq_zero_of_mem_S he t.1.2,
        pC_eq_zero_of_mem_X he t.2.1.2, pC_eq_zero_of_mem_Y he t.2.2.1.2,
        pC_of_mem_C he t.2.2.2.2, add_zero, zero_add] at h1
      exact h1
    apply Prod.ext
    · exact Subtype.ext hs
    · apply Prod.ext
      · exact Subtype.ext hx
      · apply Prod.ext
        · exact Subtype.ext hy
        · exact Subtype.ext hc
  · rintro rfl
    exact map_zero (peirceSum (K := K) (A := A) e)

lemma peirceSum_injective (e : A) (he : e * e = e) : Function.Injective (peirceSum (K := K) (A := A) e) := by
  intro t u h
  have hsub : peirceSum e (t - u) = 0 := by
    rw [map_sub, h, sub_self]
  have hzero := (peirceSum_eq_zero_iff e he (t - u)).mp hsub
  exact sub_eq_zero.mp hzero

lemma peirceSum_surjective (e : A) (he : e * e = e) : Function.Surjective (peirceSum (K := K) (A := A) e) := by
  intro a
  refine ⟨(⟨pS (K := K) e a, ⟨a, rfl⟩⟩, ⟨pX (K := K) e a, ⟨a, rfl⟩⟩,
    ⟨pY (K := K) e a, ⟨a, rfl⟩⟩, ⟨pC (K := K) e a, ⟨a, rfl⟩⟩), ?_⟩
  simp only [peirceSum_apply]
  exact pS_add_pX_pY_pC e a

/-- The Peirce decomposition `A ≃ S × X × Y × C`. -/
noncomputable def peirceEquiv (e : A) (he : e * e = e) :
    A ≃ₗ[K] (S (K := K) e × X (K := K) e × Y (K := K) e × C (K := K) e) :=
  (LinearEquiv.ofBijective (peirceSum e) ⟨peirceSum_injective e he, peirceSum_surjective e he⟩).symm

lemma finrank_peirce (e : A) (he : e * e = e) [FiniteDimensional K A] :
    Module.finrank K A =
      Module.finrank K (S (K := K) e) + Module.finrank K (X (K := K) e) +
        Module.finrank K (Y (K := K) e) + Module.finrank K (C (K := K) e) := by
  have h := LinearEquiv.finrank_eq (peirceEquiv (K := K) (A := A) e he)
  rw [h]
  simp only [Module.finrank_prod]
  ac_rfl

end Decomposition


section Products

lemma mul_mem_S_of_mem_S_of_mem_S (he : e * e = e) {x y : A}
    (hx : x ∈ S (K := K) e) (hy : y ∈ S (K := K) e) :
    x * y ∈ S (K := K) e := by
  obtain ⟨hx1, hx2⟩ := (mem_S_iff he x).mp hx
  obtain ⟨hy1, hy2⟩ := (mem_S_iff he y).mp hy
  rw [mem_S_iff he]
  constructor
  · rw [← mul_assoc, hx1]
  · rw [mul_assoc, hy2]

lemma mul_mem_X_of_mem_S_of_mem_X (he : e * e = e) {x y : A}
    (hx : x ∈ S (K := K) e) (hy : y ∈ X (K := K) e) :
    x * y ∈ X (K := K) e := by
  obtain ⟨hx1, _⟩ := (mem_S_iff he x).mp hx
  obtain ⟨hy1, hy2⟩ := (mem_X_iff he y).mp hy
  rw [mem_X_iff he]
  constructor
  · rw [← mul_assoc, hx1]
  · rw [mul_assoc, hy2, mul_zero]

lemma mul_mem_X_of_mem_X_of_mem_X (he : e * e = e) {x y : A}
    (hx : x ∈ X (K := K) e) (hy : y ∈ X (K := K) e) :
    x * y ∈ X (K := K) e := by
  obtain ⟨hx1, hx2⟩ := (mem_X_iff he x).mp hx
  obtain ⟨hy1, hy2⟩ := (mem_X_iff he y).mp hy
  -- `X * X = 0`
  have h0 : x * y = 0 := by
    rw [← hy1, ← mul_assoc, hx2, zero_mul]
  rw [h0]
  exact Submodule.zero_mem _

lemma mul_mem_X_of_mem_X_of_mem_C (he : e * e = e) {x y : A}
    (hx : x ∈ X (K := K) e) (hy : y ∈ C (K := K) e) :
    x * y ∈ X (K := K) e := by
  obtain ⟨hx1, _⟩ := (mem_X_iff he x).mp hx
  obtain ⟨_, hy2⟩ := (mem_C_iff he y).mp hy
  rw [mem_X_iff he]
  constructor
  · rw [← mul_assoc, hx1]
  · rw [mul_assoc, hy2, mul_zero]

lemma mul_mem_S_of_mem_X_of_mem_Y (he : e * e = e) {x y : A}
    (hx : x ∈ X (K := K) e) (hy : y ∈ Y (K := K) e) :
    x * y ∈ S (K := K) e := by
  obtain ⟨hx1, _⟩ := (mem_X_iff he x).mp hx
  obtain ⟨_, hy2⟩ := (mem_Y_iff he y).mp hy
  rw [mem_S_iff he]
  constructor
  · rw [← mul_assoc, hx1]
  · rw [mul_assoc, hy2]

lemma mul_mem_Y_of_mem_Y_of_mem_S (he : e * e = e) {x y : A}
    (hx : x ∈ Y (K := K) e) (hy : y ∈ S (K := K) e) :
    x * y ∈ Y (K := K) e := by
  obtain ⟨hx1, _⟩ := (mem_Y_iff he x).mp hx
  obtain ⟨_, hy2⟩ := (mem_S_iff he y).mp hy
  rw [mem_Y_iff he]
  constructor
  · rw [← mul_assoc, hx1, zero_mul]
  · rw [mul_assoc, hy2]

lemma mul_mem_C_of_mem_Y_of_mem_X (he : e * e = e) {x y : A}
    (hx : x ∈ Y (K := K) e) (hy : y ∈ X (K := K) e) :
    x * y ∈ C (K := K) e := by
  obtain ⟨hx1, _⟩ := (mem_Y_iff he x).mp hx
  obtain ⟨_, hy2⟩ := (mem_X_iff he y).mp hy
  rw [mem_C_iff he]
  constructor
  · rw [← mul_assoc, hx1, zero_mul]
  · rw [mul_assoc, hy2, mul_zero]

lemma mul_mem_Y_of_mem_C_of_mem_Y (he : e * e = e) {x y : A}
    (hx : x ∈ C (K := K) e) (hy : y ∈ Y (K := K) e) :
    x * y ∈ Y (K := K) e := by
  obtain ⟨hx1, _⟩ := (mem_C_iff he x).mp hx
  obtain ⟨_, hy2⟩ := (mem_Y_iff he y).mp hy
  rw [mem_Y_iff he]
  constructor
  · rw [← mul_assoc, hx1, zero_mul]
  · rw [mul_assoc, hy2]

lemma mul_mem_C_of_mem_C_of_mem_C (he : e * e = e) {x y : A}
    (hx : x ∈ C (K := K) e) (hy : y ∈ C (K := K) e) :
    x * y ∈ C (K := K) e := by
  obtain ⟨hx1, _⟩ := (mem_C_iff he x).mp hx
  obtain ⟨_, hy2⟩ := (mem_C_iff he y).mp hy
  rw [mem_C_iff he]
  constructor
  · rw [← mul_assoc, hx1, zero_mul]
  · rw [mul_assoc, hy2, mul_zero]

lemma mul_eq_zero_of_mem_X_of_mem_S (he : e * e = e) {x y : A}
    (hx : x ∈ X (K := K) e) (hy : y ∈ S (K := K) e) : x * y = 0 := by
  obtain ⟨_, hx2⟩ := (mem_X_iff he x).mp hx
  obtain ⟨hy1, _⟩ := (mem_S_iff he y).mp hy
  rw [← hy1, ← mul_assoc, hx2, zero_mul]

lemma mul_eq_zero_of_mem_S_of_mem_Y (he : e * e = e) {x y : A}
    (hx : x ∈ S (K := K) e) (hy : y ∈ Y (K := K) e) : x * y = 0 := by
  obtain ⟨_, hx2⟩ := (mem_S_iff he x).mp hx
  obtain ⟨hy1, _⟩ := (mem_Y_iff he y).mp hy
  rw [← hx2, mul_assoc, hy1, mul_zero]

lemma mul_eq_zero_of_mem_S_of_mem_C (he : e * e = e) {x y : A}
    (hx : x ∈ S (K := K) e) (hy : y ∈ C (K := K) e) : x * y = 0 := by
  obtain ⟨_, hx2⟩ := (mem_S_iff he x).mp hx
  obtain ⟨hy1, _⟩ := (mem_C_iff he y).mp hy
  rw [← hx2, mul_assoc, hy1, mul_zero]

lemma mul_eq_zero_of_mem_X_of_mem_X (he : e * e = e) {x y : A}
    (hx : x ∈ X (K := K) e) (hy : y ∈ X (K := K) e) : x * y = 0 := by
  obtain ⟨_, hx2⟩ := (mem_X_iff he x).mp hx
  obtain ⟨hy1, _⟩ := (mem_X_iff he y).mp hy
  rw [← hy1, ← mul_assoc, hx2, zero_mul]

lemma mul_eq_zero_of_mem_Y_of_mem_Y (he : e * e = e) {x y : A}
    (hx : x ∈ Y (K := K) e) (hy : y ∈ Y (K := K) e) : x * y = 0 := by
  obtain ⟨_, hx2⟩ := (mem_Y_iff he x).mp hx
  obtain ⟨hy1, _⟩ := (mem_Y_iff he y).mp hy
  rw [← hx2, mul_assoc, hy1, mul_zero]

lemma mul_eq_zero_of_mem_Y_of_mem_C (he : e * e = e) {x y : A}
    (hx : x ∈ Y (K := K) e) (hy : y ∈ C (K := K) e) : x * y = 0 := by
  obtain ⟨_, hx2⟩ := (mem_Y_iff he x).mp hx
  obtain ⟨hy1, _⟩ := (mem_C_iff he y).mp hy
  rw [← hx2, mul_assoc, hy1, mul_zero]

lemma mul_eq_zero_of_mem_C_of_mem_S (he : e * e = e) {x y : A}
    (hx : x ∈ C (K := K) e) (hy : y ∈ S (K := K) e) : x * y = 0 := by
  obtain ⟨_, hx2⟩ := (mem_C_iff he x).mp hx
  obtain ⟨hy1, _⟩ := (mem_S_iff he y).mp hy
  rw [← hy1, ← mul_assoc, hx2, zero_mul]

lemma mul_eq_zero_of_mem_C_of_mem_X (he : e * e = e) {x y : A}
    (hx : x ∈ C (K := K) e) (hy : y ∈ X (K := K) e) : x * y = 0 := by
  obtain ⟨_, hx2⟩ := (mem_C_iff he x).mp hx
  obtain ⟨hy1, _⟩ := (mem_X_iff he y).mp hy
  rw [← hy1, ← mul_assoc, hx2, zero_mul]

end Products


section Square

/-- The span of all products `u * v` with `u ∈ U` and `v ∈ V`. -/
noncomputable def mulSpan (U V : Submodule K A) : Submodule K A :=
  Submodule.span K {z : A | ∃ u ∈ U, ∃ v ∈ V, z = u * v}

lemma mul_mem_mulSpan {U V : Submodule K A} {u v : A} (hu : u ∈ U) (hv : v ∈ V) :
    u * v ∈ mulSpan (K := K) U V :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

lemma mulSpan_mono {U U' V V' : Submodule K A} (hU : U ≤ U') (hV : V ≤ V') :
    mulSpan (K := K) U V ≤ mulSpan (K := K) U' V' := by
  rw [mulSpan, mulSpan, Submodule.span_le]
  rintro z ⟨u, hu, v, hv, rfl⟩
  exact Submodule.subset_span ⟨u, hU hu, v, hV hv, rfl⟩

/-- `A²`, the span of all products of two algebra elements. -/
noncomputable def sqSubmodule : Submodule K A := mulSpan (K := K) ⊤ ⊤

lemma mul_mem_sqSubmodule (x y : A) : x * y ∈ sqSubmodule (K := K) (A := A) :=
  mul_mem_mulSpan (U := ⊤) (V := ⊤) (Submodule.mem_top) (Submodule.mem_top)

/-- `C²`, the span of products of two elements of `C`. -/
noncomputable def C2 (e : A) : Submodule K A := mulSpan (K := K) (C (K := K) e) (C (K := K) e)

/-- `YX`, the span of products `y * x` with `y ∈ Y`, `x ∈ X`. -/
noncomputable def YX (e : A) : Submodule K A := mulSpan (K := K) (Y (K := K) e) (X (K := K) e)

lemma C2_le_C (e : A) (he : e * e = e) : C2 (K := K) e ≤ C (K := K) e := by
  rw [C2, mulSpan, Submodule.span_le]
  rintro z ⟨c1, hc1, c2, hc2, rfl⟩
  exact mul_mem_C_of_mem_C_of_mem_C he hc1 hc2

lemma YX_le_C (e : A) (he : e * e = e) : YX (K := K) e ≤ C (K := K) e := by
  rw [YX, mulSpan, Submodule.span_le]
  rintro z ⟨y, hy, x, hx, rfl⟩
  exact mul_mem_C_of_mem_Y_of_mem_X he hy hx

lemma S_le_sqSubmodule (e : A) (he : e * e = e) : S (K := K) e ≤ sqSubmodule (K := K) (A := A) := by
  intro s hs
  obtain ⟨h1, _⟩ := (mem_S_iff he s).mp hs
  rw [← h1]
  exact mul_mem_sqSubmodule e s

lemma X_le_sqSubmodule (e : A) (he : e * e = e) : X (K := K) e ≤ sqSubmodule (K := K) (A := A) := by
  intro x hx
  obtain ⟨h1, _⟩ := (mem_X_iff he x).mp hx
  rw [← h1]
  exact mul_mem_sqSubmodule e x

lemma Y_le_sqSubmodule (e : A) (he : e * e = e) : Y (K := K) e ≤ sqSubmodule (K := K) (A := A) := by
  intro y hy
  obtain ⟨_, h2⟩ := (mem_Y_iff he y).mp hy
  rw [← h2]
  exact mul_mem_sqSubmodule y e

lemma C2_le_sqSubmodule (e : A) : C2 (K := K) e ≤ sqSubmodule (K := K) (A := A) := by
  rw [C2, mulSpan, Submodule.span_le]
  rintro z ⟨c1, _, c2, _, rfl⟩
  exact mul_mem_sqSubmodule c1 c2

lemma YX_le_sqSubmodule (e : A) : YX (K := K) e ≤ sqSubmodule (K := K) (A := A) := by
  rw [YX, mulSpan, Submodule.span_le]
  rintro z ⟨y, _, x, _, rfl⟩
  exact mul_mem_sqSubmodule y x

/-- The candidate Peirce decomposition of `A²`. -/
noncomputable def sqPeirce (e : A) : Submodule K A :=
  S (K := K) e ⊔ X (K := K) e ⊔ Y (K := K) e ⊔ (C2 (K := K) e ⊔ YX (K := K) e)

lemma sqPeirce_le_sqSubmodule (e : A) (he : e * e = e) :
    sqPeirce (K := K) e ≤ sqSubmodule (K := K) (A := A) := by
  rw [sqPeirce]
  apply sup_le
  · apply sup_le
    · apply sup_le
      · exact S_le_sqSubmodule e he
      · exact X_le_sqSubmodule e he
    · exact Y_le_sqSubmodule e he
  · apply sup_le
    · exact C2_le_sqSubmodule e
    · exact YX_le_sqSubmodule e

lemma sqSubmodule_le_sqPeirce (e : A) (he : e * e = e) :
    sqSubmodule (K := K) (A := A) ≤ sqPeirce (K := K) e := by
  rw [sqSubmodule, mulSpan, Submodule.span_le]
  rintro z ⟨a, -, b, -, rfl⟩
  let sa : A := pS (K := K) e a
  let xa : A := pX (K := K) e a
  let ya : A := pY (K := K) e a
  let ca : A := pC (K := K) e a
  let sb : A := pS (K := K) e b
  let xb : A := pX (K := K) e b
  let yb : A := pY (K := K) e b
  let cb : A := pC (K := K) e b
  have ha : sa + xa + ya + ca = a := pS_add_pX_pY_pC e a
  have hb : sb + xb + yb + cb = b := pS_add_pX_pY_pC e b
  have hsa : sa ∈ S (K := K) e := ⟨a, rfl⟩
  have hxa : xa ∈ X (K := K) e := ⟨a, rfl⟩
  have hya : ya ∈ Y (K := K) e := ⟨a, rfl⟩
  have hca : ca ∈ C (K := K) e := ⟨a, rfl⟩
  have hsb : sb ∈ S (K := K) e := ⟨b, rfl⟩
  have hxb : xb ∈ X (K := K) e := ⟨b, rfl⟩
  have hyb : yb ∈ Y (K := K) e := ⟨b, rfl⟩
  have hcb : cb ∈ C (K := K) e := ⟨b, rfl⟩
  have hz1 : sa * yb = 0 := mul_eq_zero_of_mem_S_of_mem_Y he hsa hyb
  have hz2 : sa * cb = 0 := mul_eq_zero_of_mem_S_of_mem_C he hsa hcb
  have hz3 : xa * sb = 0 := mul_eq_zero_of_mem_X_of_mem_S he hxa hsb
  have hz4 : xa * xb = 0 := mul_eq_zero_of_mem_X_of_mem_X he hxa hxb
  have hz5 : ya * yb = 0 := mul_eq_zero_of_mem_Y_of_mem_Y he hya hyb
  have hz6 : ya * cb = 0 := mul_eq_zero_of_mem_Y_of_mem_C he hya hcb
  have hz7 : ca * sb = 0 := mul_eq_zero_of_mem_C_of_mem_S he hca hsb
  have hz8 : ca * xb = 0 := mul_eq_zero_of_mem_C_of_mem_X he hca hxb
  have hexp : (sa + xa + ya + ca) * (sb + xb + yb + cb) =
      sa * sb + sa * xb + xa * yb + xa * cb + ya * sb + ya * xb + ca * yb +
        ca * cb := by
    simp only [add_mul, mul_add, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8,
      zero_mul, mul_zero, add_zero, zero_add]
    abel
  rw [← ha, ← hb, hexp]
  have hSle : S (K := K) e ≤ sqPeirce (K := K) e := by
    intro t ht
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left ht))
  have hXle : X (K := K) e ≤ sqPeirce (K := K) e := by
    intro t ht
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right ht))
  have hYle : Y (K := K) e ≤ sqPeirce (K := K) e := by
    intro t ht
    exact Submodule.mem_sup_left (Submodule.mem_sup_right ht)
  have hC2le : C2 (K := K) e ≤ sqPeirce (K := K) e := by
    intro t ht
    exact Submodule.mem_sup_right (Submodule.mem_sup_left ht)
  have hYXle : YX (K := K) e ≤ sqPeirce (K := K) e := by
    intro t ht
    exact Submodule.mem_sup_right (Submodule.mem_sup_right ht)
  repeat' apply Submodule.add_mem
  all_goals first
    | exact hSle (mul_mem_S_of_mem_S_of_mem_S he hsa hsb)
    | exact hXle (mul_mem_X_of_mem_S_of_mem_X he hsa hxb)
    | exact hSle (mul_mem_S_of_mem_X_of_mem_Y he hxa hyb)
    | exact hXle (mul_mem_X_of_mem_X_of_mem_C he hxa hcb)
    | exact hYle (mul_mem_Y_of_mem_Y_of_mem_S he hya hsb)
    | exact hYXle (mul_mem_mulSpan (U := Y (K := K) e) (V := X (K := K) e) hya hxb)
    | exact hYle (mul_mem_Y_of_mem_C_of_mem_Y he hca hyb)
    | exact hC2le (mul_mem_mulSpan (U := C (K := K) e) (V := C (K := K) e) hca hcb)

/-- Equation (3.1): `A² = S ⊕ X ⊕ Y ⊕ (C² + YX)` as submodules of `A`. -/
theorem sqSubmodule_eq_sqPeirce (e : A) (he : e * e = e) :
    sqSubmodule (K := K) (A := A) = sqPeirce (K := K) e :=
  le_antisymm (sqSubmodule_le_sqPeirce e he) (sqPeirce_le_sqSubmodule e he)

end Square


section Annihilators

/-- Left annihilator inside a submodule: elements `x` with `x * U = 0`. -/
noncomputable def annLWithin (U : Submodule K A) : Submodule K A where
  carrier := {x : A | ∀ u ∈ U, x * u = 0}
  zero_mem' := by
    intro u _
    rw [zero_mul]
  add_mem' := by
    intro x y hx hy u hu
    rw [add_mul, hx u hu, hy u hu, add_zero]
  smul_mem' := by
    intro a x hx u hu
    rw [smul_mul_assoc, hx u hu, smul_zero]

/-- Right annihilator inside a submodule: elements `x` with `U * x = 0`. -/
noncomputable def annRWithin (U : Submodule K A) : Submodule K A where
  carrier := {x : A | ∀ u ∈ U, u * x = 0}
  zero_mem' := by
    intro u _
    rw [mul_zero]
  add_mem' := by
    intro x y hx hy u hu
    rw [mul_add, hx u hu, hy u hu, add_zero]
  smul_mem' := by
    intro a x hx u hu
    rw [mul_smul_comm, hx u hu, smul_zero]

/-- The paper's `X_ℓ = {x ∈ X : xY = xC = 0}`. -/
noncomputable def Xl (e : A) : Submodule K A :=
  (X (K := K) e ⊓ annLWithin (K := K) (Y (K := K) e)) ⊓ annLWithin (K := K) (C (K := K) e)

/-- The paper's `C_ℓ = {c ∈ C : cY = cC = 0}`. -/
noncomputable def Cl (e : A) : Submodule K A :=
  (C (K := K) e ⊓ annLWithin (K := K) (Y (K := K) e)) ⊓ annLWithin (K := K) (C (K := K) e)

/-- The paper's `Y_r = {y ∈ Y : Xy = Cy = 0}`. -/
noncomputable def Yr (e : A) : Submodule K A :=
  (Y (K := K) e ⊓ annRWithin (K := K) (X (K := K) e)) ⊓ annRWithin (K := K) (C (K := K) e)

/-- The paper's `C_r = {c ∈ C : Xc = Cc = 0}`. -/
noncomputable def Cr (e : A) : Submodule K A :=
  (C (K := K) e ⊓ annRWithin (K := K) (X (K := K) e)) ⊓ annRWithin (K := K) (C (K := K) e)

/-- `L_C = {c ∈ C : cC = 0}`. -/
noncomputable def LC (e : A) : Submodule K A :=
  C (K := K) e ⊓ annLWithin (K := K) (C (K := K) e)

/-- `R_C = {c ∈ C : Cc = 0}`. -/
noncomputable def RC (e : A) : Submodule K A :=
  C (K := K) e ⊓ annRWithin (K := K) (C (K := K) e)

lemma Xl_le_X (e : A) : Xl (K := K) e ≤ X (K := K) e :=
  le_trans inf_le_left inf_le_left

lemma Cl_le_C (e : A) : Cl (K := K) e ≤ C (K := K) e :=
  le_trans inf_le_left inf_le_left

lemma Yr_le_Y (e : A) : Yr (K := K) e ≤ Y (K := K) e :=
  le_trans inf_le_left inf_le_left

lemma Cr_le_C (e : A) : Cr (K := K) e ≤ C (K := K) e :=
  le_trans inf_le_left inf_le_left

lemma Cl_le_LC (e : A) : Cl (K := K) e ≤ LC (K := K) e := by
  apply le_inf
  · exact Cl_le_C e
  · exact inf_le_right

lemma Cr_le_RC (e : A) : Cr (K := K) e ≤ RC (K := K) e := by
  apply le_inf
  · exact Cr_le_C e
  · exact inf_le_right

lemma mul_e_eq_pS_add_pY (e z : A) : z * e = pS (K := K) e z + pY (K := K) e z := by
  rw [pS_apply, pY_apply]
  abel

lemma e_mul_eq_pS_add_pX (e z : A) : e * z = pS (K := K) e z + pX (K := K) e z := by
  rw [pS_apply, pX_apply]
  abel

lemma annL_mem_imp (e : A) (he : e * e = e) {z : A} (hz : z ∈ Zpd.AnnL K A) :
    pS (K := K) e z = 0 ∧ pY (K := K) e z = 0 ∧
      pX (K := K) e z ∈ Xl (K := K) e ∧ pC (K := K) e z ∈ Cl (K := K) e := by
  have hze : z * e = 0 := hz e
  have hsum : pS (K := K) e z + pY (K := K) e z = 0 := by
    rw [← mul_e_eq_pS_add_pY e z, hze]
  have hs0 : pS (K := K) e z = 0 := by
    have h := congrArg (pS (K := K) e) hsum
    simp only [map_add, map_zero, pS_pS he, pS_pY he, add_zero] at h
    exact h
  have hy0 : pY (K := K) e z = 0 := by
    have h := congrArg (pY (K := K) e) hsum
    simp only [map_add, map_zero, pY_pS he, pY_pY he, zero_add] at h
    exact h
  have hdecomp : z = pX (K := K) e z + pC (K := K) e z := by
    have h := pS_add_pX_pY_pC (K := K) e z
    rw [hs0, hy0] at h
    simpa only [zero_add, add_zero] using h.symm
  have hxY : ∀ y ∈ Y (K := K) e, pX (K := K) e z * y = 0 := by
    intro y hy
    have hzy : z * y = 0 := hz y
    rw [hdecomp, add_mul] at hzy
    have hm1 : pX (K := K) e z * y ∈ S (K := K) e :=
      mul_mem_S_of_mem_X_of_mem_Y he ⟨z, rfl⟩ hy
    have hm2 : pC (K := K) e z * y ∈ Y (K := K) e :=
      mul_mem_Y_of_mem_C_of_mem_Y he ⟨z, rfl⟩ hy
    have h := congrArg (pS (K := K) e) hzy
    simp only [map_add, map_zero, pS_of_mem_S he hm1, pS_eq_zero_of_mem_Y he hm2,
      add_zero] at h
    exact h
  have hxC : ∀ c ∈ C (K := K) e, pX (K := K) e z * c = 0 := by
    intro c hc
    have hzc : z * c = 0 := hz c
    rw [hdecomp, add_mul] at hzc
    have hm1 : pX (K := K) e z * c ∈ X (K := K) e :=
      mul_mem_X_of_mem_X_of_mem_C he ⟨z, rfl⟩ hc
    have hm2 : pC (K := K) e z * c ∈ C (K := K) e :=
      mul_mem_C_of_mem_C_of_mem_C he ⟨z, rfl⟩ hc
    have h := congrArg (pX (K := K) e) hzc
    simp only [map_add, map_zero, pX_of_mem_X he hm1, pX_eq_zero_of_mem_C he hm2,
      add_zero] at h
    exact h
  have hcY : ∀ y ∈ Y (K := K) e, pC (K := K) e z * y = 0 := by
    intro y hy
    have hzy : z * y = 0 := hz y
    rw [hdecomp, add_mul] at hzy
    have hm1 : pX (K := K) e z * y ∈ S (K := K) e :=
      mul_mem_S_of_mem_X_of_mem_Y he ⟨z, rfl⟩ hy
    have hm2 : pC (K := K) e z * y ∈ Y (K := K) e :=
      mul_mem_Y_of_mem_C_of_mem_Y he ⟨z, rfl⟩ hy
    have h := congrArg (pY (K := K) e) hzy
    simp only [map_add, map_zero, pY_eq_zero_of_mem_S he hm1,
      pY_of_mem_Y he hm2, zero_add, add_zero] at h
    exact h
  have hcC : ∀ c ∈ C (K := K) e, pC (K := K) e z * c = 0 := by
    intro c hc
    have hzc : z * c = 0 := hz c
    rw [hdecomp, add_mul] at hzc
    have hm1 : pX (K := K) e z * c ∈ X (K := K) e :=
      mul_mem_X_of_mem_X_of_mem_C he ⟨z, rfl⟩ hc
    have hm2 : pC (K := K) e z * c ∈ C (K := K) e :=
      mul_mem_C_of_mem_C_of_mem_C he ⟨z, rfl⟩ hc
    have h := congrArg (pC (K := K) e) hzc
    simp only [map_add, map_zero, pC_eq_zero_of_mem_X he hm1,
      pC_of_mem_C he hm2, zero_add, add_zero] at h
    exact h
  refine ⟨hs0, hy0, ?_, ?_⟩
  · rw [Xl, Submodule.mem_inf, Submodule.mem_inf]
    exact ⟨⟨⟨z, rfl⟩, hxY⟩, hxC⟩
  · rw [Cl, Submodule.mem_inf, Submodule.mem_inf]
    exact ⟨⟨⟨z, rfl⟩, hcY⟩, hcC⟩

lemma annL_eq (e : A) (he : e * e = e) :
    Zpd.AnnL K A = Xl (K := K) e ⊔ Cl (K := K) e := by
  apply le_antisymm
  · intro z hz
    obtain ⟨hs0, hy0, hxXl, hcCl⟩ := annL_mem_imp e he hz
    have hdecomp : z = pX (K := K) e z + pC (K := K) e z := by
      have h := pS_add_pX_pY_pC (K := K) e z
      rw [hs0, hy0] at h
      simpa only [zero_add, add_zero] using h.symm
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hxXl) (Submodule.mem_sup_right hcCl)
  · apply sup_le
    · intro x hx
      rw [Xl, Submodule.mem_inf, Submodule.mem_inf] at hx
      obtain ⟨⟨hxX, hxY⟩, hxC⟩ := hx
      intro w
      have hw : pS (K := K) e w + pX (K := K) e w + pY (K := K) e w +
          pC (K := K) e w = w := pS_add_pX_pY_pC e w
      rw [← hw]
      have h1 : x * pS (K := K) e w = 0 :=
        mul_eq_zero_of_mem_X_of_mem_S he hxX ⟨w, rfl⟩
      have h2 : x * pX (K := K) e w = 0 :=
        mul_eq_zero_of_mem_X_of_mem_X he hxX ⟨w, rfl⟩
      have h3 : x * pY (K := K) e w = 0 := hxY (pY (K := K) e w) ⟨w, rfl⟩
      have h4 : x * pC (K := K) e w = 0 := hxC (pC (K := K) e w) ⟨w, rfl⟩
      simp only [mul_add, h1, h2, h3, h4, add_zero]
    · intro c hc
      rw [Cl, Submodule.mem_inf, Submodule.mem_inf] at hc
      obtain ⟨⟨hcC, hcY⟩, hcC2⟩ := hc
      intro w
      have hw : pS (K := K) e w + pX (K := K) e w + pY (K := K) e w +
          pC (K := K) e w = w := pS_add_pX_pY_pC e w
      rw [← hw]
      have h1 : c * pS (K := K) e w = 0 :=
        mul_eq_zero_of_mem_C_of_mem_S he hcC ⟨w, rfl⟩
      have h2 : c * pX (K := K) e w = 0 :=
        mul_eq_zero_of_mem_C_of_mem_X he hcC ⟨w, rfl⟩
      have h3 : c * pY (K := K) e w = 0 := hcY (pY (K := K) e w) ⟨w, rfl⟩
      have h4 : c * pC (K := K) e w = 0 := hcC2 (pC (K := K) e w) ⟨w, rfl⟩
      simp only [mul_add, h1, h2, h3, h4, add_zero]

lemma annR_mem_imp (e : A) (he : e * e = e) {z : A} (hz : z ∈ Zpd.AnnR K A) :
    pS (K := K) e z = 0 ∧ pX (K := K) e z = 0 ∧
      pY (K := K) e z ∈ Yr (K := K) e ∧ pC (K := K) e z ∈ Cr (K := K) e := by
  have hez : e * z = 0 := hz e
  have hsum : pS (K := K) e z + pX (K := K) e z = 0 := by
    rw [← e_mul_eq_pS_add_pX e z, hez]
  have hs0 : pS (K := K) e z = 0 := by
    have h := congrArg (pS (K := K) e) hsum
    simp only [map_add, map_zero, pS_pS he, pS_pX he, add_zero] at h
    exact h
  have hx0 : pX (K := K) e z = 0 := by
    have h := congrArg (pX (K := K) e) hsum
    simp only [map_add, map_zero, pX_pS he, pX_pX he, zero_add] at h
    exact h
  have hdecomp : z = pY (K := K) e z + pC (K := K) e z := by
    have h := pS_add_pX_pY_pC (K := K) e z
    rw [hs0, hx0] at h
    simpa only [zero_add, add_zero] using h.symm
  have hyX : ∀ x ∈ X (K := K) e, x * pY (K := K) e z = 0 := by
    intro x hx
    have hxz : x * z = 0 := hz x
    rw [hdecomp, mul_add] at hxz
    have hm1 : x * pY (K := K) e z ∈ S (K := K) e :=
      mul_mem_S_of_mem_X_of_mem_Y he hx ⟨z, rfl⟩
    have hm2 : x * pC (K := K) e z ∈ X (K := K) e :=
      mul_mem_X_of_mem_X_of_mem_C he hx ⟨z, rfl⟩
    have h := congrArg (pS (K := K) e) hxz
    simp only [map_add, map_zero, pS_of_mem_S he hm1, pS_eq_zero_of_mem_X he hm2,
      add_zero] at h
    exact h
  have hyC : ∀ c ∈ C (K := K) e, c * pY (K := K) e z = 0 := by
    intro c hc
    have hcz : c * z = 0 := hz c
    rw [hdecomp, mul_add] at hcz
    have hm1 : c * pY (K := K) e z ∈ Y (K := K) e :=
      mul_mem_Y_of_mem_C_of_mem_Y he hc ⟨z, rfl⟩
    have hm2 : c * pC (K := K) e z ∈ C (K := K) e :=
      mul_mem_C_of_mem_C_of_mem_C he hc ⟨z, rfl⟩
    have h := congrArg (pY (K := K) e) hcz
    simp only [map_add, map_zero, pY_of_mem_Y he hm1, pY_eq_zero_of_mem_C he hm2,
      add_zero] at h
    exact h
  have hxZ : ∀ x ∈ X (K := K) e, x * pC (K := K) e z = 0 := by
    intro x hx
    have hxz : x * z = 0 := hz x
    rw [hdecomp, mul_add] at hxz
    have hm1 : x * pY (K := K) e z ∈ S (K := K) e :=
      mul_mem_S_of_mem_X_of_mem_Y he hx ⟨z, rfl⟩
    have hm2 : x * pC (K := K) e z ∈ X (K := K) e :=
      mul_mem_X_of_mem_X_of_mem_C he hx ⟨z, rfl⟩
    have h := congrArg (pX (K := K) e) hxz
    simp only [map_add, map_zero, pX_eq_zero_of_mem_S he hm1, pX_of_mem_X he hm2,
      zero_add, add_zero] at h
    exact h
  have hcZ : ∀ c ∈ C (K := K) e, c * pC (K := K) e z = 0 := by
    intro c hc
    have hcz : c * z = 0 := hz c
    rw [hdecomp, mul_add] at hcz
    have hm1 : c * pY (K := K) e z ∈ Y (K := K) e :=
      mul_mem_Y_of_mem_C_of_mem_Y he hc ⟨z, rfl⟩
    have hm2 : c * pC (K := K) e z ∈ C (K := K) e :=
      mul_mem_C_of_mem_C_of_mem_C he hc ⟨z, rfl⟩
    have h := congrArg (pC (K := K) e) hcz
    simp only [map_add, map_zero, pC_eq_zero_of_mem_Y he hm1, pC_of_mem_C he hm2,
      zero_add, add_zero] at h
    exact h
  refine ⟨hs0, hx0, ?_, ?_⟩
  · rw [Yr, Submodule.mem_inf, Submodule.mem_inf]
    exact ⟨⟨⟨z, rfl⟩, hyX⟩, hyC⟩
  · rw [Cr, Submodule.mem_inf, Submodule.mem_inf]
    exact ⟨⟨⟨z, rfl⟩, hxZ⟩, hcZ⟩

lemma annR_eq (e : A) (he : e * e = e) :
    Zpd.AnnR K A = Yr (K := K) e ⊔ Cr (K := K) e := by
  apply le_antisymm
  · intro z hz
    obtain ⟨hs0, hx0, hyYr, hcCr⟩ := annR_mem_imp e he hz
    have hdecomp : z = pY (K := K) e z + pC (K := K) e z := by
      have h := pS_add_pX_pY_pC (K := K) e z
      rw [hs0, hx0] at h
      simpa only [zero_add, add_zero] using h.symm
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hyYr) (Submodule.mem_sup_right hcCr)
  · apply sup_le
    · intro y hy
      rw [Yr, Submodule.mem_inf, Submodule.mem_inf] at hy
      obtain ⟨⟨hyY, hyX⟩, hyC⟩ := hy
      intro w
      have hw : pS (K := K) e w + pX (K := K) e w + pY (K := K) e w +
          pC (K := K) e w = w := pS_add_pX_pY_pC e w
      rw [← hw]
      have h1 : pS (K := K) e w * y = 0 :=
        mul_eq_zero_of_mem_S_of_mem_Y he ⟨w, rfl⟩ hyY
      have h2 : pX (K := K) e w * y = 0 := hyX (pX (K := K) e w) ⟨w, rfl⟩
      have h3 : pY (K := K) e w * y = 0 :=
        mul_eq_zero_of_mem_Y_of_mem_Y he ⟨w, rfl⟩ hyY
      have h4 : pC (K := K) e w * y = 0 := hyC (pC (K := K) e w) ⟨w, rfl⟩
      simp only [add_mul, h1, h2, h3, h4, zero_add]
    · intro c hc
      rw [Cr, Submodule.mem_inf, Submodule.mem_inf] at hc
      obtain ⟨⟨hcC, hcx⟩, hcC2⟩ := hc
      intro w
      have hw : pS (K := K) e w + pX (K := K) e w + pY (K := K) e w +
          pC (K := K) e w = w := pS_add_pX_pY_pC e w
      rw [← hw]
      have h1 : pS (K := K) e w * c = 0 :=
        mul_eq_zero_of_mem_S_of_mem_C he ⟨w, rfl⟩ hcC
      have h2 : pX (K := K) e w * c = 0 := hcx (pX (K := K) e w) ⟨w, rfl⟩
      have h3 : pY (K := K) e w * c = 0 :=
        mul_eq_zero_of_mem_Y_of_mem_C he ⟨w, rfl⟩ hcC
      have h4 : pC (K := K) e w * c = 0 := hcC2 (pC (K := K) e w) ⟨w, rfl⟩
      simp only [add_mul, h1, h2, h3, h4, zero_add]

lemma ann_eq (e : A) (he : e * e = e) :
    Zpd.AnnL K A ⊓ Zpd.AnnR K A = Cl (K := K) e ⊓ Cr (K := K) e := by
  apply le_antisymm
  · intro z hz
    obtain ⟨hs0, hy0, _, hcCl⟩ := annL_mem_imp e he hz.1
    obtain ⟨_, hx0, _, hcCr⟩ := annR_mem_imp e he hz.2
    have hzC : z = pC (K := K) e z := by
      have h := pS_add_pX_pY_pC (K := K) e z
      rw [hs0, hx0, hy0] at h
      simpa only [zero_add, add_zero] using h.symm
    rw [hzC]
    exact ⟨hcCl, hcCr⟩
  · intro z hz
    constructor
    · rw [annL_eq e he]
      exact Submodule.mem_sup_right hz.1
    · rw [annR_eq e he]
      exact Submodule.mem_sup_right hz.2

end Annihilators


section Dimensions

lemma disjoint_S_X (e : A) (he : e * e = e) : Disjoint (S (K := K) e) (X (K := K) e) := by
  rw [disjoint_iff_inf_le]
  intro z hz
  have hS := (mem_S_iff he z).mp hz.1
  have hX := (mem_X_iff he z).mp hz.2
  show z ∈ (⊥ : Submodule K A)
  rw [Submodule.mem_bot]
  rw [← hS.2, hX.2]

lemma disjoint_S_Y (e : A) (he : e * e = e) : Disjoint (S (K := K) e) (Y (K := K) e) := by
  rw [disjoint_iff_inf_le]
  intro z hz
  have hS := (mem_S_iff he z).mp hz.1
  have hY := (mem_Y_iff he z).mp hz.2
  show z ∈ (⊥ : Submodule K A)
  rw [Submodule.mem_bot]
  rw [← hS.1, hY.1]

lemma disjoint_S_C (e : A) (he : e * e = e) : Disjoint (S (K := K) e) (C (K := K) e) := by
  rw [disjoint_iff_inf_le]
  intro z hz
  have hS := (mem_S_iff he z).mp hz.1
  have hC := (mem_C_iff he z).mp hz.2
  show z ∈ (⊥ : Submodule K A)
  rw [Submodule.mem_bot]
  rw [← hS.1, hC.1]

lemma disjoint_X_Y (e : A) (he : e * e = e) : Disjoint (X (K := K) e) (Y (K := K) e) := by
  rw [disjoint_iff_inf_le]
  intro z hz
  have hX := (mem_X_iff he z).mp hz.1
  have hY := (mem_Y_iff he z).mp hz.2
  show z ∈ (⊥ : Submodule K A)
  rw [Submodule.mem_bot]
  rw [← hX.1, hY.1]

lemma disjoint_X_C (e : A) (he : e * e = e) : Disjoint (X (K := K) e) (C (K := K) e) := by
  rw [disjoint_iff_inf_le]
  intro z hz
  have hX := (mem_X_iff he z).mp hz.1
  have hC := (mem_C_iff he z).mp hz.2
  show z ∈ (⊥ : Submodule K A)
  rw [Submodule.mem_bot]
  rw [← hX.1, hC.1]

lemma disjoint_Y_C (e : A) (he : e * e = e) : Disjoint (Y (K := K) e) (C (K := K) e) := by
  rw [disjoint_iff_inf_le]
  intro z hz
  have hY := (mem_Y_iff he z).mp hz.1
  have hC := (mem_C_iff he z).mp hz.2
  show z ∈ (⊥ : Submodule K A)
  rw [Submodule.mem_bot]
  rw [← hY.2, hC.2]

lemma disjoint_of_le_right {U V W : Submodule K A} (hUW : Disjoint U W) (hVW : V ≤ W) :
    Disjoint U V := by
  rw [disjoint_iff_inf_le] at hUW ⊢
  intro z hz
  exact hUW ⟨hz.1, hVW hz.2⟩

lemma C2_sup_YX_le_C (e : A) (he : e * e = e) :
    C2 (K := K) e ⊔ YX (K := K) e ≤ C (K := K) e :=
  sup_le (C2_le_C e he) (YX_le_C e he)

lemma disjoint_S_C2YX (e : A) (he : e * e = e) :
    Disjoint (S (K := K) e) (C2 (K := K) e ⊔ YX (K := K) e) :=
  disjoint_of_le_right (disjoint_S_C e he) (C2_sup_YX_le_C e he)

lemma disjoint_X_C2YX (e : A) (he : e * e = e) :
    Disjoint (X (K := K) e) (C2 (K := K) e ⊔ YX (K := K) e) :=
  disjoint_of_le_right (disjoint_X_C e he) (C2_sup_YX_le_C e he)

lemma disjoint_Y_C2YX (e : A) (he : e * e = e) :
    Disjoint (Y (K := K) e) (C2 (K := K) e ⊔ YX (K := K) e) :=
  disjoint_of_le_right (disjoint_Y_C e he) (C2_sup_YX_le_C e he)

lemma disjoint_SX_Y (e : A) (he : e * e = e) :
    Disjoint (S (K := K) e ⊔ X (K := K) e) (Y (K := K) e) := by
  rw [disjoint_iff_inf_le]
  intro z hz
  obtain ⟨s, hs, x, hx, hsum⟩ := Submodule.mem_sup.mp hz.1
  have hy : z ∈ Y (K := K) e := hz.2
  have hpYz : pY (K := K) e z = z := pY_of_mem_Y he hy
  have hpY0 : pY (K := K) e z = 0 := by
    rw [← hsum, map_add, pY_eq_zero_of_mem_S he hs,
      pY_eq_zero_of_mem_X he hx, add_zero]
  show z ∈ (⊥ : Submodule K A)
  rw [Submodule.mem_bot]
  rw [← hpYz, hpY0]

lemma disjoint_sq3_M (e : A) (he : e * e = e) :
    Disjoint ((S (K := K) e ⊔ X (K := K) e) ⊔ Y (K := K) e)
      (C2 (K := K) e ⊔ YX (K := K) e) := by
  rw [disjoint_iff_inf_le]
  intro z hz
  obtain ⟨u, hu, y, hy, hsum1⟩ := Submodule.mem_sup.mp hz.1
  obtain ⟨s, hs, x, hx, hsum2⟩ := Submodule.mem_sup.mp hu
  have hMmem : z ∈ C (K := K) e := C2_sup_YX_le_C e he hz.2
  have hpCz : pC (K := K) e z = z := pC_of_mem_C he hMmem
  have hpC0 : pC (K := K) e z = 0 := by
    rw [← hsum1, map_add, ← hsum2, map_add, pC_eq_zero_of_mem_S he hs,
      pC_eq_zero_of_mem_X he hx, pC_eq_zero_of_mem_Y he hy, add_zero, zero_add]
  show z ∈ (⊥ : Submodule K A)
  rw [Submodule.mem_bot]
  rw [← hpCz, hpC0]

lemma finrank_sup_of_disjoint {U V : Submodule K A} [FiniteDimensional K A]
    (h : Disjoint U V) :
    Module.finrank K ↥(U ⊔ V) = Module.finrank K U + Module.finrank K V := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [h.eq_bot, finrank_bot, add_zero] at h1
  exact h1

lemma finrank_sqPeirce (e : A) (he : e * e = e) [FiniteDimensional K A] :
    Module.finrank K (sqPeirce (K := K) e) =
      Module.finrank K (S (K := K) e) + Module.finrank K (X (K := K) e) +
        Module.finrank K (Y (K := K) e) +
          Module.finrank K ↥(C2 (K := K) e ⊔ YX (K := K) e) := by
  change Module.finrank K ↥(((S (K := K) e ⊔ X (K := K) e) ⊔ Y (K := K) e) ⊔
    (C2 (K := K) e ⊔ YX (K := K) e)) = _
  rw [finrank_sup_of_disjoint (disjoint_sq3_M e he)]
  rw [finrank_sup_of_disjoint (disjoint_SX_Y e he)]
  rw [finrank_sup_of_disjoint (disjoint_S_X e he)]

theorem finrank_C2_sup_YX_add_two (e : A) (he : e * e = e) [FiniteDimensional K A]
    (hdim : Module.finrank K A = 7)
    (hsq : Module.finrank K (sqSubmodule (K := K) (A := A)) = 5) :
    Module.finrank K ↥(C2 (K := K) e ⊔ YX (K := K) e) + 2 =
      Module.finrank K (C (K := K) e) := by
  have hsq' : Module.finrank K (sqPeirce (K := K) e) = 5 := by
    rw [← sqSubmodule_eq_sqPeirce (K := K) (A := A) e he]
    exact hsq
  have hp := finrank_peirce (K := K) (A := A) e he
  rw [hdim] at hp
  have hsp := finrank_sqPeirce (K := K) (A := A) e he
  linarith

lemma finrank_annL_le (e : A) (he : e * e = e) [FiniteDimensional K A] :
    Module.finrank K (Zpd.AnnL K A) ≤
      Module.finrank K (X (K := K) e) + Module.finrank K (LC (K := K) e) := by
  have h1 : Module.finrank K (Zpd.AnnL K A) =
      Module.finrank K ↥(Xl (K := K) e ⊔ Cl (K := K) e) := by
    rw [annL_eq e he]
  have h2 : Module.finrank K ↥(Xl (K := K) e ⊔ Cl (K := K) e) ≤
      Module.finrank K (Xl (K := K) e) + Module.finrank K (Cl (K := K) e) :=
    Submodule.finrank_add_le_finrank_add_finrank _ _
  have h3 : Module.finrank K (Xl (K := K) e) ≤ Module.finrank K (X (K := K) e) :=
    Submodule.finrank_mono (Xl_le_X (K := K) e)
  have h4 : Module.finrank K (Cl (K := K) e) ≤ Module.finrank K (LC (K := K) e) :=
    Submodule.finrank_mono (Cl_le_LC (K := K) e)
  linarith

lemma finrank_annR_le (e : A) (he : e * e = e) [FiniteDimensional K A] :
    Module.finrank K (Zpd.AnnR K A) ≤
      Module.finrank K (Y (K := K) e) + Module.finrank K (RC (K := K) e) := by
  have h1 : Module.finrank K (Zpd.AnnR K A) =
      Module.finrank K ↥(Yr (K := K) e ⊔ Cr (K := K) e) := by
    rw [annR_eq e he]
  have h2 : Module.finrank K ↥(Yr (K := K) e ⊔ Cr (K := K) e) ≤
      Module.finrank K (Yr (K := K) e) + Module.finrank K (Cr (K := K) e) :=
    Submodule.finrank_add_le_finrank_add_finrank _ _
  have h3 : Module.finrank K (Yr (K := K) e) ≤ Module.finrank K (Y (K := K) e) :=
    Submodule.finrank_mono (Yr_le_Y (K := K) e)
  have h4 : Module.finrank K (Cr (K := K) e) ≤ Module.finrank K (RC (K := K) e) :=
    Submodule.finrank_mono (Cr_le_RC (K := K) e)
  linarith

end Dimensions

end ZpdPeirce
