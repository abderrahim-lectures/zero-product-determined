import Research.Zpd.Dim7Opposite
import Research.Zpd.Dim7Exact
import Research.Zpd.Dim7Invariants

/-!
# Foundational layer for the structure-constant model `Alg7`

This module provides the basic algebra-theoretic vocabulary on the
structure-constant model `Zpd.Dim7.Alg7 K` used by the paper
*Affine Rank Avoidance in Seven-Dimensional Algebras with dim A² = 5*:

* products and powers of subspaces (`mulSub`, `powSub`, `A2`, `A3`, `A4`);
* left and right annihilators (`AnnL`, `AnnR`, `Ann`);
* nilpotence of the algebra (`IsNilpotentAlg`);
* algebra isomorphisms between `Alg7` models (`IsIso`) and transport of the
  above notions;
* the decomposition class of Definition 1.1 (`InDecompClass`) and its
  equivalent description by the annihilator dimensions;
* the opposite algebra `Alg7.op`;
* the intrinsic tensor-rank affine avoidance number `mAlg` and its invariance
  under algebra isomorphisms.

All statements are over an arbitrary field `K`.
-/

open scoped BigOperators
open scoped TensorProduct

namespace Zpd.Dim7.Layer

variable {K : Type*} [Field K]

/-! ## Products of subspaces -/

/-- Product `U * W` of two subspaces of `A`, defined as the span of the
products `u * w` with `u ∈ U`, `w ∈ W`. -/
def mulSub (A : Alg7 K) (U W : Submodule K (V7 K)) : Submodule K (V7 K) :=
  Submodule.map₂ A.mulBilin U W

lemma mul_mem_mulSub (A : Alg7 K) {U W : Submodule K (V7 K)} {u w : V7 K}
    (hu : u ∈ U) (hw : w ∈ W) : A.mul u w ∈ mulSub A U W :=
  Submodule.apply_mem_map₂ A.mulBilin hu hw

lemma mulSub_le_iff (A : Alg7 K) {U W Z : Submodule K (V7 K)} :
    mulSub A U W ≤ Z ↔ ∀ u ∈ U, ∀ w ∈ W, A.mul u w ∈ Z :=
  Submodule.map₂_le

lemma mulSub_mono (A : Alg7 K) {U U' W W' : Submodule K (V7 K)}
    (hU : U ≤ U') (hW : W ≤ W') : mulSub A U W ≤ mulSub A U' W' :=
  Submodule.map₂_le_map₂ hU hW

lemma mulSub_mono_left (A : Alg7 K) {U U' : Submodule K (V7 K)}
    (W : Submodule K (V7 K)) (h : U ≤ U') :
    mulSub A U W ≤ mulSub A U' W :=
  Submodule.map₂_le_map₂_left h

lemma mulSub_mono_right (A : Alg7 K) (U : Submodule K (V7 K))
    {W W' : Submodule K (V7 K)} (h : W ≤ W') :
    mulSub A U W ≤ mulSub A U W' :=
  Submodule.map₂_le_map₂_right h

lemma mulSub_sup_left (A : Alg7 K) (U U' W : Submodule K (V7 K)) :
    mulSub A (U ⊔ U') W = mulSub A U W ⊔ mulSub A U' W :=
  Submodule.map₂_sup_left A.mulBilin U U' W

lemma mulSub_sup_right (A : Alg7 K) (U W W' : Submodule K (V7 K)) :
    mulSub A U (W ⊔ W') = mulSub A U W ⊔ mulSub A U W' :=
  Submodule.map₂_sup_right A.mulBilin U W W'

lemma mulSub_eq_span (A : Alg7 K) (U W : Submodule K (V7 K)) :
    mulSub A U W = Submodule.span K
      (Set.image2 (fun u w => A.mul u w) (U : Set (V7 K)) (W : Set (V7 K))) :=
  Submodule.map₂_eq_span_image2 A.mulBilin U W

lemma mulSub_top_top (A : Alg7 K) : mulSub A ⊤ ⊤ = mulSub A ⊤ ⊤ := rfl

/-! ## Powers of the algebra -/

/-- `powSub A k` is the span of all products of `k + 1` elements of `A`, so
`powSub A 0 = ⊤`, `powSub A 1 = A²`, `powSub A 2 = A³`, and so on. -/
def powSub (A : Alg7 K) : ℕ → Submodule K (V7 K)
  | 0 => ⊤
  | n + 1 => mulSub A (powSub A n) ⊤

@[simp] lemma powSub_zero (A : Alg7 K) : powSub A 0 = ⊤ := rfl

lemma powSub_succ (A : Alg7 K) (n : ℕ) :
    powSub A (n + 1) = mulSub A (powSub A n) ⊤ := rfl

/-- The square `A²` of `A`. -/
def A2 (A : Alg7 K) : Submodule K (V7 K) := powSub A 1

/-- The cube `A³` of `A`. -/
def A3 (A : Alg7 K) : Submodule K (V7 K) := powSub A 2

/-- The fourth power `A⁴` of `A`. -/
def A4 (A : Alg7 K) : Submodule K (V7 K) := powSub A 3

lemma A2_eq_mulSub_top_top (A : Alg7 K) : A2 A = mulSub A ⊤ ⊤ := rfl

lemma A3_eq_mulSub_A2 (A : Alg7 K) : A3 A = mulSub A (A2 A) ⊤ := rfl

lemma A4_eq_mulSub_A3 (A : Alg7 K) : A4 A = mulSub A (A3 A) ⊤ := rfl

lemma mul_mem_A2 (A : Alg7 K) (x y : V7 K) : A.mul x y ∈ A2 A :=
  mul_mem_mulSub A (Submodule.mem_top) (Submodule.mem_top)

lemma A2_le_iff (A : Alg7 K) {Z : Submodule K (V7 K)} :
    A2 A ≤ Z ↔ ∀ x y : V7 K, A.mul x y ∈ Z := by
  rw [A2_eq_mulSub_top_top, mulSub_le_iff]
  simp only [Submodule.mem_top, forall_const]

/-- `mulSub` is associative, inherited from associativity of multiplication. -/
lemma mulSub_assoc (A : Alg7 K) (U W Z : Submodule K (V7 K)) :
    mulSub A (mulSub A U W) Z = mulSub A U (mulSub A W Z) := by
  apply le_antisymm
  · rw [mulSub_le_iff]
    intro m hm z hz
    rw [mulSub_eq_span] at hm
    refine Submodule.span_induction (p := fun m _ => A.mul m z ∈ mulSub A U (mulSub A W Z))
      ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨u, hu, w, hw, rfl⟩
      rw [A.mul_assoc]
      exact mul_mem_mulSub A hu (mul_mem_mulSub A hw hz)
    · rw [A.mul_zero_left]
      exact Submodule.zero_mem _
    · intro x y hx hy hx' hy'
      rw [A.mul_add_left]
      exact Submodule.add_mem _ hx' hy'
    · intro c x hx hx'
      rw [A.mul_smul_left]
      exact Submodule.smul_mem _ c hx'
  · rw [mulSub_le_iff]
    intro u hu n hn
    rw [mulSub_eq_span] at hn
    refine Submodule.span_induction (p := fun n _ => A.mul u n ∈ mulSub A (mulSub A U W) Z)
      ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨w, hw, z, hz, rfl⟩
      rw [← A.mul_assoc]
      exact mul_mem_mulSub A (mul_mem_mulSub A hu hw) hz
    · rw [A.mul_zero_right]
      exact Submodule.zero_mem _
    · intro x y hx hy hx' hy'
      rw [A.mul_add_right]
      exact Submodule.add_mem _ hx' hy'
    · intro c x hx hx'
      rw [A.mul_smul_right]
      exact Submodule.smul_mem _ c hx'

lemma powSub_mul (A : Alg7 K) (m n : ℕ) :
    mulSub A (powSub A m) (powSub A n) = powSub A (m + n + 1) := by
  induction n with
  | zero =>
      simp only [powSub_zero, Nat.add_zero]
      rfl
  | succ n ih =>
      calc mulSub A (powSub A m) (powSub A (n + 1))
          = mulSub A (powSub A m) (mulSub A (powSub A n) ⊤) := rfl
        _ = mulSub A (mulSub A (powSub A m) (powSub A n)) ⊤ := by
              rw [mulSub_assoc]
        _ = mulSub A (powSub A (m + n + 1)) ⊤ := by rw [ih]
        _ = powSub A (m + n + 1 + 1) := rfl
        _ = powSub A (m + (n + 1) + 1) := by
              congr 1

/-! ## The annihilators -/

/-- Left annihilator `Ann_l(A) = {x : x * y = 0 for all y}`. -/
def AnnL (A : Alg7 K) : Submodule K (V7 K) where
  carrier := {x | ∀ y : V7 K, A.mul x y = 0}
  zero_mem' := by intro y; exact A.mul_zero_left y
  add_mem' := by
    intro x x' hx hx' y
    rw [A.mul_add_left, hx y, hx' y, add_zero]
  smul_mem' := by
    intro c x hx y
    rw [A.mul_smul_left, hx y, smul_zero]

/-- Right annihilator `Ann_r(A) = {y : x * y = 0 for all x}`. -/
def AnnR (A : Alg7 K) : Submodule K (V7 K) where
  carrier := {y | ∀ x : V7 K, A.mul x y = 0}
  zero_mem' := by intro x; exact A.mul_zero_right x
  add_mem' := by
    intro y y' hy hy' x
    rw [A.mul_add_right, hy x, hy' x, add_zero]
  smul_mem' := by
    intro c y hy x
    rw [A.mul_smul_right, hy x, smul_zero]

/-- Two-sided annihilator `Ann(A) = Ann_l(A) ∩ Ann_r(A)`. -/
def Ann (A : Alg7 K) : Submodule K (V7 K) := AnnL A ⊓ AnnR A

@[simp] lemma mem_AnnL (A : Alg7 K) {x : V7 K} :
    x ∈ AnnL A ↔ ∀ y : V7 K, A.mul x y = 0 := Iff.rfl

@[simp] lemma mem_AnnR (A : Alg7 K) {y : V7 K} :
    y ∈ AnnR A ↔ ∀ x : V7 K, A.mul x y = 0 := Iff.rfl

@[simp] lemma mem_Ann (A : Alg7 K) {x : V7 K} :
    x ∈ Ann A ↔ (∀ y : V7 K, A.mul x y = 0) ∧ (∀ y : V7 K, A.mul y x = 0) := by
  rw [Ann, Submodule.mem_inf, mem_AnnL, mem_AnnR]

/-- The standard basis vectors sum back to any vector. -/
lemma sum_smul_bvec (x : V7 K) :
    (∑ i : Fin 7, x i • bvec (K := K) i) = x := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, bvec, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]

/-- Right linearity expansion of a product in the standard basis. -/
lemma mul_eq_sum_bvec_right (A : Alg7 K) (x y : V7 K) :
    A.mul x y = ∑ j : Fin 7, y j • A.mul x (bvec (K := K) j) := by
  conv_lhs => rw [← sum_smul_bvec (K := K) y]
  change A.mulBilin x (∑ j : Fin 7, y j • bvec (K := K) j) =
    ∑ j : Fin 7, y j • A.mulBilin x (bvec (K := K) j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]

/-- Left linearity expansion of a product in the standard basis. -/
lemma mul_eq_sum_bvec_left (A : Alg7 K) (x y : V7 K) :
    A.mul x y = ∑ i : Fin 7, x i • A.mul (bvec (K := K) i) y := by
  conv_lhs => rw [← sum_smul_bvec (K := K) x]
  change (A.mulBilin.flip y) (∑ i : Fin 7, x i • bvec (K := K) i) =
    ∑ i : Fin 7, x i • A.mul (bvec (K := K) i) y
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, LinearMap.flip_apply]
  rfl

/-- To test membership in `AnnL` it suffices to test against the standard
basis. -/
lemma mem_AnnL_iff_basis (A : Alg7 K) (x : V7 K) :
    x ∈ AnnL A ↔ ∀ j : Fin 7, A.mul x (bvec (K := K) j) = 0 := by
  constructor
  · intro hx j
    exact (mem_AnnL A).mp hx (bvec (K := K) j)
  · intro h
    rw [mem_AnnL A]
    intro y
    rw [mul_eq_sum_bvec_right]
    apply Finset.sum_eq_zero
    intro j _
    rw [h j, smul_zero]

/-- To test membership in `AnnR` it suffices to test against the standard
basis. -/
lemma mem_AnnR_iff_basis (A : Alg7 K) (y : V7 K) :
    y ∈ AnnR A ↔ ∀ i : Fin 7, A.mul (bvec (K := K) i) y = 0 := by
  constructor
  · intro hy i
    exact (mem_AnnR A).mp hy (bvec (K := K) i)
  · intro h
    rw [mem_AnnR A]
    intro x
    rw [mul_eq_sum_bvec_left]
    apply Finset.sum_eq_zero
    intro i _
    rw [h i, smul_zero]

/-- A subspace contained in the left annihilator annihilates every subspace
on the left. -/
lemma mulSub_eq_bot_of_le_annL (A : Alg7 K) {U W : Submodule K (V7 K)}
    (h : U ≤ AnnL A) : mulSub A U W = ⊥ := by
  apply le_antisymm _ bot_le
  rw [mulSub_le_iff]
  intro u hu w _
  rw [Submodule.mem_bot]
  exact (mem_AnnL A).mp (h hu) w

/-- A subspace contained in the right annihilator annihilates every subspace
on the right. -/
lemma mulSub_eq_bot_of_le_annR (A : Alg7 K) {U W : Submodule K (V7 K)}
    (h : W ≤ AnnR A) : mulSub A U W = ⊥ := by
  apply le_antisymm _ bot_le
  rw [mulSub_le_iff]
  intro u _ w hw
  rw [Submodule.mem_bot]
  exact (mem_AnnR A).mp (h hw) u

/-! ## Monotonicity of the powers -/

lemma powSub_succ_le (A : Alg7 K) (n : ℕ) :
    powSub A (n + 1) ≤ powSub A n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
      simpa only [powSub_succ] using mulSub_mono_left A ⊤ ih

lemma powSub_antitone (A : Alg7 K) : Antitone (powSub A) :=
  antitone_nat_of_succ_le (powSub_succ_le A)

lemma powSub_le_of_le (A : Alg7 K) {m n : ℕ} (h : m ≤ n) :
    powSub A n ≤ powSub A m :=
  powSub_antitone A h

lemma A3_le_A2 (A : Alg7 K) : A3 A ≤ A2 A := powSub_succ_le A 1

lemma A4_le_A3 (A : Alg7 K) : A4 A ≤ A3 A := powSub_succ_le A 2

/-! ## Nilpotence -/

/-- The algebra `A` is nilpotent when some power subspace vanishes. -/
def IsNilpotentAlg (A : Alg7 K) : Prop := ∃ n : ℕ, powSub A n = ⊥

lemma isNilpotentAlg_iff (A : Alg7 K) :
    IsNilpotentAlg A ↔ ∃ n : ℕ, powSub A n = ⊥ := Iff.rfl

lemma IsNilpotentAlg.powSub_eq_bot {A : Alg7 K} (_h : IsNilpotentAlg A)
    {n m : ℕ} (hn : powSub A n = ⊥) (hnm : n ≤ m) : powSub A m = ⊥ :=
  eq_bot_iff.mpr ((powSub_le_of_le A hnm).trans (le_of_eq hn))

lemma IsNilpotentAlg.powSub_eq_bot_of_exists {A : Alg7 K}
    (h : IsNilpotentAlg A) {n : ℕ} (hn : ∃ k ≤ n, powSub A k = ⊥) :
    powSub A n = ⊥ := by
  rcases hn with ⟨k, hk, hkbot⟩
  exact h.powSub_eq_bot hkbot hk

lemma IsNilpotentAlg.of_powSub_eq_bot {A : Alg7 K} {n : ℕ}
    (h : powSub A n = ⊥) : IsNilpotentAlg A := ⟨n, h⟩

lemma powSub_eq_top_zero (A : Alg7 K) : powSub A 0 = ⊤ := rfl

/-! ## Isomorphisms of `Alg7` models -/

/-- An isomorphism between two `Alg7` models is a linear equivalence of the
underlying vector spaces preserving multiplication. -/
def IsIso (A B : Alg7 K) : Prop :=
  ∃ e : V7 K ≃ₗ[K] V7 K, ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)

lemma isIso_refl (A : Alg7 K) : IsIso A A :=
  ⟨LinearEquiv.refl K (V7 K), fun _ _ => rfl⟩

lemma IsIso.symm {A B : Alg7 K} (h : IsIso A B) : IsIso B A := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, ?_⟩
  intro x y
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

lemma IsIso.trans {A B C : Alg7 K} (h1 : IsIso A B) (h2 : IsIso B C) :
    IsIso A C := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  refine ⟨e1.trans e2, ?_⟩
  intro x y
  change e2 (e1 (A.mul x y)) = C.mul (e2 (e1 x)) (e2 (e1 y))
  rw [he1, he2]

/-- A linear equivalence preserving products maps the product `U * W` of two
subspaces onto the product of the image subspaces. -/
lemma mulSub_map_equiv {A B : Alg7 K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y))
    (U W : Submodule K (V7 K)) :
    (mulSub A U W).map e.toLinearMap =
      mulSub B (U.map e.toLinearMap) (W.map e.toLinearMap) := by
  calc (mulSub A U W).map e.toLinearMap
      = Submodule.map₂ (A.mulBilin.compr₂ e.toLinearMap) U W :=
          Submodule.map_map₂ e.toLinearMap A.mulBilin U W
    _ = Submodule.map₂ (B.mulBilin.compl₁₂ e.toLinearMap e.toLinearMap) U W := by
          congr 1
          apply LinearMap.ext
          intro x
          apply LinearMap.ext
          intro y
          exact he x y
    _ = mulSub B (U.map e.toLinearMap) (W.map e.toLinearMap) :=
          (Submodule.map₂_map_map B.mulBilin e.toLinearMap e.toLinearMap U W).symm

lemma powSub_map_equiv {A B : Alg7 K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) (n : ℕ) :
    (powSub A n).map e.toLinearMap = powSub B n := by
  induction n with
  | zero =>
      rw [powSub_zero, powSub_zero, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr e.surjective
  | succ n ih =>
      rw [powSub_succ, powSub_succ, mulSub_map_equiv e he (powSub A n) ⊤, ih,
        Submodule.map_top]
      rw [LinearMap.range_eq_top.mpr e.surjective]

lemma finrank_powSub_iso {A B : Alg7 K} (h : IsIso A B) (n : ℕ) :
    Module.finrank K (powSub A n) = Module.finrank K (powSub B n) := by
  rcases h with ⟨e, he⟩
  have hm := powSub_map_equiv e he n
  rw [← hm]
  exact (LinearEquiv.finrank_map_eq e (powSub A n)).symm

lemma finrank_A2_iso {A B : Alg7 K} (h : IsIso A B) :
    Module.finrank K (A2 A) = Module.finrank K (A2 B) :=
  finrank_powSub_iso h 1

lemma map_AnnL_equiv {A B : Alg7 K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) :
    (AnnL A).map e.toLinearMap = AnnL B := by
  ext y
  constructor
  · intro hy
    rw [Submodule.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [mem_AnnL] at hx
    change ∀ z : V7 K, B.mul (e x) z = 0
    intro z
    have hz : z = e (e.symm z) := (e.apply_symm_apply z).symm
    rw [hz, ← he x (e.symm z), hx (e.symm z)]
    exact map_zero e
  · intro hy
    rw [mem_AnnL] at hy
    rw [Submodule.mem_map]
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change ∀ w : V7 K, A.mul (e.symm y) w = 0
    intro w
    apply e.injective
    rw [map_zero]
    calc e (A.mul (e.symm y) w) = B.mul (e (e.symm y)) (e w) := he _ _
      _ = B.mul y (e w) := by rw [e.apply_symm_apply]
      _ = 0 := hy (e w)

lemma map_AnnR_equiv {A B : Alg7 K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) :
    (AnnR A).map e.toLinearMap = AnnR B := by
  ext y
  constructor
  · intro hy
    rw [Submodule.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [mem_AnnR] at hx
    change ∀ z : V7 K, B.mul z (e x) = 0
    intro z
    have hz : z = e (e.symm z) := (e.apply_symm_apply z).symm
    rw [hz, ← he (e.symm z) x, hx (e.symm z)]
    exact map_zero e
  · intro hy
    rw [mem_AnnR] at hy
    rw [Submodule.mem_map]
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change ∀ w : V7 K, A.mul w (e.symm y) = 0
    intro w
    apply e.injective
    rw [map_zero]
    calc e (A.mul w (e.symm y)) = B.mul (e w) (e (e.symm y)) := he _ _
      _ = B.mul (e w) y := by rw [e.apply_symm_apply]
      _ = 0 := hy (e w)

lemma finrank_AnnL_iso {A B : Alg7 K} (h : IsIso A B) :
    Module.finrank K (AnnL A) = Module.finrank K (AnnL B) := by
  rcases h with ⟨e, he⟩
  rw [← map_AnnL_equiv e he]
  exact (LinearEquiv.finrank_map_eq e (AnnL A)).symm

lemma finrank_AnnR_iso {A B : Alg7 K} (h : IsIso A B) :
    Module.finrank K (AnnR A) = Module.finrank K (AnnR B) := by
  rcases h with ⟨e, he⟩
  rw [← map_AnnR_equiv e he]
  exact (LinearEquiv.finrank_map_eq e (AnnR A)).symm

lemma isNilpotentAlg_of_iso {A B : Alg7 K} (h : IsIso A B)
    (hA : IsNilpotentAlg A) : IsNilpotentAlg B := by
  rcases hA with ⟨n, hn⟩
  rcases h with ⟨e, he⟩
  refine ⟨n, ?_⟩
  have hm := powSub_map_equiv e he n
  rw [hn, Submodule.map_bot] at hm
  exact hm.symm

lemma isNilpotentAlg_iff_of_iso {A B : Alg7 K} (h : IsIso A B) :
    IsNilpotentAlg A ↔ IsNilpotentAlg B :=
  ⟨isNilpotentAlg_of_iso h, isNilpotentAlg_of_iso h.symm⟩

/-! ## The decomposition class of Definition 1.1 -/

/-- `A` lies in the decomposition class when `dim A² = 5` and there are
complementary decompositions `A = X₁ ⊕ X₀ = Y₁ ⊕ Y₀` with `X₀ ≤ Ann_l(A)`,
`Y₀ ≤ Ann_r(A)` and `dim X₁ = dim Y₁ = 3`. -/
def InDecompClass (A : Alg7 K) : Prop :=
  Module.finrank K (A2 A) = 5 ∧
  ∃ X1 X0 Y1 Y0 : Submodule K (V7 K),
    IsCompl X1 X0 ∧ IsCompl Y1 Y0 ∧
    X0 ≤ AnnL A ∧ Y0 ≤ AnnR A ∧
    Module.finrank K X1 = 3 ∧ Module.finrank K Y1 = 3

lemma finrank_V7 : Module.finrank K (V7 K) = 7 :=
  Module.finrank_fin_fun K

/-- If `A = X₁ ⊕ X₀` with `X₀ ≤ Ann_l(A)` and `A = Y₁ ⊕ Y₀` with
`Y₀ ≤ Ann_r(A)`, then `A² = X₁ Y₁`. -/
lemma A2_eq_mulSub_of_isCompl (A : Alg7 K) {X1 X0 Y1 Y0 : Submodule K (V7 K)}
    (hX : IsCompl X1 X0) (hY : IsCompl Y1 Y0)
    (hX0 : X0 ≤ AnnL A) (hY0 : Y0 ≤ AnnR A) :
    A2 A = mulSub A X1 Y1 := by
  have hXsup : X1 ⊔ X0 = ⊤ := hX.sup_eq_top
  have hYsup : Y1 ⊔ Y0 = ⊤ := hY.sup_eq_top
  rw [A2_eq_mulSub_top_top]
  nth_rewrite 1 [← hXsup]
  rw [← hYsup]
  simp only [mulSub_sup_left, mulSub_sup_right]
  have h1 : mulSub A X1 Y0 = ⊥ := mulSub_eq_bot_of_le_annR A hY0
  have h2 : mulSub A X0 Y1 = ⊥ := mulSub_eq_bot_of_le_annL A hX0
  have h3 : mulSub A X0 Y0 = ⊥ := mulSub_eq_bot_of_le_annL A hX0
  rw [h1, h2, h3]
  simp only [sup_bot_eq]

/-- If `X₁` is a complement of a three-dimensional subspace, the complementary
subspace has dimension four in `V7`. -/
lemma finrank_compl_eq_four {X1 X0 : Submodule K (V7 K)}
    (h : IsCompl X1 X0) (hX1 : Module.finrank K X1 = 3) :
    Module.finrank K X0 = 4 := by
  have hsum := Submodule.finrank_add_eq_of_isCompl h
  rw [hX1, finrank_V7] at hsum
  have h43 : (3 : ℕ) + 4 = 7 := rfl
  exact Nat.add_left_cancel (hsum.trans h43.symm)

/-- Any subspace of dimension at least `k` contains a `k`-dimensional
subspace. -/
lemma exists_submodule_finrank_eq_of_le {U : Submodule K (V7 K)} {k : ℕ}
    (hk : k ≤ Module.finrank K U) :
    ∃ W : Submodule K (V7 K), W ≤ U ∧ Module.finrank K W = k := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := K) (M := U) hk
  refine ⟨Submodule.span K (Set.range fun i : Fin k => ((f i : U) : V7 K)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact (f i).2
  · have hf' : LinearIndependent K (fun i : Fin k => ((f i : U) : V7 K)) :=
      hf.map' U.subtype (by
        rw [LinearMap.ker_eq_bot]
        exact fun x y hxy => Subtype.ext hxy)
    rw [finrank_span_eq_card hf']
    exact Fintype.card_fin k

/-- Dimension-three form of `finrank_compl_eq_four`, with the complement on the
other side. -/
lemma finrank_eq_three_of_isCompl {X0 X1 : Submodule K (V7 K)}
    (h : IsCompl X0 X1) (hX0 : Module.finrank K X0 = 4) :
    Module.finrank K X1 = 3 := by
  have hsum := Submodule.finrank_add_eq_of_isCompl h
  rw [hX0, finrank_V7] at hsum
  have h43 : (4 : ℕ) + 3 = 7 := rfl
  exact Nat.add_left_cancel (hsum.trans h43.symm)

/-- Definition 1.1 is equivalent, under `dim A² = 5`, to the two annihilator
dimensions being at least four. -/
theorem inDecompClass_iff (A : Alg7 K) :
    InDecompClass A ↔
      Module.finrank K (A2 A) = 5 ∧
      4 ≤ Module.finrank K (AnnL A) ∧
      4 ≤ Module.finrank K (AnnR A) := by
  constructor
  · rintro ⟨hA2, X1, X0, Y1, Y0, hX, hY, hX0, hY0, hX1, hY1⟩
    refine ⟨hA2, ?_, ?_⟩
    · have hdim : Module.finrank K X0 = 4 := finrank_compl_eq_four hX hX1
      calc 4 = Module.finrank K X0 := hdim.symm
        _ ≤ Module.finrank K (AnnL A) := Submodule.finrank_mono hX0
    · have hdim : Module.finrank K Y0 = 4 := finrank_compl_eq_four hY hY1
      calc 4 = Module.finrank K Y0 := hdim.symm
        _ ≤ Module.finrank K (AnnR A) := Submodule.finrank_mono hY0
  · rintro ⟨hA2, hL, hR⟩
    refine ⟨hA2, ?_⟩
    obtain ⟨X0, hX0sub, hX0dim⟩ := exists_submodule_finrank_eq_of_le hL
    obtain ⟨Y0, hY0sub, hY0dim⟩ := exists_submodule_finrank_eq_of_le hR
    obtain ⟨X1, hXcompl⟩ := Submodule.exists_isCompl X0
    obtain ⟨Y1, hYcompl⟩ := Submodule.exists_isCompl Y0
    have hX1dim : Module.finrank K X1 = 3 :=
      finrank_eq_three_of_isCompl hXcompl hX0dim
    have hY1dim : Module.finrank K Y1 = 3 :=
      finrank_eq_three_of_isCompl hYcompl hY0dim
    exact ⟨X1, X0, Y1, Y0, hXcompl.symm, hYcompl.symm, hX0sub, hY0sub,
      hX1dim, hY1dim⟩

lemma InDecompClass.finrank_A2 {A : Alg7 K} (h : InDecompClass A) :
    Module.finrank K (A2 A) = 5 := h.1

lemma InDecompClass.finrank_AnnL_ge {A : Alg7 K} (h : InDecompClass A) :
    4 ≤ Module.finrank K (AnnL A) := ((inDecompClass_iff A).mp h).2.1

lemma InDecompClass.finrank_AnnR_ge {A : Alg7 K} (h : InDecompClass A) :
    4 ≤ Module.finrank K (AnnR A) := ((inDecompClass_iff A).mp h).2.2

/-- A decomposition witnessing membership in the decomposition class, with the
complement dimensions and the product identity exposed. -/
lemma InDecompClass.exists_decomp {A : Alg7 K} (h : InDecompClass A) :
    ∃ X1 X0 Y1 Y0 : Submodule K (V7 K),
      IsCompl X1 X0 ∧ IsCompl Y1 Y0 ∧
      X0 ≤ AnnL A ∧ Y0 ≤ AnnR A ∧
      Module.finrank K X1 = 3 ∧ Module.finrank K Y1 = 3 ∧
      Module.finrank K X0 = 4 ∧ Module.finrank K Y0 = 4 ∧
      A2 A = mulSub A X1 Y1 := by
  rcases h with ⟨hA2, X1, X0, Y1, Y0, hX, hY, hX0, hY0, hX1, hY1⟩
  exact ⟨X1, X0, Y1, Y0, hX, hY, hX0, hY0, hX1, hY1,
    finrank_compl_eq_four hX hX1, finrank_compl_eq_four hY hY1,
    A2_eq_mulSub_of_isCompl A hX hY hX0 hY0⟩

lemma isCompl_map_equiv (e : V7 K ≃ₗ[K] V7 K) {U W : Submodule K (V7 K)}
    (h : IsCompl U W) :
    IsCompl (U.map e.toLinearMap) (W.map e.toLinearMap) := by
  constructor
  · rw [disjoint_iff_inf_le]
    calc (U.map e.toLinearMap) ⊓ (W.map e.toLinearMap)
        = (U ⊓ W).map e.toLinearMap :=
            (Submodule.map_inf e.toLinearMap e.injective).symm
      _ ≤ (⊥ : Submodule K (V7 K)).map e.toLinearMap :=
            Submodule.map_mono (le_of_eq h.inf_eq_bot)
      _ = ⊥ := Submodule.map_bot _
  · rw [codisjoint_iff]
    calc (U.map e.toLinearMap) ⊔ (W.map e.toLinearMap)
        = (U ⊔ W).map e.toLinearMap :=
            (Submodule.map_sup U W e.toLinearMap).symm
      _ = (⊤ : Submodule K (V7 K)).map e.toLinearMap := by rw [h.sup_eq_top]
      _ = ⊤ := by
            rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

lemma InDecompClass.of_iso {A B : Alg7 K} (h : IsIso A B)
    (hA : InDecompClass A) : InDecompClass B := by
  rcases hA with ⟨hA2, X1, X0, Y1, Y0, hX, hY, hX0, hY0, hX1, hY1⟩
  rcases h with ⟨e, he⟩
  have hB2 : Module.finrank K (A2 B) = 5 := by
    rw [← finrank_A2_iso ⟨e, he⟩, hA2]
  have hmap : ∀ U : Submodule K (V7 K),
      Module.finrank K (U.map e.toLinearMap) = Module.finrank K U :=
    fun U => LinearEquiv.finrank_map_eq e U
  have hX' : IsCompl (X1.map e.toLinearMap) (X0.map e.toLinearMap) :=
    isCompl_map_equiv e hX
  have hY' : IsCompl (Y1.map e.toLinearMap) (Y0.map e.toLinearMap) :=
    isCompl_map_equiv e hY
  have hX0' : X0.map e.toLinearMap ≤ AnnL B := by
    rw [← map_AnnL_equiv e he]
    exact Submodule.map_mono hX0
  have hY0' : Y0.map e.toLinearMap ≤ AnnR B := by
    rw [← map_AnnR_equiv e he]
    exact Submodule.map_mono hY0
  refine ⟨hB2, X1.map e.toLinearMap, X0.map e.toLinearMap,
    Y1.map e.toLinearMap, Y0.map e.toLinearMap, hX', hY', hX0', hY0', ?_, ?_⟩
  · rw [hmap, hX1]
  · rw [hmap, hY1]

lemma inDecompClass_iff_of_iso {A B : Alg7 K} (h : IsIso A B) :
    InDecompClass A ↔ InDecompClass B :=
  ⟨InDecompClass.of_iso h, InDecompClass.of_iso h.symm⟩

/-! ## The opposite algebra -/

/-- The opposite algebra of an `Alg7` model: the structure constants are
transposed in the first two indices. -/
def _root_.Zpd.Dim7.Alg7.op (A : Alg7 K) : Alg7 K where
  n := fun i j l => A.n j i l
  assoc_n := by
    intro i j k l
    have h := A.assoc_n k j i l
    exact h.symm

@[simp] lemma Alg7.op_n (A : Alg7 K) (i j l : Fin 7) :
    A.op.n i j l = A.n j i l := rfl

lemma Alg7.op_mul (A : Alg7 K) (x y : V7 K) :
    A.op.mul x y = A.mul y x := by
  ext l
  simp only [Alg7.mul_apply, Alg7.c, Alg7.op_n]
  rw [Finset.sum_comm (f := fun i j => x i * y j * (A.n j i l : K))]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp] lemma Alg7.op_op (A : Alg7 K) : A.op.op = A := by
  cases A with
  | mk n h => rfl

lemma mulSub_op (A : Alg7 K) (U W : Submodule K (V7 K)) :
    mulSub A.op U W = mulSub A W U := by
  apply le_antisymm
  · rw [mulSub_le_iff]
    intro u hu w hw
    rw [Alg7.op_mul]
    exact mul_mem_mulSub A hw hu
  · rw [mulSub_le_iff]
    intro w hw u hu
    rw [← Alg7.op_mul]
    exact mul_mem_mulSub A.op hu hw

lemma powSub_op (A : Alg7 K) (n : ℕ) : powSub A.op n = powSub A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [powSub_succ, powSub_succ, ih, mulSub_op]
      have h := powSub_mul A 0 n
      simp only [powSub_zero, Nat.zero_add] at h
      exact h

lemma A2_op (A : Alg7 K) : A2 A.op = A2 A := powSub_op A 1

lemma AnnL_op (A : Alg7 K) : AnnL A.op = AnnR A := by
  ext x
  simp only [mem_AnnL, mem_AnnR, Alg7.op_mul]

lemma AnnR_op (A : Alg7 K) : AnnR A.op = AnnL A := by
  ext x
  simp only [mem_AnnL, mem_AnnR, Alg7.op_mul]

lemma isNilpotentAlg_op (A : Alg7 K) :
    IsNilpotentAlg A.op ↔ IsNilpotentAlg A := by
  simp only [isNilpotentAlg_iff, powSub_op]

lemma InDecompClass.op {A : Alg7 K} (h : InDecompClass A) :
    InDecompClass A.op := by
  rcases h with ⟨hA2, X1, X0, Y1, Y0, hX, hY, hX0, hY0, hX1, hY1⟩
  refine ⟨?_, Y1, Y0, X1, X0, hY, hX, ?_, ?_, hY1, hX1⟩
  · rw [A2_op]
    exact hA2
  · rwa [AnnL_op]
  · rwa [AnnR_op]

lemma inDecompClass_op_iff (A : Alg7 K) :
    InDecompClass A.op ↔ InDecompClass A :=
  ⟨fun h => by
    have h2 : InDecompClass A.op.op := h.op
    rwa [Alg7.op_op] at h2, InDecompClass.op⟩

lemma IsIso.op {A B : Alg7 K} (h : IsIso A B) : IsIso A.op B.op := by
  rcases h with ⟨e, he⟩
  refine ⟨e, ?_⟩
  intro x y
  rw [Alg7.op_mul, Alg7.op_mul]
  exact he y x

/-! ## The intrinsic tensor-rank affine avoidance number -/

/-- The underlying vector space of `A`, as a type synonym so that the
multiplication of `A` can be registered as a typeclass instance. -/
def Carrier (A : Alg7 K) : Type _ := V7 K

instance instAddCommGroupCarrier (A : Alg7 K) : AddCommGroup (Carrier A) :=
  inferInstanceAs (AddCommGroup (V7 K))

instance instModuleCarrier (A : Alg7 K) : Module K (Carrier A) :=
  inferInstanceAs (Module K (V7 K))

instance instMulCarrier (A : Alg7 K) : Mul (Carrier A) := ⟨A.mul⟩

noncomputable instance instNonUnitalNonAssocRingCarrier (A : Alg7 K) :
    NonUnitalNonAssocRing (Carrier A) where
  left_distrib := by
    intro x y z
    change A.mul x (y + z) = A.mul x y + A.mul x z
    exact A.mul_add_right x y z
  right_distrib := by
    intro x y z
    change A.mul (x + y) z = A.mul x z + A.mul y z
    exact A.mul_add_left x y z
  zero_mul := by
    intro y
    change A.mul 0 y = 0
    exact A.mul_zero_left y
  mul_zero := by
    intro x
    change A.mul x 0 = 0
    exact A.mul_zero_right x

noncomputable instance instIsScalarTowerCarrier (A : Alg7 K) :
    IsScalarTower K (Carrier A) (Carrier A) where
  smul_assoc := by
    intro c x y
    change A.mul (c • x) y = c • A.mul x y
    exact A.mul_smul_left c x y

noncomputable instance instSMulCommClassCarrier (A : Alg7 K) :
    SMulCommClass K (Carrier A) (Carrier A) where
  smul_comm := by
    intro c x y
    change c • A.mul x y = A.mul x (c • y)
    exact (A.mul_smul_right c x y).symm

/-- The intrinsic affine rank-avoidance number `m(A)` of the `Alg7` model: the
`Zpd.mAvoid` invariant of the tensor square `A ⊗_K A` with respect to the
multiplication map. -/
noncomputable def mAlg (A : Alg7 K) : ℕ :=
  Zpd.mAvoid (K := K) (A := Carrier A) A.mulBilin

/-- Algebra isomorphisms preserve `mAlg`. -/
theorem mAlg_iso {A B : Alg7 K} (h : IsIso A B) : mAlg A = mAlg B := by
  rcases h with ⟨e, he⟩
  refine @Zpd.mAvoid_algEquiv K (Carrier A) _ _ _
    (instIsScalarTowerCarrier A) (instSMulCommClassCarrier A)
    (Carrier B) _ _ (instIsScalarTowerCarrier B) (instSMulCommClassCarrier B)
    A.mulBilin B.mulBilin e ?_
  intro a b
  exact (he a b).symm

/-- `Zpd.AnnL` of the transported carrier is the `AnnL` of this layer. -/
lemma zpdAnnL_carrier (A : Alg7 K) :
    Zpd.AnnL K (Carrier A) = AnnL A := by
  ext x
  constructor
  · intro hx y
    exact hx y
  · intro hx y
    exact hx y

/-- `Zpd.AnnR` of the transported carrier is the `AnnR` of this layer. -/
lemma zpdAnnR_carrier (A : Alg7 K) :
    Zpd.AnnR K (Carrier A) = AnnR A := by
  ext x
  constructor
  · intro hx y
    exact hx y
  · intro hx y
    exact hx y

/-! ## Basis-vector computations -/

/-- The structure constants are the coordinates of the products of the
standard basis vectors. -/
lemma mul_bvec_apply (A : Alg7 K) (i j l : Fin 7) :
    A.mul (bvec (K := K) i) (bvec (K := K) j) l = A.c i j l := by
  simp only [Alg7.mul_apply, bvec, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, one_mul]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, one_mul]
    · intro b _ hb
      simp only [hb, ite_false, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro a _ ha
    rw [if_neg ha]
    simp only [zero_mul, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The product of two vectors expanded in the standard basis. -/
lemma mul_eq_sum_bvec_sum (A : Alg7 K) (x y : V7 K) :
    A.mul x y =
      ∑ i : Fin 7, ∑ j : Fin 7,
        (x i * y j) • A.mul (bvec (K := K) i) (bvec (K := K) j) := by
  rw [mul_eq_sum_bvec_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_eq_sum_bvec_right, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]

/-- `A²` is spanned by the products of the standard basis vectors. -/
lemma A2_eq_span_bvec_products (A : Alg7 K) :
    A2 A = Submodule.span K (Set.range fun p : Fin 7 × Fin 7 =>
      A.mul (bvec (K := K) p.1) (bvec (K := K) p.2)) := by
  apply le_antisymm
  · rw [A2_le_iff]
    intro x y
    rw [mul_eq_sum_bvec_sum]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact mul_mem_A2 A (bvec (K := K) p.1) (bvec (K := K) p.2)

/-- A subspace of `K⁷` is everything iff it contains all standard basis
vectors. -/
lemma eq_top_iff_forall_bvec_mem (W : Submodule K (V7 K)) :
    W = ⊤ ↔ ∀ i : Fin 7, bvec (K := K) i ∈ W := by
  constructor
  · intro h i
    rw [h]
    exact Submodule.mem_top
  · intro h
    rw [Submodule.eq_top_iff']
    intro x
    rw [← sum_smul_bvec (K := K) x]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (x i) (h i))

lemma A2_eq_bot_iff (A : Alg7 K) :
    A2 A = ⊥ ↔ ∀ x y : V7 K, A.mul x y = 0 := by
  constructor
  · intro h x y
    have hx := mul_mem_A2 A x y
    rw [h] at hx
    exact (Submodule.mem_bot K).mp hx
  · intro h
    apply le_antisymm _ bot_le
    rw [A2_le_iff]
    intro x y
    rw [Submodule.mem_bot]
    exact h x y

/-! ## The restricted multiplication map on `X₁ ⊗ Y₁` -/

/-- The multiplication map `X₁ ⊗ Y₁ → A`, `x ⊗ y ↦ x y`, for two subspaces
`X₁, Y₁` of `A`. -/
noncomputable def mulRestrict (A : Alg7 K) (X1 Y1 : Submodule K (V7 K)) :
    TensorProduct K X1 Y1 →ₗ[K] V7 K :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun x y => A.mul (x : V7 K) (y : V7 K))
    (fun x x' y => A.mul_add_left (x : V7 K) (x' : V7 K) (y : V7 K))
    (fun c x y => A.mul_smul_left c (x : V7 K) (y : V7 K))
    (fun x y y' => A.mul_add_right (x : V7 K) (y : V7 K) (y' : V7 K))
    (fun c x y => A.mul_smul_right c (x : V7 K) (y : V7 K)))

lemma mulRestrict_tmul (A : Alg7 K) {X1 Y1 : Submodule K (V7 K)}
    (x : X1) (y : Y1) :
    mulRestrict A X1 Y1 (x ⊗ₜ[K] y) = A.mul (x : V7 K) (y : V7 K) := rfl

lemma range_mulRestrict (A : Alg7 K) (X1 Y1 : Submodule K (V7 K)) :
    LinearMap.range (mulRestrict A X1 Y1) = mulSub A X1 Y1 := by
  apply le_antisymm
  · rintro z ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul x y => exact mul_mem_mulSub A x.2 y.2
    | add t s ht hs =>
        rw [map_add]
        exact Submodule.add_mem _ ht hs
  · rw [mulSub_eq_span, Submodule.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    refine ⟨⟨x, hx⟩ ⊗ₜ[K] ⟨y, hy⟩, ?_⟩
    rw [mulRestrict_tmul]

/-- The kernel of the restricted multiplication map `X₁ ⊗ Y₁ → A`. -/
noncomputable def betaKernel (A : Alg7 K) (X1 Y1 : Submodule K (V7 K)) :
    Submodule K (TensorProduct K X1 Y1) :=
  LinearMap.ker (mulRestrict A X1 Y1)

/-- When `dim X₁ = dim Y₁ = 3` and `dim X₁ Y₁ = 5`, the kernel of the
restricted multiplication map has dimension `9 - 5 = 4`. -/
lemma finrank_betaKernel_eq_four (A : Alg7 K) {X1 Y1 : Submodule K (V7 K)}
    (hX1 : Module.finrank K X1 = 3) (hY1 : Module.finrank K Y1 = 3)
    (hA2 : Module.finrank K (mulSub A X1 Y1) = 5) :
    Module.finrank K (betaKernel A X1 Y1) = 4 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (K := K)
    (V := TensorProduct K X1 Y1) (V₂ := V7 K) (mulRestrict A X1 Y1)
  rw [range_mulRestrict, hA2, Module.finrank_tensorProduct, hX1, hY1] at hrn
  have h54 : (5 : ℕ) + 4 = 9 := rfl
  have h9 : (3 : ℕ) * 3 = 9 := rfl
  rw [h9] at hrn
  exact Nat.add_left_cancel (hrn.trans h54.symm)

/-- For a decomposition in the decomposition class with `dim A² = 5`, the
kernel of `X₁ ⊗ Y₁ → A` has dimension four. -/
lemma InDecompClass.finrank_betaKernel {A : Alg7 K} (h : InDecompClass A)
    {X1 X0 Y1 Y0 : Submodule K (V7 K)}
    (hX : IsCompl X1 X0) (hY : IsCompl Y1 Y0)
    (hX0 : X0 ≤ AnnL A) (hY0 : Y0 ≤ AnnR A)
    (hX1 : Module.finrank K X1 = 3) (hY1 : Module.finrank K Y1 = 3) :
    Module.finrank K (betaKernel A X1 Y1) = 4 := by
  apply finrank_betaKernel_eq_four A hX1 hY1
  rw [← A2_eq_mulSub_of_isCompl A hX hY hX0 hY0]
  exact h.finrank_A2
