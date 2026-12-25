import Research.Zpd.Dim7Exact
import Research.Zpd.Dim7Invariants

/-!
# Independence of the kernel slice from the choice of decomposition

This file formalises the decomposition-independence part of
`prop:independence` in `papers/zpd-affine-rank-dim7.tex`.

For a 7-dimensional associative algebra `A` with fixed basis (`Alg7 K`) we
define the left and right annihilators `annL A`, `annR A`, the predicate
`Decomp A` encoding a decomposition `A = X1 ⊕ X0 = Y1 ⊕ Y0` as in
Definition 1.1 of the paper, and the 3×3 kernel slice
`kernelSub A D bX bY` attached to a decomposition `D` and bases of `X1`, `Y1`.

The main result is `decomp_kernel_leftRightEquiv`: for any two decompositions
and any bases, the associated 3×3 kernel slices are left-right equivalent by
invertible matrices.  This proves that the left-right equivalence class of
the kernel slice, and hence its affine avoidance number, depends only on `A`
and not on the chosen decomposition or bases.
-/

open Matrix
open scoped Matrix BigOperators

namespace Zpd.Dim7.Indep
open Zpd.Dim7

variable {K : Type*} [Field K]

/-! ## Annihilators and decompositions -/

/-- The left annihilator `Ann_l(A) = {a ∈ A : aA = 0}`. -/
def annL (A : Alg7 K) : Submodule K (V7 K) where
  carrier := {x | ∀ y : V7 K, A.mul x y = 0}
  add_mem' := by
    intro x x' hx hx' y
    rw [A.mul_add_left, hx y, hx' y, add_zero]
  zero_mem' := by
    intro y
    exact A.mul_zero_left y
  smul_mem' := by
    intro a x hx y
    rw [A.mul_smul_left, hx y, smul_zero]

@[simp] lemma mem_annL {A : Alg7 K} {x : V7 K} :
    x ∈ annL A ↔ ∀ y : V7 K, A.mul x y = 0 := Iff.rfl

/-- The right annihilator `Ann_r(A) = {b ∈ A : Ab = 0}`. -/
def annR (A : Alg7 K) : Submodule K (V7 K) where
  carrier := {y | ∀ x : V7 K, A.mul x y = 0}
  add_mem' := by
    intro y y' hy hy' x
    rw [A.mul_add_right, hy x, hy' x, add_zero]
  zero_mem' := by
    intro x
    exact A.mul_zero_right x
  smul_mem' := by
    intro a y hy x
    rw [A.mul_smul_right, hy x, smul_zero]

@[simp] lemma mem_annR {A : Alg7 K} {y : V7 K} :
    y ∈ annR A ↔ ∀ x : V7 K, A.mul x y = 0 := Iff.rfl

lemma mul_sub_left (A : Alg7 K) (x x' y : V7 K) :
    A.mul (x - x') y = A.mul x y - A.mul x' y := by
  have h : x - x' = x + (-1 : K) • x' := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [h, A.mul_add_left, A.mul_smul_left, neg_one_smul]
  rw [sub_eq_add_neg]

lemma mul_sub_right (A : Alg7 K) (x y y' : V7 K) :
    A.mul x (y - y') = A.mul x y - A.mul x y' := by
  have h : y - y' = y + (-1 : K) • y' := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [h, A.mul_add_right, A.mul_smul_right, neg_one_smul]
  rw [sub_eq_add_neg]

/-- Multiplication on the left depends only on the class modulo `Ann_l`. -/
lemma mul_eq_of_sub_mem_annL {A : Alg7 K} {x x' : V7 K}
    (h : x - x' ∈ annL A) (y : V7 K) : A.mul x y = A.mul x' y := by
  have h0 : A.mul (x - x') y = 0 := h y
  rw [mul_sub_left] at h0
  exact sub_eq_zero.mp h0

/-- Multiplication on the right depends only on the class modulo `Ann_r`. -/
lemma mul_eq_of_sub_mem_annR {A : Alg7 K} {y y' : V7 K}
    (h : y - y' ∈ annR A) (x : V7 K) : A.mul x y = A.mul x y' := by
  have h0 : A.mul x (y - y') = 0 := h x
  rw [mul_sub_right] at h0
  exact sub_eq_zero.mp h0

/-- A decomposition `A = X1 ⊕ X0 = Y1 ⊕ Y0` with `X0 ≤ Ann_l`, `Y0 ≤ Ann_r`
and `dim X1 = dim Y1 = 3` (Definition 1.1 of the paper). -/
structure Decomp (A : Alg7 K) where
  X1 : Submodule K (V7 K)
  X0 : Submodule K (V7 K)
  Y1 : Submodule K (V7 K)
  Y0 : Submodule K (V7 K)
  hX : IsCompl X1 X0
  hY : IsCompl Y1 Y0
  hX0 : X0 ≤ annL A
  hY0 : Y0 ≤ annR A
  hX1 : Module.finrank K X1 = 3
  hY1 : Module.finrank K Y1 = 3

lemma finrank_V7 : Module.finrank K (V7 K) = 7 := by
  simp only [V7, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

lemma Decomp.finrank_X0 (A : Alg7 K) (D : Decomp A) :
    Module.finrank K D.X0 = 4 := by
  have h := Submodule.finrank_add_eq_of_isCompl D.hX
  rw [D.hX1, finrank_V7] at h
  exact Nat.add_left_cancel h

lemma Decomp.finrank_Y0 (A : Alg7 K) (D : Decomp A) :
    Module.finrank K D.Y0 = 4 := by
  have h := Submodule.finrank_add_eq_of_isCompl D.hY
  rw [D.hY1, finrank_V7] at h
  exact Nat.add_left_cancel h

/-- Every element of `A` decomposes as `x1 + x0` with `x1 ∈ X1`, `x0 ∈ X0`. -/
lemma Decomp.exists_add_eq (A : Alg7 K) (D : Decomp A) (v : V7 K) :
    ∃ x1 ∈ D.X1, ∃ x0 ∈ D.X0, x1 + x0 = v := by
  have hv : v ∈ D.X1 ⊔ D.X0 := by
    rw [D.hX.sup_eq_top]
    exact Submodule.mem_top
  simpa only [Submodule.mem_sup] using hv

lemma Decomp.exists_add_eq_Y (A : Alg7 K) (D : Decomp A) (v : V7 K) :
    ∃ y1 ∈ D.Y1, ∃ y0 ∈ D.Y0, y1 + y0 = v := by
  have hv : v ∈ D.Y1 ⊔ D.Y0 := by
    rw [D.hY.sup_eq_top]
    exact Submodule.mem_top
  simpa only [Submodule.mem_sup] using hv

/-! ## Abstract linear algebra: equivalences over a common quotient -/

/-- If two surjective linear maps from spaces of the same finite dimension to
a common space are given, there is a linear equivalence intertwining them. -/
lemma exists_linearEquiv_of_surjective_eq {V V' B : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    [AddCommGroup B] [Module K B] [FiniteDimensional K V]
    [FiniteDimensional K V'] [FiniteDimensional K B]
    (f : V →ₗ[K] B) (g : V' →ₗ[K] B)
    (hf : LinearMap.range f = ⊤) (hg : LinearMap.range g = ⊤)
    (hdim : Module.finrank K V = Module.finrank K V') :
    ∃ e : V ≃ₗ[K] V', ∀ v : V, g (e v) = f v := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective hf
  obtain ⟨t, ht⟩ := g.exists_rightInverse_of_surjective hg
  have hsf : ∀ b : B, f (s b) = b := by
    intro b
    have h := congrArg (fun m : B →ₗ[K] B => m b) hs
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  have hgt : ∀ b : B, g (t b) = b := by
    intro b
    have h := congrArg (fun m : B →ₗ[K] B => m b) ht
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  have hfr : Module.finrank K (LinearMap.range f) = Module.finrank K B := by
    rw [hf, finrank_top]
  have hgr : Module.finrank K (LinearMap.range g) = Module.finrank K B := by
    rw [hg, finrank_top]
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker g
  rw [hfr] at h1
  rw [hgr] at h2
  have hker : Module.finrank K (LinearMap.ker f) =
      Module.finrank K (LinearMap.ker g) := by
    apply Nat.add_left_cancel (n := Module.finrank K B)
    calc Module.finrank K B + Module.finrank K (LinearMap.ker f)
        = Module.finrank K V := h1
      _ = Module.finrank K V' := hdim
      _ = Module.finrank K B + Module.finrank K (LinearMap.ker g) := h2.symm
  let eK : LinearMap.ker f ≃ₗ[K] LinearMap.ker g :=
    LinearEquiv.ofFinrankEq _ _ hker
  let kf : V →ₗ[K] LinearMap.ker f :=
    LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - s.comp f) (by
      intro v
      rw [LinearMap.mem_ker]
      change f (v - s (f v)) = 0
      rw [map_sub, hsf (f v), sub_self])
  let eKsub : LinearMap.ker f →ₗ[K] V' :=
    (Submodule.subtype (LinearMap.ker g)).comp eK.toLinearMap
  let h : V →ₗ[K] V' := (t.comp f) + (eKsub.comp kf)
  have hgh : ∀ v : V, g (h v) = f v := by
    intro v
    dsimp only [h, LinearMap.add_apply, LinearMap.comp_apply, eKsub]
    change g (t (f v) + (eK (kf v) : V')) = f v
    rw [map_add, hgt (f v)]
    have hzero : g ((eK (kf v) : LinearMap.ker g) : V') = 0 :=
      LinearMap.mem_ker.mp (eK (kf v)).2
    rw [hzero, add_zero]
  have hzero : ∀ v : V, h v = 0 → v = 0 := by
    intro v hv
    have hfv : f v = 0 := by
      have h1 : g (h v) = f v := hgh v
      rw [hv, map_zero] at h1
      exact h1.symm
    have hkval : (kf v : V) = v := by
      change v - s (f v) = v
      rw [hfv, map_zero, sub_zero]
    have hek0 : (eK (kf v) : V') = 0 := by
      have h1 : h v = 0 := hv
      dsimp only [h, LinearMap.add_apply, LinearMap.comp_apply, eKsub] at h1
      change t (f v) + (eK (kf v) : V') = 0 at h1
      rw [hfv, map_zero, zero_add] at h1
      exact h1
    have hk0 : kf v = 0 := by
      apply eK.injective
      apply Subtype.ext
      rw [map_zero]
      exact hek0
    have hkv0 : (kf v : V) = 0 := by rw [hk0]; rfl
    rw [← hkval]
    exact hkv0
  have hinj : Function.Injective h := by
    intro v w hvw
    have hsub : h (v - w) = 0 := by
      rw [map_sub, hvw, sub_self]
    have hzero' : v - w = 0 := hzero (v - w) hsub
    exact sub_eq_zero.mp hzero'
  let e := h.linearEquivOfInjective hinj hdim
  refine ⟨e, ?_⟩
  intro v
  have hev : e v = h v := LinearMap.linearEquivOfInjective_apply hinj hdim v
  rw [hev]
  exact hgh v

/-! ## Quotient maps attached to the two factors -/

/-- Restriction of the quotient map `A → A/Ann_l(A)` to `X1`. -/
noncomputable def quotMapX (A : Alg7 K) (D : Decomp A) :
    D.X1 →ₗ[K] (V7 K ⧸ annL A) :=
  (Submodule.mkQ (annL A)).comp D.X1.subtype

/-- Restriction of the quotient map `A → A/Ann_r(A)` to `Y1`. -/
noncomputable def quotMapY (A : Alg7 K) (D : Decomp A) :
    D.Y1 →ₗ[K] (V7 K ⧸ annR A) :=
  (Submodule.mkQ (annR A)).comp D.Y1.subtype

lemma quotMapX_range (A : Alg7 K) (D : Decomp A) :
    LinearMap.range (quotMapX A D) = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro q
  obtain ⟨v, hv⟩ := Submodule.mkQ_surjective (annL A) q
  obtain ⟨x1, hx1, x0, hx0, hsum⟩ := D.exists_add_eq A v
  refine ⟨⟨x1, hx1⟩, ?_⟩
  change (annL A).mkQ x1 = q
  have hx0q : (annL A).mkQ x0 = 0 := by
    have hmem : x0 ∈ LinearMap.ker (Submodule.mkQ (annL A)) := by
      rw [Submodule.ker_mkQ]
      exact D.hX0 hx0
    exact LinearMap.mem_ker.mp hmem
  calc (annL A).mkQ x1
      = (annL A).mkQ x1 + 0 := by rw [add_zero]
    _ = (annL A).mkQ x1 + (annL A).mkQ x0 := by rw [hx0q]
    _ = (annL A).mkQ (x1 + x0) := by rw [map_add]
    _ = (annL A).mkQ v := by rw [hsum]
    _ = q := hv

lemma quotMapY_range (A : Alg7 K) (D : Decomp A) :
    LinearMap.range (quotMapY A D) = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro q
  obtain ⟨v, hv⟩ := Submodule.mkQ_surjective (annR A) q
  obtain ⟨y1, hy1, y0, hy0, hsum⟩ := D.exists_add_eq_Y A v
  refine ⟨⟨y1, hy1⟩, ?_⟩
  change (annR A).mkQ y1 = q
  have hy0q : (annR A).mkQ y0 = 0 := by
    have hmem : y0 ∈ LinearMap.ker (Submodule.mkQ (annR A)) := by
      rw [Submodule.ker_mkQ]
      exact D.hY0 hy0
    exact LinearMap.mem_ker.mp hmem
  calc (annR A).mkQ y1
      = (annR A).mkQ y1 + 0 := by rw [add_zero]
    _ = (annR A).mkQ y1 + (annR A).mkQ y0 := by rw [hy0q]
    _ = (annR A).mkQ (y1 + y0) := by rw [map_add]
    _ = (annR A).mkQ v := by rw [hsum]
    _ = q := hv

/-- Any two decompositions give an equivalence of their `X1`-spaces which is
compatible with the quotient by `Ann_l(A)`. -/
lemma exists_decomp_equiv_X (A : Alg7 K) (D D' : Decomp A) :
    ∃ e : D.X1 ≃ₗ[K] D'.X1, ∀ x : D.X1,
      (((e x : D'.X1) : V7 K) - (x : V7 K)) ∈ annL A := by
  obtain ⟨e, he⟩ := exists_linearEquiv_of_surjective_eq
    (quotMapX A D) (quotMapX A D') (quotMapX_range A D) (quotMapX_range A D')
    (by rw [D.hX1, D'.hX1])
  refine ⟨e, ?_⟩
  intro x
  have hq : (annL A).mkQ (((e x : D'.X1) : V7 K)) = (annL A).mkQ (x : V7 K) := by
    simpa only [quotMapX, LinearMap.comp_apply, Submodule.subtype_apply] using he x
  have hz : (annL A).mkQ (((e x : D'.X1) : V7 K) - (x : V7 K)) = 0 := by
    rw [map_sub, hq, sub_self]
  have hmem : (((e x : D'.X1) : V7 K) - (x : V7 K)) ∈
      LinearMap.ker (Submodule.mkQ (annL A)) := LinearMap.mem_ker.mpr hz
  rwa [Submodule.ker_mkQ] at hmem

/-- Any two decompositions give an equivalence of their `Y1`-spaces which is
compatible with the quotient by `Ann_r(A)`. -/
lemma exists_decomp_equiv_Y (A : Alg7 K) (D D' : Decomp A) :
    ∃ e : D.Y1 ≃ₗ[K] D'.Y1, ∀ y : D.Y1,
      (((e y : D'.Y1) : V7 K) - (y : V7 K)) ∈ annR A := by
  obtain ⟨e, he⟩ := exists_linearEquiv_of_surjective_eq
    (quotMapY A D) (quotMapY A D') (quotMapY_range A D) (quotMapY_range A D')
    (by rw [D.hY1, D'.hY1])
  refine ⟨e, ?_⟩
  intro y
  have hq : (annR A).mkQ (((e y : D'.Y1) : V7 K)) = (annR A).mkQ (y : V7 K) := by
    simpa only [quotMapY, LinearMap.comp_apply, Submodule.subtype_apply] using he y
  have hz : (annR A).mkQ (((e y : D'.Y1) : V7 K) - (y : V7 K)) = 0 := by
    rw [map_sub, hq, sub_self]
  have hmem : (((e y : D'.Y1) : V7 K) - (y : V7 K)) ∈
      LinearMap.ker (Submodule.mkQ (annR A)) := LinearMap.mem_ker.mpr hz
  rwa [Submodule.ker_mkQ] at hmem

/-- Compatible equivalences preserve multiplication of the two tensor factors. -/
lemma decomp_equiv_mul (A : Alg7 K) (D D' : Decomp A)
    (eX : D.X1 ≃ₗ[K] D'.X1) (eY : D.Y1 ≃ₗ[K] D'.Y1)
    (hX : ∀ x : D.X1, (((eX x : D'.X1) : V7 K) - (x : V7 K)) ∈ annL A)
    (hY : ∀ y : D.Y1, (((eY y : D'.Y1) : V7 K) - (y : V7 K)) ∈ annR A)
    (x : D.X1) (y : D.Y1) :
    A.mul ((eX x : D'.X1) : V7 K) ((eY y : D'.Y1) : V7 K) =
      A.mul (x : V7 K) (y : V7 K) := by
  rw [mul_eq_of_sub_mem_annL (hX x) ((eY y : D'.Y1) : V7 K)]
  exact mul_eq_of_sub_mem_annR (hY y) (x : V7 K)

/-! ## Bilinear expansion and the matrix kernel slice -/

lemma mul_sum_left (A : Alg7 K) {ι : Type*} (s : Finset ι) (f : ι → K)
    (x : ι → V7 K) (y : V7 K) :
    A.mul (∑ i ∈ s, f i • x i) y = ∑ i ∈ s, f i • A.mul (x i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact A.mul_zero_left y
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [A.mul_add_left, A.mul_smul_left, ih]

lemma mul_sum_right (A : Alg7 K) {ι : Type*} (s : Finset ι) (f : ι → K)
    (y : ι → V7 K) (x : V7 K) :
    A.mul x (∑ i ∈ s, f i • y i) = ∑ i ∈ s, f i • A.mul x (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact A.mul_zero_right x
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [A.mul_add_right, A.mul_smul_right, ih]

lemma mul_expand_fin3 (A : Alg7 K) (x y : Fin 3 → V7 K) (fx fy : Fin 3 → K) :
    A.mul (∑ a : Fin 3, fx a • x a) (∑ b : Fin 3, fy b • y b) =
      ∑ a : Fin 3, ∑ b : Fin 3, (fx a * fy b) • A.mul (x a) (y b) := by
  rw [mul_sum_left A Finset.univ fx x (∑ b : Fin 3, fy b • y b)]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_sum_right A Finset.univ fy y (x a)]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [smul_smul]

/-- The linear map from 3×3 coefficient matrices to `A` sending `M` to
`∑ M i j • (bX i * bY j)`.  Its kernel is the multiplication kernel slice
`K_β` in the chosen bases. -/
noncomputable def betaMat (A : Alg7 K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    Matrix (Fin 3) (Fin 3) K →ₗ[K] V7 K where
  toFun M := ∑ i : Fin 3, ∑ j : Fin 3,
    M i j • A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K)
  map_add' := by
    intro M N
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c M
    change (∑ i : Fin 3, ∑ j : Fin 3,
        (c * M i j) • A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K)) =
      c • (∑ i : Fin 3, ∑ j : Fin 3,
        M i j • A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K))
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]

@[simp] lemma betaMat_apply (A : Alg7 K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (M : Matrix (Fin 3) (Fin 3) K) :
    betaMat A D bX bY M = ∑ i : Fin 3, ∑ j : Fin 3,
      M i j • A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K) := rfl

/-- The 3×3 kernel slice `K_β` attached to a decomposition and chosen bases. -/
noncomputable def kernelSub (A : Alg7 K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    Submodule K (Matrix (Fin 3) (Fin 3) K) :=
  LinearMap.ker (betaMat A D bX bY)

@[simp] lemma mem_kernelSub (A : Alg7 K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (M : Matrix (Fin 3) (Fin 3) K) :
    M ∈ kernelSub A D bX bY ↔ betaMat A D bX bY M = 0 := Iff.rfl

lemma mat_mul_transpose_entry (P M Q : Matrix (Fin 3) (Fin 3) K) (a b : Fin 3) :
    (P * M * Qᵀ) a b =
      ∑ i : Fin 3, ∑ j : Fin 3, P a i * M i j * Q b j := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma sum_swap4 {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] {M : Type*} [AddCommMonoid M]
    (f : ι₁ → ι₂ → ι₃ → ι₄ → M) :
    (∑ a : ι₁, ∑ b : ι₂, ∑ i : ι₃, ∑ j : ι₄, f a b i j) =
      ∑ i : ι₃, ∑ j : ι₄, ∑ a : ι₁, ∑ b : ι₂, f a b i j := by
  calc
    (∑ a : ι₁, ∑ b : ι₂, ∑ i : ι₃, ∑ j : ι₄, f a b i j)
        = ∑ a : ι₁, ∑ i : ι₃, ∑ b : ι₂, ∑ j : ι₄, f a b i j := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
    _ = ∑ i : ι₃, ∑ a : ι₁, ∑ b : ι₂, ∑ j : ι₄, f a b i j := by
          rw [Finset.sum_comm]
    _ = ∑ i : ι₃, ∑ a : ι₁, ∑ j : ι₄, ∑ b : ι₂, f a b i j := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
    _ = ∑ i : ι₃, ∑ j : ι₄, ∑ a : ι₁, ∑ b : ι₂, f a b i j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]

lemma basis_coord_expand {M M' : Submodule K (V7 K)}
    (b : Module.Basis (Fin 3) K M) (b' : Module.Basis (Fin 3) K M')
    (e : M ≃ₗ[K] M') (i : Fin 3) :
    ((e (b i) : M') : V7 K) =
      ∑ a : Fin 3, (LinearMap.toMatrix b b' e.toLinearMap) a i •
        ((b' a : M') : V7 K) := by
  have h := congrArg (fun z : M' => (z : V7 K)) (b'.sum_repr (e (b i)))
  simpa only [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap,
      Submodule.coe_sum, Submodule.coe_smul_of_tower] using h.symm

/-- Changing the decomposition and the bases acts on the matrix kernel slice by
left multiplication by the matrix of `eX` and right multiplication by the
transpose of the matrix of `eY`. -/
lemma betaMat_change (A : Alg7 K) (D D' : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bX' : Module.Basis (Fin 3) K D'.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) (bY' : Module.Basis (Fin 3) K D'.Y1)
    (eX : D.X1 ≃ₗ[K] D'.X1) (eY : D.Y1 ≃ₗ[K] D'.Y1)
    (hX : ∀ x : D.X1, (((eX x : D'.X1) : V7 K) - (x : V7 K)) ∈ annL A)
    (hY : ∀ y : D.Y1, (((eY y : D'.Y1) : V7 K) - (y : V7 K)) ∈ annR A)
    (M : Matrix (Fin 3) (Fin 3) K) :
    betaMat A D' bX' bY'
      ((LinearMap.toMatrix bX bX' eX.toLinearMap) * M *
        (LinearMap.toMatrix bY bY' eY.toLinearMap)ᵀ) =
      betaMat A D bX bY M := by
  let P : Matrix (Fin 3) (Fin 3) K := LinearMap.toMatrix bX bX' eX.toLinearMap
  let Q : Matrix (Fin 3) (Fin 3) K := LinearMap.toMatrix bY bY' eY.toLinearMap
  have hxval : ∀ i : Fin 3,
      ((eX (bX i) : D'.X1) : V7 K) =
        ∑ a : Fin 3, P a i • ((bX' a : D'.X1) : V7 K) := by
    intro i
    exact basis_coord_expand bX bX' eX i
  have hyval : ∀ j : Fin 3,
      ((eY (bY j) : D'.Y1) : V7 K) =
        ∑ b : Fin 3, Q b j • ((bY' b : D'.Y1) : V7 K) := by
    intro j
    exact basis_coord_expand bY bY' eY j
  have hcoord : ∀ i j : Fin 3,
      A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          (P a i * Q b j) • A.mul ((bX' a : D'.X1) : V7 K) ((bY' b : D'.Y1) : V7 K) := by
    intro i j
    rw [← decomp_equiv_mul A D D' eX eY hX hY (bX i) (bY j)]
    rw [hxval i, hyval j]
    exact mul_expand_fin3 A
      (fun a : Fin 3 => ((bX' a : D'.X1) : V7 K))
      (fun b : Fin 3 => ((bY' b : D'.Y1) : V7 K))
      (fun a : Fin 3 => P a i) (fun b : Fin 3 => Q b j)
  change betaMat A D' bX' bY' (P * M * Qᵀ) = betaMat A D bX bY M
  rw [betaMat_apply, betaMat_apply]
  have hPMQ : ∀ a b : Fin 3,
      (P * M * Qᵀ) a b =
        ∑ i : Fin 3, ∑ j : Fin 3, P a i * M i j * Q b j :=
    fun a b => mat_mul_transpose_entry P M Q a b
  have hsmul : ∀ a b : Fin 3,
      (∑ i : Fin 3, ∑ j : Fin 3, P a i * M i j * Q b j) •
          A.mul ((bX' a : D'.X1) : V7 K) ((bY' b : D'.Y1) : V7 K) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (P a i * M i j * Q b j) •
            A.mul ((bX' a : D'.X1) : V7 K) ((bY' b : D'.Y1) : V7 K) := by
    intro a b
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_smul]
  simp only [hPMQ, hsmul]
  rw [sum_swap4 (fun a b i j =>
    (P a i * M i j * Q b j) •
      A.mul ((bX' a : D'.X1) : V7 K) ((bY' b : D'.Y1) : V7 K))]
  have hinner : ∀ i j : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3,
        (P a i * M i j * Q b j) •
          A.mul ((bX' a : D'.X1) : V7 K) ((bY' b : D'.Y1) : V7 K)) =
        M i j • (∑ a : Fin 3, ∑ b : Fin 3,
          (P a i * Q b j) •
            A.mul ((bX' a : D'.X1) : V7 K) ((bY' b : D'.Y1) : V7 K)) := by
    intro i j
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hscalar : P a i * M i j * Q b j = M i j * (P a i * Q b j) := by
      ring
    rw [hscalar, smul_smul]
  have htheta : ∀ i j : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3,
        (P a i * Q b j) •
          A.mul ((bX' a : D'.X1) : V7 K) ((bY' b : D'.Y1) : V7 K)) =
        A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K) := by
    intro i j
    exact (hcoord i j).symm
  simp only [hinner, htheta]

/-- **Independence of the kernel slice under decomposition and basis change.**
For any two decompositions of `A` and any bases of their `X1`,`Y1` spaces, the
associated 3×3 kernel slices are left-right equivalent by invertible matrices. -/
theorem decomp_kernel_leftRightEquiv (A : Alg7 K) (D D' : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (bX' : Module.Basis (Fin 3) K D'.X1) (bY' : Module.Basis (Fin 3) K D'.Y1) :
    ZpdDim7.LeftRightEquiv (K := K)
      (kernelSub A D' bX' bY') (kernelSub A D bX bY) := by
  obtain ⟨eX, hX⟩ := exists_decomp_equiv_X A D D'
  obtain ⟨eY, hY⟩ := exists_decomp_equiv_Y A D D'
  let P : Matrix (Fin 3) (Fin 3) K := LinearMap.toMatrix bX bX' eX.toLinearMap
  let Q : Matrix (Fin 3) (Fin 3) K := LinearMap.toMatrix bY bY' eY.toLinearMap
  have hPdet : P.det ≠ 0 := (LinearEquiv.isUnit_det eX bX bX').ne_zero
  have hQdet : Q.det ≠ 0 := (LinearEquiv.isUnit_det eY bY bY').ne_zero
  refine ⟨P, Qᵀ, hPdet, ?_, ?_⟩
  · rw [Matrix.det_transpose]
    exact hQdet
  · intro M
    change M ∈ kernelSub A D bX bY ↔
      (P * M * Qᵀ) ∈ kernelSub A D' bX' bY'
    rw [mem_kernelSub, mem_kernelSub]
    rw [betaMat_change A D D' bX bX' bY bY' eX eY hX hY M]

/-! ## Elementary properties of left-right equivalence -/

lemma lrMap_apply (P Q M : Matrix (Fin 3) (Fin 3) K) :
    ZpdDim7.lrMap P Q M = P * M * Q := rfl

lemma matrix_inv_det_ne_zero {Q : Matrix (Fin 3) (Fin 3) K} (hQ : Q.det ≠ 0) :
    Q⁻¹.det ≠ 0 := by
  intro hzero
  have hQunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  have h1 : (Q⁻¹ * Q).det = 1 := by
    rw [Matrix.nonsing_inv_mul Q hQunit, Matrix.det_one]
  rw [Matrix.det_mul, hzero, zero_mul] at h1
  exact zero_ne_one h1

lemma lrMap_inv_cancel_left (P Q X : Matrix (Fin 3) (Fin 3) K)
    (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) :
    ZpdDim7.lrMap P Q (P⁻¹ * X * Q⁻¹) = X := by
  rw [lrMap_apply]
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hQunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  simp only [Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul Q hQunit, Matrix.mul_one]
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hPunit, Matrix.one_mul]

lemma lrMap_inv_cancel_right (P Q X : Matrix (Fin 3) (Fin 3) K)
    (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) :
    ZpdDim7.lrMap P⁻¹ Q⁻¹ (P * X * Q) = X := by
  rw [lrMap_apply]
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hQunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv Q hQunit, Matrix.mul_one]
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hPunit, Matrix.one_mul]

/-- Left-right equivalence of submodules of `M₃(K)` is symmetric. -/
lemma leftRightEquiv_symm {Ksub Lsub : Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h : ZpdDim7.LeftRightEquiv (K := K) Ksub Lsub) :
    ZpdDim7.LeftRightEquiv (K := K) Lsub Ksub := by
  rcases h with ⟨P, Q, hP, hQ, hiff⟩
  refine ⟨P⁻¹, Q⁻¹, matrix_inv_det_ne_zero hP, matrix_inv_det_ne_zero hQ, ?_⟩
  intro X
  constructor
  · intro hX
    have hmem : ZpdDim7.lrMap P Q (P⁻¹ * X * Q⁻¹) ∈ Ksub := by
      rw [lrMap_inv_cancel_left P Q X hP hQ]
      exact hX
    have hmem2 : (P⁻¹ * X * Q⁻¹) ∈ Lsub := (hiff (P⁻¹ * X * Q⁻¹)).mpr hmem
    rw [lrMap_apply]
    exact hmem2
  · intro hX
    have hmem : ZpdDim7.lrMap P⁻¹ Q⁻¹ X ∈ Lsub := by
      simpa only [lrMap_apply] using hX
    have hk := (hiff (ZpdDim7.lrMap P⁻¹ Q⁻¹ X)).mp hmem
    have hcalc : ZpdDim7.lrMap P Q (ZpdDim7.lrMap P⁻¹ Q⁻¹ X) = X := by
      rw [lrMap_apply, lrMap_apply]
      exact lrMap_inv_cancel_left P Q X hP hQ
    rw [hcalc] at hk
    exact hk

/-- Left-right equivalence of submodules of `M₃(K)` is transitive. -/
lemma leftRightEquiv_trans {Ksub Lsub Nsub : Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h1 : ZpdDim7.LeftRightEquiv (K := K) Ksub Lsub)
    (h2 : ZpdDim7.LeftRightEquiv (K := K) Lsub Nsub) :
    ZpdDim7.LeftRightEquiv (K := K) Ksub Nsub := by
  rcases h1 with ⟨P1, Q1, hP1, hQ1, h1⟩
  rcases h2 with ⟨P2, Q2, hP2, hQ2, h2⟩
  refine ⟨P1 * P2, Q2 * Q1, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero hP1 hP2
  · rw [Matrix.det_mul]
    exact mul_ne_zero hQ2 hQ1
  · intro M
    rw [h2 M, h1 (ZpdDim7.lrMap P2 Q2 M)]
    have hcomp : ZpdDim7.lrMap P1 Q1 (ZpdDim7.lrMap P2 Q2 M) =
        ZpdDim7.lrMap (P1 * P2) (Q2 * Q1) M := by
      rw [lrMap_apply, lrMap_apply, lrMap_apply]
      simp only [Matrix.mul_assoc]
    rw [hcomp]

/-- The left-right equivalence class of the kernel slice does not depend on
the choice of decomposition or bases: it is equivalent to a fixed subspace `N`
for one choice iff it is equivalent to `N` for any other choice. -/
theorem kernelSub_normal_form_independent (A : Alg7 K) (D D' : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (bX' : Module.Basis (Fin 3) K D'.X1) (bY' : Module.Basis (Fin 3) K D'.Y1)
    (N : Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    ZpdDim7.LeftRightEquiv (K := K) N (kernelSub A D bX bY) ↔
      ZpdDim7.LeftRightEquiv (K := K) N (kernelSub A D' bX' bY') := by
  have hnew : ZpdDim7.LeftRightEquiv (K := K)
      (kernelSub A D' bX' bY') (kernelSub A D bX bY) :=
    decomp_kernel_leftRightEquiv A D D' bX bY bX' bY'
  have hold : ZpdDim7.LeftRightEquiv (K := K)
      (kernelSub A D bX bY) (kernelSub A D' bX' bY') :=
    leftRightEquiv_symm hnew
  constructor
  · intro h
    exact leftRightEquiv_trans h hold
  · intro h
    exact leftRightEquiv_trans h hnew

/-! ## The square `A²`, the dimension of the kernel slice, and annihilator cases -/

/-- The square `A²` spanned by all products in the algebra `A`. -/
def A2 (A : Alg7 K) : Submodule K (V7 K) :=
  Submodule.span K (Set.range (fun p : V7 K × V7 K => A.mul p.1 p.2))

lemma mul_mem_A2 (A : Alg7 K) (x y : V7 K) : A.mul x y ∈ A2 A :=
  Submodule.subset_span ⟨(x, y), rfl⟩

lemma basis_repr_expand {M : Submodule K (V7 K)}
    (b : Module.Basis (Fin 3) K M) (x : M) :
    (x : V7 K) = ∑ i : Fin 3, (b.repr x) i • ((b i : M) : V7 K) := by
  have h := congrArg (fun z : M => (z : V7 K)) (b.sum_repr x)
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h.symm

/-- Every product in `A` lies in the range of the multiplication map restricted
to `X1 ⊗ Y1`; hence the range of `betaMat` is `A²`. -/
lemma mul_mem_range_betaMat (A : Alg7 K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (x y : V7 K) :
    A.mul x y ∈ LinearMap.range (betaMat A D bX bY) := by
  obtain ⟨x1, hx1, x0, hx0, hxsum⟩ := D.exists_add_eq A x
  obtain ⟨y1, hy1, y0, hy0, hysum⟩ := D.exists_add_eq_Y A y
  have hx0' : (x1 + x0) - x1 ∈ annL A := by
    simpa only [add_sub_cancel_left] using D.hX0 hx0
  have hy0' : (y1 + y0) - y1 ∈ annR A := by
    simpa only [add_sub_cancel_left] using D.hY0 hy0
  have hxy : A.mul x y = A.mul x1 y1 := by
    rw [← hxsum, ← hysum]
    rw [mul_eq_of_sub_mem_annL hx0' (y1 + y0)]
    exact mul_eq_of_sub_mem_annR hy0' x1
  have hxval : x1 = ∑ i : Fin 3, (bX.repr ⟨x1, hx1⟩) i • ((bX i : D.X1) : V7 K) :=
    basis_repr_expand bX ⟨x1, hx1⟩
  have hyval : y1 = ∑ j : Fin 3, (bY.repr ⟨y1, hy1⟩) j • ((bY j : D.Y1) : V7 K) :=
    basis_repr_expand bY ⟨y1, hy1⟩
  refine ⟨Matrix.of fun i j =>
    (bX.repr ⟨x1, hx1⟩) i * (bY.repr ⟨y1, hy1⟩) j, ?_⟩
  rw [hxy]
  have hprod : A.mul x1 y1 =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ((bX.repr ⟨x1, hx1⟩) i * (bY.repr ⟨y1, hy1⟩) j) •
          A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K) := by
    conv_lhs => rw [hxval, hyval]
    exact mul_expand_fin3 A
      (fun i : Fin 3 => ((bX i : D.X1) : V7 K))
      (fun j : Fin 3 => ((bY j : D.Y1) : V7 K))
      (fun i : Fin 3 => (bX.repr ⟨x1, hx1⟩) i)
      (fun j : Fin 3 => (bY.repr ⟨y1, hy1⟩) j)
  rw [hprod]
  rw [betaMat_apply]
  simp only [Matrix.of_apply]

lemma A2_eq_range_betaMat (A : Alg7 K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    A2 A = LinearMap.range (betaMat A D bX bY) := by
  apply le_antisymm
  · rw [A2, Submodule.span_le]
    rintro z ⟨⟨x, y⟩, rfl⟩
    exact mul_mem_range_betaMat A D bX bY x y
  · intro z hz
    rcases hz with ⟨M, rfl⟩
    rw [betaMat_apply]
    refine Submodule.sum_mem _ ?_
    intro i _
    refine Submodule.sum_mem _ ?_
    intro j _
    exact Submodule.smul_mem _ _ (mul_mem_A2 A _ _)

/-- If `dim A² = 5`, every kernel slice attached to a decomposition has
dimension `4`. -/
lemma finrank_kernelSub (A : Alg7 K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (hA2 : Module.finrank K (A2 A) = 5) :
    Module.finrank K (kernelSub A D bX bY) = 4 := by
  have h := LinearMap.finrank_range_add_finrank_ker (betaMat A D bX bY)
  rw [← A2_eq_range_betaMat A D bX bY] at h
  have hM3 : Module.finrank K (Matrix (Fin 3) (Fin 3) K) = 9 := by
    rw [Module.finrank_matrix, Module.finrank_self]
    norm_num
  rw [hM3, hA2] at h
  have h9 : (9 : ℕ) = 5 + 4 := by norm_num
  rw [h9] at h
  exact Nat.add_left_cancel h

/-- The `X1`-part meets the left annihilator in the expected codimension. -/
lemma Decomp.finrank_X1_inter_annL_add (A : Alg7 K) (D : Decomp A) :
    Module.finrank K (D.X1 ⊓ annL A : Submodule K (V7 K)) + 4 = Module.finrank K (annL A) := by
  have hsup : D.X1 ⊔ annL A = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨x1, hx1, x0, hx0, hsum⟩ := D.exists_add_eq A x
    exact Submodule.mem_sup.mpr ⟨x1, hx1, x0, D.hX0 hx0, hsum⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq D.X1 (annL A)
  rw [hsup, finrank_top, D.hX1, finrank_V7] at hdim
  have hstep : (3 : ℕ) + (4 + Module.finrank K (D.X1 ⊓ annL A : Submodule K (V7 K))) =
      3 + Module.finrank K (annL A) := by
    calc (3 : ℕ) + (4 + Module.finrank K (D.X1 ⊓ annL A : Submodule K (V7 K)))
        = (3 + 4) + Module.finrank K (D.X1 ⊓ annL A : Submodule K (V7 K)) := by
          rw [Nat.add_assoc]
      _ = 7 + Module.finrank K (D.X1 ⊓ annL A : Submodule K (V7 K)) := rfl
      _ = 3 + Module.finrank K (annL A) := hdim
  have hcancel := Nat.add_left_cancel hstep
  exact add_comm 4 _ ▸ hcancel

/-- The `Y1`-part meets the right annihilator in the expected codimension. -/
lemma Decomp.finrank_Y1_inter_annR_add (A : Alg7 K) (D : Decomp A) :
    Module.finrank K (D.Y1 ⊓ annR A : Submodule K (V7 K)) + 4 = Module.finrank K (annR A) := by
  have hsup : D.Y1 ⊔ annR A = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨y1, hy1, y0, hy0, hsum⟩ := D.exists_add_eq_Y A x
    exact Submodule.mem_sup.mpr ⟨y1, hy1, y0, D.hY0 hy0, hsum⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq D.Y1 (annR A)
  rw [hsup, finrank_top, D.hY1, finrank_V7] at hdim
  have hstep : (3 : ℕ) + (4 + Module.finrank K (D.Y1 ⊓ annR A : Submodule K (V7 K))) =
      3 + Module.finrank K (annR A) := by
    calc (3 : ℕ) + (4 + Module.finrank K (D.Y1 ⊓ annR A : Submodule K (V7 K)))
        = (3 + 4) + Module.finrank K (D.Y1 ⊓ annR A : Submodule K (V7 K)) := by
          rw [Nat.add_assoc]
      _ = 7 + Module.finrank K (D.Y1 ⊓ annR A : Submodule K (V7 K)) := rfl
      _ = 3 + Module.finrank K (annR A) := hdim
  have hcancel := Nat.add_left_cancel hstep
  exact add_comm 4 _ ▸ hcancel

lemma Decomp.finrank_X1_inter_annL_of_finrank_five (A : Alg7 K) (D : Decomp A)
    (hL : Module.finrank K (annL A) = 5) :
    Module.finrank K (D.X1 ⊓ annL A : Submodule K (V7 K)) = 1 := by
  have hp := D.finrank_X1_inter_annL_add A
  rw [hL] at hp
  rw [show (5 : ℕ) = 1 + 4 by norm_num] at hp
  exact Nat.add_right_cancel hp

lemma Decomp.finrank_Y1_inter_annR_of_finrank_five (A : Alg7 K) (D : Decomp A)
    (hR : Module.finrank K (annR A) = 5) :
    Module.finrank K (D.Y1 ⊓ annR A : Submodule K (V7 K)) = 1 := by
  have hp := D.finrank_Y1_inter_annR_add A
  rw [hR] at hp
  rw [show (5 : ℕ) = 1 + 4 by norm_num] at hp
  exact Nat.add_right_cancel hp

/-- In the forced case `dim Ann_l = 4`, the decomposition subspace `X0`
must coincide with `Ann_l`. -/
lemma Decomp.X0_eq_annL_of_finrank (A : Alg7 K) (D : Decomp A)
    (hL : Module.finrank K (annL A) = 4) : D.X0 = annL A := by
  apply Submodule.eq_of_le_of_finrank_eq D.hX0
  rw [D.finrank_X0, hL]

/-- In the forced case `dim Ann_r = 4`, the decomposition subspace `Y0`
must coincide with `Ann_r`. -/
lemma Decomp.Y0_eq_annR_of_finrank (A : Alg7 K) (D : Decomp A)
    (hR : Module.finrank K (annR A) = 4) : D.Y0 = annR A := by
  apply Submodule.eq_of_le_of_finrank_eq D.hY0
  rw [D.finrank_Y0, hR]

/-- Conditional form of `prop:independence` for the exact invariant `mA`:
any left-right invariance theorem for `mA` turns the decomposition-change
equivalence of kernel slices into equality of the affine avoidance numbers. -/
theorem mA_kernelSub_eq_of_leftRightInvariant (A : Alg7 K) (D D' : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (bX' : Module.Basis (Fin 3) K D'.X1) (bY' : Module.Basis (Fin 3) K D'.Y1)
    (hmA : ∀ (Ksub Lsub : Submodule K (Matrix (Fin 3) (Fin 3) K)),
      ZpdDim7.LeftRightEquiv (K := K) Ksub Lsub →
        ZpdDim7Exact.mA Ksub = ZpdDim7Exact.mA Lsub) :
    ZpdDim7Exact.mA (kernelSub A D bX bY) =
      ZpdDim7Exact.mA (kernelSub A D' bX' bY') := by
  exact (hmA (kernelSub A D' bX' bY') (kernelSub A D bX bY)
    (decomp_kernel_leftRightEquiv A D D' bX bY bX' bY')).symm

end Zpd.Dim7.Indep
