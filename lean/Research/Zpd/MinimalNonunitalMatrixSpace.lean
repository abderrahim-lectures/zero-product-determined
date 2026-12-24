import Mathlib
import Research.Zpd.NonunitalPart7


/-!
# The two-step bound for algebras with `A^3 = 0` (item 8, `thm:two-step`)

This file develops the vector-space splitting argument of
`thm:two-step` in `papers/zpd-minimal-nonunital.tex`.

For an associative finite-dimensional `K`-algebra `A` with `A^3 = 0`
(and `K` a field), we choose a complement `W` of `P = A^2`.
Multiplication induces a surjection `β : W ⊗ W → P`; let `S = ker β`.
We prove

* `ker m_A = pr^{-1}(S)` where `pr = π_W ⊗ π_W : A ⊗ A → W ⊗ W`,
* `R_n(A) = pr^{-1}(R_n^W(S))`,
* hence `n0(A) = min {n ≥ 1 | R_n^W(S) = S}`,
* and, conditionally on the matrix-space upper bound (`MatrixSpaceUpper`,
  the content of item 7), `dim A ≥ k + k(k+1)/2 - 1` whenever `n0(A) ≥ k ≥ 2`.

The equality case `A_k = CounterAlgebra K k` is proved unconditionally:
`n0(A_k) = k` and `dim_K A_k = k + k(k+1)/2 - 1`.
-/

open scoped TensorProduct
open LinearMap BigOperators
open Research.Zpd
open ZpdPapers

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 1000000

namespace ZpdPapers
namespace TwoStep

variable {K : Type*} [Field K]

/-! ## The square submodule `A²` and its annihilator property -/

section SquareSubmodule

variable {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The submodule `A²` spanned by all products `x * y`. -/
noncomputable def sqSubmodule : Submodule K A :=
  Submodule.span K (Set.range fun p : A × A => p.1 * p.2)

lemma mul_mem_sqSubmodule (x y : A) : x * y ∈ sqSubmodule (K := K) (A := A) :=
  Submodule.subset_span ⟨(x, y), rfl⟩

/-- If `A³ = 0`, then `A²` annihilates `A` on the right. -/
lemma sqSubmodule_mul_right_eq_zero
    (hA3 : ∀ x y z : A, x * y * z = 0)
    {p : A} (hp : p ∈ sqSubmodule (K := K) (A := A)) (a : A) : p * a = 0 := by
  refine Submodule.span_induction
    (p := fun x _ => x * a = 0) ?_ ?_ ?_ ?_ hp
  · rintro x ⟨⟨y, z⟩, rfl⟩
    exact hA3 y z a
  · simp only [zero_mul]
  · intro x y _ _ hx hy
    rw [add_mul, hx, hy, add_zero]
  · intro c x _ hx
    rw [smul_mul_assoc, hx, smul_zero]

/-- If `A³ = 0`, then `A²` annihilates `A` on the left. -/
lemma sqSubmodule_mul_left_eq_zero
    (hA3 : ∀ x y z : A, x * y * z = 0)
    {p : A} (hp : p ∈ sqSubmodule (K := K) (A := A)) (a : A) : a * p = 0 := by
  refine Submodule.span_induction
    (p := fun x _ => a * x = 0) ?_ ?_ ?_ ?_ hp
  · rintro x ⟨⟨y, z⟩, rfl⟩
    rw [← mul_assoc]
    exact hA3 a y z
  · simp only [mul_zero]
  · intro x y _ _ hx hy
    rw [mul_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [mul_smul_comm, hx, smul_zero]

end SquareSubmodule

/-! ## The tensor projection along a splitting `A = W ⊕ P` -/

section Splitting

variable {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The projection `A ⊗ A → W ⊗ W` induced by the projection onto `W`. -/
noncomputable def tensorPr (W P : Submodule K A) (h : IsCompl W P) :
    A ⊗[K] A →ₗ[K] W ⊗[K] W :=
  TensorProduct.map (W.projectionOnto P h) (W.projectionOnto P h)

@[simp] lemma tensorPr_tmul (W P : Submodule K A) (h : IsCompl W P) (a b : A) :
    tensorPr (K := K) W P h (a ⊗ₜ[K] b) =
      (W.projectionOnto P h a) ⊗ₜ[K] (W.projectionOnto P h b) := by
  simp only [tensorPr, TensorProduct.map_tmul]

/-- The inclusion `W ⊗ W → A ⊗ A`. -/
noncomputable def tensorInc (W : Submodule K A) : W ⊗[K] W →ₗ[K] A ⊗[K] A :=
  TensorProduct.map W.subtype W.subtype

@[simp] lemma tensorInc_tmul (W : Submodule K A) (w v : W) :
    tensorInc (K := K) W (w ⊗ₜ[K] v) = (w : A) ⊗ₜ[K] (v : A) := by
  simp only [tensorInc, TensorProduct.map_tmul, Submodule.coe_subtype]

lemma tensorPr_tensorInc (W P : Submodule K A) (h : IsCompl W P)
    (t : W ⊗[K] W) : tensorPr (K := K) W P h (tensorInc (K := K) W t) = t := by
  have hcomp : (tensorPr (K := K) W P h).comp (tensorInc (K := K) W) = LinearMap.id := by
    apply TensorProduct.ext'
    intro w v
    have hw : W.projectionOnto P h (W.subtype w) = w :=
      LinearMap.congr_fun (Submodule.projectionOnto_comp_subtype h) w
    have hv : W.projectionOnto P h (W.subtype v) = v :=
      LinearMap.congr_fun (Submodule.projectionOnto_comp_subtype h) v
    simp only [tensorPr, tensorInc, TensorProduct.map_tmul, hw, hv,
      LinearMap.comp_apply, LinearMap.id_apply]
  exact LinearMap.congr_fun hcomp t

lemma tensorPr_surjective (W P : Submodule K A) (h : IsCompl W P) :
    Function.Surjective (tensorPr (K := K) W P h) := by
  intro t
  refine ⟨tensorInc (K := K) W t, tensorPr_tensorInc W P h t⟩

lemma tensorInc_injective (W : Submodule K A) :
    Function.Injective (tensorInc (K := K) W) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Submodule K A, IsCompl W P :=
    ⟨Classical.choose (Submodule.exists_isCompl W),
      Classical.choose_spec (Submodule.exists_isCompl W)⟩
  have hcomp : (tensorPr (K := K) W P hP).comp (tensorInc (K := K) W) = LinearMap.id := by
    apply TensorProduct.ext'
    intro w v
    have hw : W.projectionOnto P hP (W.subtype w) = w :=
      LinearMap.congr_fun (Submodule.projectionOnto_comp_subtype hP) w
    have hv : W.projectionOnto P hP (W.subtype v) = v :=
      LinearMap.congr_fun (Submodule.projectionOnto_comp_subtype hP) v
    simp only [tensorPr, tensorInc, TensorProduct.map_tmul, hw, hv,
      LinearMap.comp_apply, LinearMap.id_apply]
  intro x y hxy
  calc x = tensorPr (K := K) W P hP (tensorInc (K := K) W x) :=
        (tensorPr_tensorInc W P hP x).symm
    _ = tensorPr (K := K) W P hP (tensorInc (K := K) W y) := by rw [hxy]
    _ = y := tensorPr_tensorInc W P hP y

/-- The kernel of `pr` is a complement of the range of the inclusion `W ⊗ W → A ⊗ A`. -/
lemma isCompl_range_tensorInc_ker_tensorPr (W P : Submodule K A) (h : IsCompl W P) :
    IsCompl (LinearMap.range (tensorInc (K := K) W))
      (LinearMap.ker (tensorPr (K := K) W P h)) := by
  rw [isCompl_iff]
  constructor
  · -- disjoint
    rw [Submodule.disjoint_def]
    intro x hx hxker
    rcases hx with ⟨t, rfl⟩
    have h0 : tensorPr (K := K) W P h (tensorInc (K := K) W t) = 0 :=
      LinearMap.mem_ker.mp hxker
    rw [tensorPr_tensorInc] at h0
    rw [h0, map_zero]
  · -- codisjoint
    rw [codisjoint_iff]
    apply eq_top_iff.mpr
    intro x _
    have hdecomp : x = tensorInc (K := K) W (tensorPr (K := K) W P h x) +
        (x - tensorInc (K := K) W (tensorPr (K := K) W P h x)) := by
      rw [add_sub_cancel]
    rw [hdecomp]
    apply Submodule.add_mem_sup
    · exact LinearMap.mem_range.mpr ⟨tensorPr (K := K) W P h x, rfl⟩
    · rw [LinearMap.mem_ker, map_sub, tensorPr_tensorInc, sub_self]

end Splitting

end TwoStep
end ZpdPapers

namespace ZpdPapers
namespace TwoStep

variable {K : Type*} [Field K]

/-! ## The induced map `β : W ⊗ W → A²` and the description of `ker m_A` -/

section Beta

variable {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

lemma mulMap_tensorInc_mem (W : Submodule K A) (t : W ⊗[K] W) :
    mulMap (K := K) (A := A) (tensorInc (K := K) W t) ∈
      sqSubmodule (K := K) (A := A) := by
  induction t using TensorProduct.induction_on with
  | zero =>
      rw [map_zero, map_zero]
      exact Submodule.zero_mem _
  | tmul w v =>
      rw [tensorInc_tmul, mulMap_tmul]
      exact mul_mem_sqSubmodule (K := K) (w : A) (v : A)
  | add x y ihx ihy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ ihx ihy

/-- The multiplication-induced map `β : W ⊗ W → A²` for a complement `W` of `A²`. -/
noncomputable def beta (W : Submodule K A)
    (h : IsCompl W (sqSubmodule (K := K) (A := A))) :
    W ⊗[K] W →ₗ[K] sqSubmodule (K := K) (A := A) :=
  LinearMap.codRestrict (sqSubmodule (K := K) (A := A)) (mulMap.comp (tensorInc W))
    (fun t => mulMap_tensorInc_mem W t)

lemma beta_apply_coe (W : Submodule K A)
    (h : IsCompl W (sqSubmodule (K := K) (A := A))) (t : W ⊗[K] W) :
    ((beta (K := K) W h t : sqSubmodule (K := K) (A := A)) : A) =
      mulMap (K := K) (A := A) (tensorInc (K := K) W t) := by
  unfold beta
  rw [LinearMap.codRestrict_apply, LinearMap.comp_apply]

lemma beta_tmul (W : Submodule K A)
    (h : IsCompl W (sqSubmodule (K := K) (A := A))) (w v : W) :
    ((beta (K := K) W h (w ⊗ₜ[K] v) : sqSubmodule (K := K) (A := A)) : A) =
      (w : A) * (v : A) := by
  rw [beta_apply_coe, tensorInc_tmul, mulMap_tmul]

/-- For `A³ = 0`, multiplication factors through the projection onto `W` in both
variables. -/
lemma mul_eq_proj_mul_proj (W : Submodule K A)
    (h : IsCompl W (sqSubmodule (K := K) (A := A)))
    (hA3 : ∀ x y z : A, x * y * z = 0) (a b : A) :
    a * b = (W.projection (sqSubmodule (K := K) (A := A)) h a) *
      (W.projection (sqSubmodule (K := K) (A := A)) h b) := by
  let P := sqSubmodule (K := K) (A := A)
  have hdecomp : ∀ x : A, x = W.projection P h x + P.projection W h.symm x := by
    intro x
    exact (Submodule.projection_add_projection_eq_self h x).symm
  have hpa : P.projection W h.symm a ∈ P :=
    Submodule.projection_apply_mem h.symm a
  have hpb : P.projection W h.symm b ∈ P :=
    Submodule.projection_apply_mem h.symm b
  have h1 : W.projection P h a * P.projection W h.symm b = 0 :=
    sqSubmodule_mul_left_eq_zero hA3 hpb (W.projection P h a)
  have h2 : P.projection W h.symm a * W.projection P h b = 0 :=
    sqSubmodule_mul_right_eq_zero hA3 hpa (W.projection P h b)
  have h3 : P.projection W h.symm a * P.projection W h.symm b = 0 :=
    sqSubmodule_mul_right_eq_zero hA3 hpa (P.projection W h.symm b)
  conv_lhs => rw [hdecomp a, hdecomp b]
  rw [add_mul, mul_add, mul_add]
  simp only [h1, h2, h3, add_zero, zero_add]
  dsimp only [P]

lemma mulMap_eq_beta_comp_tensorPr (W : Submodule K A)
    (h : IsCompl W (sqSubmodule (K := K) (A := A)))
    (hA3 : ∀ x y z : A, x * y * z = 0) :
    mulMap (K := K) (A := A) =
      (sqSubmodule (K := K) (A := A)).subtype.comp
        ((beta (K := K) W h).comp
          (tensorPr (K := K) W (sqSubmodule (K := K) (A := A)) h)) := by
  apply TensorProduct.ext'
  intro a b
  change mulMap (K := K) (A := A) (a ⊗ₜ[K] b) =
    ((beta (K := K) W h
      (tensorPr (K := K) W (sqSubmodule (K := K) (A := A)) h (a ⊗ₜ[K] b)) :
        sqSubmodule (K := K) (A := A)) : A)
  rw [tensorPr_tmul, beta_tmul, mulMap_tmul]
  change a * b = (W.projection (sqSubmodule (K := K) (A := A)) h a) *
    (W.projection (sqSubmodule (K := K) (A := A)) h b)
  exact mul_eq_proj_mul_proj W h hA3 a b

lemma beta_tensorPr_eq_zero (W : Submodule K A)
    (h : IsCompl W (sqSubmodule (K := K) (A := A)))
    (hA3 : ∀ x y z : A, x * y * z = 0) {t : A ⊗[K] A}
    (ht : mulMap (K := K) (A := A) t = 0) :
    beta (K := K) W h
      (tensorPr (K := K) W (sqSubmodule (K := K) (A := A)) h t) = 0 := by
  have hmap := mulMap_eq_beta_comp_tensorPr W h hA3
  have hval := LinearMap.congr_fun hmap t
  simp only [LinearMap.comp_apply] at hval
  apply Subtype.ext
  have hzero : ((sqSubmodule (K := K) (A := A)).subtype
      (beta (K := K) W h
        (tensorPr (K := K) W (sqSubmodule (K := K) (A := A)) h t)) : A) = 0 := by
    rw [← hval, ht]
  simpa only [Submodule.coe_subtype, Submodule.coe_zero] using hzero

lemma beta_surjective (W : Submodule K A)
    (h : IsCompl W (sqSubmodule (K := K) (A := A)))
    (hA3 : ∀ x y z : A, x * y * z = 0) :
    Function.Surjective (beta (K := K) W h) := by
  intro p
  have hmem : p ∈ LinearMap.range (beta (K := K) W h) := by
    refine Submodule.span_induction
      (p := fun x hx => (⟨x, hx⟩ : sqSubmodule (K := K) (A := A)) ∈
        LinearMap.range (beta (K := K) W h)) ?_ ?_ ?_ ?_ p.2
    · rintro x ⟨⟨a, b⟩, rfl⟩
      refine LinearMap.mem_range.mpr
        ⟨(W.projectionOnto (sqSubmodule (K := K) (A := A)) h a) ⊗ₜ[K]
          (W.projectionOnto (sqSubmodule (K := K) (A := A)) h b), ?_⟩
      apply Subtype.ext
      rw [beta_tmul]
      exact (mul_eq_proj_mul_proj W h hA3 a b).symm
    · exact LinearMap.mem_range.mpr ⟨0, map_zero _⟩
    · intro x y hx hy ihx ihy
      change (⟨x, hx⟩ : sqSubmodule (K := K) (A := A)) +
          (⟨y, hy⟩ : sqSubmodule (K := K) (A := A)) ∈
        LinearMap.range (beta (K := K) W h)
      exact Submodule.add_mem _ ihx ihy
    · intro c x hx ihx
      change c • (⟨x, hx⟩ : sqSubmodule (K := K) (A := A)) ∈
        LinearMap.range (beta (K := K) W h)
      exact Submodule.smul_mem _ c ihx
  obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hmem
  exact ⟨t, ht⟩

lemma ker_mulMap_eq_comap_beta (W : Submodule K A)
    (h : IsCompl W (sqSubmodule (K := K) (A := A)))
    (hA3 : ∀ x y z : A, x * y * z = 0) :
    LinearMap.ker (mulMap (K := K) (A := A)) =
      Submodule.comap (tensorPr (K := K) W (sqSubmodule (K := K) (A := A)) h)
        (LinearMap.ker (beta (K := K) W h)) := by
  ext t
  have hmap := mulMap_eq_beta_comp_tensorPr W h hA3
  constructor
  · intro ht
    rw [Submodule.mem_comap]
    rw [LinearMap.mem_ker] at ht ⊢
    exact beta_tensorPr_eq_zero W h hA3 ht
  · intro ht
    rw [LinearMap.mem_ker]
    rw [Submodule.mem_comap] at ht
    rw [LinearMap.mem_ker] at ht
    have hval := LinearMap.congr_fun hmap t
    simp only [LinearMap.comp_apply] at hval
    rw [hval, ht]
    rfl

/-- The kernel of `pr = π_W ⊗ π_W` consists of zero-product tensors. -/
lemma ker_tensorPr_le_Z2 (W : Submodule K A)
    (h : IsCompl W (sqSubmodule (K := K) (A := A)))
    (hA3 : ∀ x y z : A, x * y * z = 0) :
    LinearMap.ker (tensorPr (K := K) W (sqSubmodule (K := K) (A := A)) h) ≤
      Z2Algebra (K := K) (A := A) := by
  classical
  let P := sqSubmodule (K := K) (A := A)
  let πW := W.projectionOnto P h
  have hexact : Function.Exact P.subtype πW := by
    intro x
    constructor
    · intro hx
      refine ⟨⟨x, ?_⟩, rfl⟩
      exact (W.projectionOnto_apply_eq_zero_iff h).mp hx
    · rintro ⟨k, hk⟩
      rw [← hk]
      exact (W.projectionOnto_apply_eq_zero_iff h).mpr k.2
  have hsurj : Function.Surjective πW := W.projectionOnto_surjective h
  have hker := TensorProduct.map_ker (R := K) hexact hsurj hexact hsurj
  change (TensorProduct.map πW πW).ker ≤ Z2Algebra (K := K) (A := A)
  rw [hker]
  apply sup_le
  · -- range of `lTensor A P.subtype`
    intro y hy
    rw [LinearMap.mem_range] at hy
    obtain ⟨x, rfl⟩ := hy
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul a p =>
        have hp : (p : A) ∈ P := p.2
        have hprod : a * (p : A) = 0 :=
          sqSubmodule_mul_left_eq_zero hA3 hp a
        have hmem : a ⊗ₜ[K] (p : A) ∈ Z2Algebra (K := K) (A := A) :=
          tmul_mem_Z2 (μ := mulBilin (K := K) (A := A))
            (by simpa only [mulBilin, LinearMap.mul_apply'] using hprod)
        simpa only [LinearMap.lTensor_tmul, Submodule.coe_subtype] using hmem
    | add x y ihx ihy =>
        rw [map_add]
        exact Submodule.add_mem _ ihx ihy
  · -- range of `rTensor A P.subtype`
    intro y hy
    rw [LinearMap.mem_range] at hy
    obtain ⟨x, rfl⟩ := hy
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul p a =>
        have hp : (p : A) ∈ P := p.2
        have hprod : (p : A) * a = 0 :=
          sqSubmodule_mul_right_eq_zero hA3 hp a
        have hmem : (p : A) ⊗ₜ[K] a ∈ Z2Algebra (K := K) (A := A) :=
          tmul_mem_Z2 (μ := mulBilin (K := K) (A := A))
            (by simpa only [mulBilin, LinearMap.mul_apply'] using hprod)
        simpa only [LinearMap.rTensor_tmul, Submodule.coe_subtype] using hmem
    | add x y ihx ihy =>
        rw [map_add]
        exact Submodule.add_mem _ ihx ihy

end Beta

/-! ## The rank filtration on a subspace `S ≤ W ⊗ W` -/

section RankFiltration

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- `R_n^V(S)`: span of elements of `S` expressible as a sum of at most `n`
simple tensors in `V ⊗ V`. -/
noncomputable def RnOfSubmodule (n : ℕ) (S : Submodule K (V ⊗[K] V)) :
    Submodule K (V ⊗[K] V) :=
  Submodule.span K
    {t : V ⊗[K] V | ∃ (m : ℕ) (_ : m ≤ n) (a b : Fin m → V),
      t ∈ S ∧ t = ∑ j : Fin m, a j ⊗ₜ[K] b j}

lemma RnOfSubmodule_le (n : ℕ) (S : Submodule K (V ⊗[K] V)) :
    RnOfSubmodule (K := K) n S ≤ S := by
  rw [RnOfSubmodule, Submodule.span_le]
  rintro t ⟨m, hm, a, b, htS, rfl⟩
  exact htS

lemma RnOfSubmodule_mono {m n : ℕ} (hmn : m ≤ n)
    (S : Submodule K (V ⊗[K] V)) :
    RnOfSubmodule (K := K) m S ≤ RnOfSubmodule (K := K) n S := by
  rw [RnOfSubmodule, RnOfSubmodule, Submodule.span_le]
  rintro t ⟨k, hk, a, b, htS, rfl⟩
  exact Submodule.subset_span ⟨k, le_trans hk hmn, a, b, htS, rfl⟩

end RankFiltration

section FiltrationSplitting

variable {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Under the splitting `A = W ⊕ A²` with `A³ = 0`, the filtration on `A` is the
preimage of the filtration `R_n^W(ker β)` on `W ⊗ W`. -/
lemma Rn_eq_comap_RnOfSubmodule (W : Submodule K A)
    (h : IsCompl W (sqSubmodule (K := K) (A := A)))
    (hA3 : ∀ x y z : A, x * y * z = 0) (n : ℕ) (hn : 1 ≤ n) :
    Rn (K := K) (A := A) n =
      Submodule.comap (tensorPr (K := K) W (sqSubmodule (K := K) (A := A)) h)
        (RnOfSubmodule (K := K) (V := W) n
          (LinearMap.ker (beta (K := K) W h))) := by
  let P := sqSubmodule (K := K) (A := A)
  let pr := tensorPr (K := K) W P h
  let S := LinearMap.ker (beta (K := K) W h)
  apply le_antisymm
  · -- forward inclusion
    rw [Rn, Submodule.span_le]
    rintro t ⟨m, hm, a, b, hprod, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have hmapzero : mulMap (K := K) (A := A)
        (∑ j : Fin m, a j ⊗ₜ[K] b j) = 0 := by
      rw [map_sum]
      simp only [mulMap_tmul]
      exact hprod
    have hS : pr (∑ j : Fin m, a j ⊗ₜ[K] b j) ∈ S :=
      beta_tensorPr_eq_zero W h hA3 hmapzero
    refine Submodule.subset_span
      ⟨m, hm, fun j => W.projectionOnto P h (a j),
        fun j => W.projectionOnto P h (b j), hS, ?_⟩
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact tensorPr_tmul W P h (a j) (b j)
  · -- reverse inclusion
    intro t ht
    rw [Submodule.mem_comap] at ht
    have hdiffker : t - tensorInc (K := K) W (pr t) ∈ LinearMap.ker pr := by
      rw [LinearMap.mem_ker, map_sub, tensorPr_tensorInc, sub_self]
    have hdiffZ := ker_tensorPr_le_Z2 W h hA3 hdiffker
    have hdiffRn : t - tensorInc (K := K) W (pr t) ∈ Rn (K := K) (A := A) n :=
      Z2Algebra_le_Rn n hn hdiffZ
    have hmap_le : Submodule.map (tensorInc (K := K) W)
        (RnOfSubmodule (K := K) (V := W) n S) ≤ Rn (K := K) (A := A) n := by
      rw [RnOfSubmodule, Submodule.map_span, Submodule.span_le]
      rintro y ⟨g, ⟨m, hm, a, b, hgS, rfl⟩, rfl⟩
      have hker : beta (K := K) W h (∑ j : Fin m, a j ⊗ₜ[K] b j) = 0 := hgS
      have hzero : mulMap (K := K) (A := A)
          (tensorInc (K := K) W (∑ j : Fin m, a j ⊗ₜ[K] b j)) = 0 := by
        have hcoeeq := congrArg Subtype.val hker
        rw [beta_apply_coe] at hcoeeq
        simpa only [Submodule.coe_zero] using hcoeeq
      refine Submodule.subset_span
        ⟨m, hm, fun j => (a j : A), fun j => (b j : A), ?_, ?_⟩
      · have hz := hzero
        rw [map_sum] at hz
        simp only [map_sum, tensorInc_tmul, mulMap_tmul] at hz
        exact hz
      · rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact tensorInc_tmul W (a j) (b j)
    have hincRn : tensorInc (K := K) W (pr t) ∈ Rn (K := K) (A := A) n := by
      apply hmap_le
      exact Submodule.mem_map.mpr ⟨pr t, ht, rfl⟩
    have hsum := Submodule.add_mem (Rn (K := K) (A := A) n) hdiffRn hincRn
    have heq : (t - tensorInc (K := K) W (pr t)) + tensorInc (K := K) W (pr t) = t :=
      sub_add_cancel _ _
    rwa [heq] at hsum

/-- `R_n(A) = ker m_A` iff `R_n^W(S) = S`. -/
lemma Rn_eq_ker_iff_RnOfSubmodule_eq (W : Submodule K A)
    (h : IsCompl W (sqSubmodule (K := K) (A := A)))
    (hA3 : ∀ x y z : A, x * y * z = 0) (n : ℕ) (hn : 1 ≤ n) :
    Rn (K := K) (A := A) n = LinearMap.ker (mulMap (K := K) (A := A)) ↔
      RnOfSubmodule (K := K) (V := W) n
        (LinearMap.ker (beta (K := K) W h)) =
      LinearMap.ker (beta (K := K) W h) := by
  rw [Rn_eq_comap_RnOfSubmodule W h hA3 n hn,
    ker_mulMap_eq_comap_beta W h hA3]
  constructor
  · intro heq
    apply le_antisymm (RnOfSubmodule_le n (LinearMap.ker (beta (K := K) W h)))
    intro s hs
    have hmemS : tensorInc (K := K) W s ∈
        Submodule.comap (tensorPr (K := K) W (sqSubmodule (K := K) (A := A)) h)
          (LinearMap.ker (beta (K := K) W h)) := by
      rw [Submodule.mem_comap, tensorPr_tensorInc]
      exact hs
    rw [← heq] at hmemS
    have hmemU := Submodule.mem_comap.mp hmemS
    rw [tensorPr_tensorInc] at hmemU
    exact hmemU
  · intro heq
    rw [heq]

end FiltrationSplitting

end TwoStep
end ZpdPapers

namespace ZpdPapers
namespace TwoStep

variable {K : Type*} [Field K]

/-! ## Tensor rank is bounded by the dimension; existence of `n0` -/

section TensorRankBound

lemma exists_sum_simple_le_finrank {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (t : V ⊗[K] V) :
    ∃ (m : ℕ) (_ : m ≤ Module.finrank K V) (a b : Fin m → V),
      t = ∑ j : Fin m, a j ⊗ₜ[K] b j := by
  classical
  let b := Module.finBasis K V
  let d := Module.finrank K V
  have hrep : ∀ t : V ⊗[K] V, ∃ y : Fin d → V,
      t = ∑ i : Fin d, b i ⊗ₜ[K] y i := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
        refine ⟨0, ?_⟩
        symm
        apply Finset.sum_eq_zero
        intro i _
        change b i ⊗ₜ[K] (0 : V) = 0
        rw [TensorProduct.tmul_zero]
    | tmul x y =>
        refine ⟨fun i => b.repr x i • y, ?_⟩
        have hx : x = ∑ i : Fin d, b.repr x i • b i := (b.sum_repr x).symm
        conv_lhs => rw [hx]
        rw [TensorProduct.sum_tmul]
        apply Finset.sum_congr rfl
        intro i _
        rw [TensorProduct.smul_tmul]
    | add x y ihx ihy =>
        obtain ⟨yx, hyx⟩ := ihx
        obtain ⟨yy, hyy⟩ := ihy
        refine ⟨fun i => yx i + yy i, ?_⟩
        rw [hyx, hyy, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [TensorProduct.tmul_add]
  obtain ⟨y, hy⟩ := hrep t
  exact ⟨d, le_rfl, fun i => b i, y, hy⟩

end TensorRankBound

section N0Existence

variable {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

lemma ker_mulMap_le_Rn_finrank [FiniteDimensional K A] :
    LinearMap.ker (mulMap (K := K) (A := A)) ≤
      Rn (K := K) (A := A) (max 1 (Module.finrank K A)) := by
  intro t ht
  obtain ⟨m, hm, a, b, hsum⟩ := exists_sum_simple_le_finrank (K := K) t
  have hprod : ∑ j : Fin m, a j * b j = 0 := by
    have h0 : mulMap (K := K) (A := A)
        (∑ j : Fin m, a j ⊗ₜ[K] b j) = 0 := by
      rw [← hsum]
      exact LinearMap.mem_ker.mp ht
    rw [map_sum] at h0
    simpa only [mulMap_tmul] using h0
  refine Submodule.subset_span
    ⟨m, le_trans hm (le_max_right 1 _), a, b, hprod, hsum⟩

lemma n0_exists [FiniteDimensional K A] :
    ∃ n : ℕ, 1 ≤ n ∧
      Rn (K := K) (A := A) n = LinearMap.ker (mulMap (K := K) (A := A)) := by
  refine ⟨max 1 (Module.finrank K A), le_max_left _ _, le_antisymm ?_ ?_⟩
  · exact Rn_le_ker _
  · exact ker_mulMap_le_Rn_finrank

lemma n0_spec_fin [FiniteDimensional K A] :
    1 ≤ n0 (K := K) (A := A) ∧
      Rn (K := K) (A := A) (n0 (K := K) (A := A)) =
        LinearMap.ker (mulMap (K := K) (A := A)) := by
  have h := n0_spec (K := K) (A := A) (n0_exists (K := K) (A := A))
  refine ⟨h.1, ?_⟩
  simpa only [tensorMul_mulBilin_eq_mulMap] using h.2

end N0Existence

/-! ## Matrix rank versus tensor rank on `W ⊗ W` -/

section MatrixBridge

noncomputable def outerEquiv (K : Type*) [Field K] (w : ℕ) :
    (Fin w → K) ⊗[K] (Fin w → K) ≃ₗ[K] Matrix (Fin w) (Fin w) K :=
  LinearEquiv.ofBijective (outerMap K w)
    ⟨outerMap_injective K w, outerMap_surjective K w⟩

lemma outerEquiv_tmul (w : ℕ) (u v : Fin w → K) :
    outerEquiv K w (u ⊗ₜ[K] v) = outerMatrix K w u v := by
  change outerMap K w (u ⊗ₜ[K] v) = outerMatrix K w u v
  rw [outerMap_tmul]

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Identification of `W ⊗ W` with square matrices using a basis of `W`. -/
noncomputable def tensorToMatrix {w : ℕ} (b : Module.Basis (Fin w) K W) :
    W ⊗[K] W ≃ₗ[K] Matrix (Fin w) (Fin w) K :=
  (TensorProduct.congr b.equivFun b.equivFun).trans (outerEquiv K w)

lemma tensorToMatrix_tmul {w : ℕ} (b : Module.Basis (Fin w) K W) (u v : W) :
    tensorToMatrix b (u ⊗ₜ[K] v) =
      outerMatrix K w (b.equivFun u) (b.equivFun v) := by
  simp only [tensorToMatrix, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    outerEquiv_tmul]

/-- Any square matrix of rank `r` is a sum of `r` rank-one outer products. -/
lemma matrix_eq_sum_outer_of_rank {w : ℕ} (T : Matrix (Fin w) (Fin w) K) :
    ∃ (u v : Fin T.rank → Fin w → K),
      T = ∑ i : Fin T.rank, outerMatrix K w (u i) (v i) := by
  classical
  let R : Submodule K (Fin w → K) := Submodule.span K (Set.range T.row)
  have hfin : Module.finrank K R = T.rank := Matrix.finrank_span_range_row T
  let b : Module.Basis (Fin T.rank) K R := Module.finBasisOfFinrankEq K R hfin
  let u : Fin T.rank → Fin w → K :=
    fun i p => b.repr ⟨T.row p, Submodule.subset_span ⟨p, rfl⟩⟩ i
  let v : Fin T.rank → Fin w → K := fun i => (b i : Fin w → K)
  refine ⟨u, v, ?_⟩
  ext p q
  rw [Matrix.sum_apply]
  simp only [outerMatrix_apply]
  have h := congrFun (congrArg Subtype.val
    (b.sum_repr ⟨T.row p, Submodule.subset_span ⟨p, rfl⟩⟩)) q
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
    smul_eq_mul, Submodule.coe_subtype, Matrix.row_apply] at h
  exact h.symm

lemma matrix_eq_sum_outer_of_rank_le {w : ℕ} {T : Matrix (Fin w) (Fin w) K}
    {n : ℕ} (hT : T.rank ≤ n) :
    ∃ (m : ℕ) (_ : m ≤ n) (u v : Fin m → Fin w → K),
      T = ∑ i : Fin m, outerMatrix K w (u i) (v i) := by
  obtain ⟨u, v, h⟩ := matrix_eq_sum_outer_of_rank T
  exact ⟨T.rank, hT, u, v, h⟩

lemma tensor_eq_sum_simple_of_rank_le {w : ℕ} (b : Module.Basis (Fin w) K W)
    {t : W ⊗[K] W} {n : ℕ} (h : (tensorToMatrix b t).rank ≤ n) :
    ∃ (m : ℕ) (_ : m ≤ n) (a c : Fin m → W),
      t = ∑ i : Fin m, a i ⊗ₜ[K] c i := by
  obtain ⟨m, hm, u, v, hsum⟩ := matrix_eq_sum_outer_of_rank_le h
  refine ⟨m, hm, fun i => b.equivFun.symm (u i),
    fun i => b.equivFun.symm (v i), ?_⟩
  apply (tensorToMatrix b).injective
  rw [map_sum]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensorToMatrix_tmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end MatrixBridge

/-! ## The matrix-space upper bound and its use in `thm:two-step` -/

section MatrixSpaceBound

/-- Span of elements of `U` of matrix rank at most `n`. -/
noncomputable def rankSpanMatrix (K : Type*) [Field K] (w n : ℕ)
    (U : Submodule K (Matrix (Fin w) (Fin w) K)) :
    Submodule K (Matrix (Fin w) (Fin w) K) :=
  Submodule.span K
    {T : Matrix (Fin w) (Fin w) K | T ∈ U ∧ T.rank ≤ n}

/-- The upper-bound direction of `thm:matrix-space` (item 7):
a subspace of `M_w(K)` not spanned by its elements of rank at most `k-1`
has dimension at most `w² - k(k+1)/2 + 1`. -/
def MatrixSpaceUpper (K : Type*) [Field K] : Prop :=
  ∀ (w k : ℕ), 1 ≤ k → k ≤ w →
    ∀ U : Submodule K (Matrix (Fin w) (Fin w) K),
      (∀ n : ℕ, n < k → rankSpanMatrix K w n U ≠ U) →
      Module.finrank K U ≤ w ^ 2 - k * (k + 1) / 2 + 1

variable {W : Type*} [AddCommGroup W] [Module K W]

lemma rankSpanMatrix_le_map_tensorToMatrix {w : ℕ}
    (b : Module.Basis (Fin w) K W) (n : ℕ)
    (S : Submodule K (W ⊗[K] W)) :
    rankSpanMatrix K w n (Submodule.map (tensorToMatrix b).toLinearMap S) ≤
      Submodule.map (tensorToMatrix b).toLinearMap
        (RnOfSubmodule (K := K) (V := W) n S) := by
  rw [rankSpanMatrix, Submodule.span_le]
  rintro T ⟨hTU, hTrank⟩
  rw [Submodule.mem_map] at hTU
  obtain ⟨s, hsS, rfl⟩ := hTU
  obtain ⟨m, hm, a, c, hsum⟩ := tensor_eq_sum_simple_of_rank_le b hTrank
  apply Submodule.mem_map.mpr
  refine ⟨s, ?_, rfl⟩
  exact Submodule.subset_span ⟨m, hm, a, c, hsS, hsum⟩

end MatrixSpaceBound

end TwoStep
end ZpdPapers

namespace ZpdPapers
namespace TwoStep

variable {K : Type*} [Field K]

/-! ## Dimension bookkeeping and the conditional two-step bound -/

section MainBound

variable {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

lemma finrank_beta_add_finrank_ker [FiniteDimensional K A]
    (W : Submodule K A) (h : IsCompl W (sqSubmodule (K := K) (A := A)))
    (hA3 : ∀ x y z : A, x * y * z = 0) :
    Module.finrank K (sqSubmodule (K := K) (A := A)) +
      Module.finrank K (LinearMap.ker (beta (K := K) W h)) =
    Module.finrank K W * Module.finrank K W := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (beta (K := K) W h)
  rw [LinearMap.range_eq_top.mpr (beta_surjective W h hA3)] at hrn
  have htop : Module.finrank K
      (⊤ : Submodule K (sqSubmodule (K := K) (A := A))) =
      Module.finrank K (sqSubmodule (K := K) (A := A)) :=
    (Submodule.topEquiv (R := K) (M := sqSubmodule (K := K) (A := A))).finrank_eq
  rw [htop, Module.finrank_tensorProduct] at hrn
  exact hrn

lemma finrank_eq_finrank_add_of_isCompl [FiniteDimensional K A]
    (W P : Submodule K A) (h : IsCompl W P) :
    Module.finrank K A = Module.finrank K W + Module.finrank K P := by
  have hf := Submodule.finrank_sup_add_finrank_inf_eq W P
  rw [h.sup_eq_top, h.inf_eq_bot] at hf
  have htop : Module.finrank K (⊤ : Submodule K A) = Module.finrank K A :=
    (Submodule.topEquiv (R := K) (M := A)).finrank_eq
  have hbot : Module.finrank K (⊥ : Submodule K A) = 0 :=
    (Submodule.finrank_eq_zero (R := K)).mpr rfl
  rw [htop, hbot, add_zero] at hf
  exact hf

lemma RnOfSubmodule_ne_of_n0_ge [FiniteDimensional K A]
    (W : Submodule K A) (h : IsCompl W (sqSubmodule (K := K) (A := A)))
    (hA3 : ∀ x y z : A, x * y * z = 0) {k : ℕ} (hk : 2 ≤ k)
    (hn0 : k ≤ n0 (K := K) (A := A)) :
    ∀ n : ℕ, n < k →
      RnOfSubmodule (K := K) (V := W) n
          (LinearMap.ker (beta (K := K) W h)) ≠
        LinearMap.ker (beta (K := K) W h) := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · intro heq0
    have hU1 : RnOfSubmodule (K := K) (V := W) 1
        (LinearMap.ker (beta (K := K) W h)) =
        LinearMap.ker (beta (K := K) W h) := by
      apply le_antisymm (RnOfSubmodule_le 1 _)
      intro s hs
      have hs0 : s ∈ RnOfSubmodule (K := K) (V := W) 0
          (LinearMap.ker (beta (K := K) W h)) := by
        rw [heq0]
        exact hs
      exact RnOfSubmodule_mono (Nat.zero_le 1) _ hs0
    have hR1 : Rn (K := K) (A := A) 1 =
        LinearMap.ker (mulMap (K := K) (A := A)) :=
      (Rn_eq_ker_iff_RnOfSubmodule_eq W h hA3 1 le_rfl).mpr hU1
    have hle1 : n0 (K := K) (A := A) ≤ 1 :=
      n0_le (K := K) (A := A) le_rfl hR1
    have h2n0 : 2 ≤ n0 (K := K) (A := A) := le_trans hk hn0
    exact (not_le_of_gt (show (1 : ℕ) < 2 by norm_num)) (le_trans h2n0 hle1)
  · intro heq
    have hRn : Rn (K := K) (A := A) n =
        LinearMap.ker (mulMap (K := K) (A := A)) :=
      (Rn_eq_ker_iff_RnOfSubmodule_eq W h hA3 n hpos).mpr heq
    have hle : n0 (K := K) (A := A) ≤ n :=
      n0_le (K := K) (A := A) hpos hRn
    have hlt : n0 (K := K) (A := A) < k := lt_of_le_of_lt hle hn
    exact (not_le_of_gt hlt) hn0

lemma rankSpanMatrix_ne_of_n0_ge [FiniteDimensional K A]
    (W : Submodule K A) (h : IsCompl W (sqSubmodule (K := K) (A := A)))
    (hA3 : ∀ x y z : A, x * y * z = 0) {w : ℕ}
    (b : Module.Basis (Fin w) K W) {k : ℕ} (hk : 2 ≤ k)
    (hn0 : k ≤ n0 (K := K) (A := A)) :
    ∀ n : ℕ, n < k →
      rankSpanMatrix K w n
          (Submodule.map (tensorToMatrix b).toLinearMap
            (LinearMap.ker (beta (K := K) W h))) ≠
        Submodule.map (tensorToMatrix b).toLinearMap
          (LinearMap.ker (beta (K := K) W h)) := by
  intro n hn heq
  let S := LinearMap.ker (beta (K := K) W h)
  let E := tensorToMatrix b
  have hle := rankSpanMatrix_le_map_tensorToMatrix (K := K) (W := W) b n S
  have hUSub : Submodule.map E.toLinearMap S ≤
      Submodule.map E.toLinearMap
        (RnOfSubmodule (K := K) (V := W) n S) := by
    rw [heq] at hle
    exact hle
  have hSle : S ≤ RnOfSubmodule (K := K) (V := W) n S := by
    intro s hs
    have hmemU : E.toLinearMap s ∈ Submodule.map E.toLinearMap S :=
      Submodule.mem_map.mpr ⟨s, hs, rfl⟩
    have hmemM := hUSub hmemU
    rw [Submodule.mem_map] at hmemM
    obtain ⟨r, hr, hEr⟩ := hmemM
    have hrs : r = s := E.injective hEr
    rw [hrs] at hr
    exact hr
  exact RnOfSubmodule_ne_of_n0_ge W h hA3 hk hn0 n hn
    (le_antisymm (RnOfSubmodule_le n S) hSle)

lemma w_ge_k [FiniteDimensional K A]
    (W : Submodule K A) (h : IsCompl W (sqSubmodule (K := K) (A := A)))
    (hA3 : ∀ x y z : A, x * y * z = 0) {w : ℕ}
    (b : Module.Basis (Fin w) K W) {k : ℕ} (hk : 2 ≤ k)
    (hn0 : k ≤ n0 (K := K) (A := A)) : k ≤ w := by
  by_contra hnot
  have hwlt : w < k := Nat.lt_of_not_ge hnot
  let S := LinearMap.ker (beta (K := K) W h)
  have hSle : S ≤ RnOfSubmodule (K := K) (V := W) (k - 1) S := by
    intro s hs
    have hrank : (tensorToMatrix b s).rank ≤ k - 1 := by
      have h1 : (tensorToMatrix b s).rank ≤ w := by
        simpa only [Fintype.card_fin] using
          Matrix.rank_le_card_height (tensorToMatrix b s)
      exact le_trans h1 (Nat.le_sub_one_of_lt hwlt)
    obtain ⟨m, hm, a, c, hsum⟩ := tensor_eq_sum_simple_of_rank_le b hrank
    exact Submodule.subset_span ⟨m, hm, a, c, hs, hsum⟩
  have hne := RnOfSubmodule_ne_of_n0_ge W h hA3 hk hn0 (k - 1)
    (Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hk) Nat.zero_lt_one)
  exact hne (le_antisymm (RnOfSubmodule_le (k - 1) S) hSle)

/-- Elementary arithmetic used in the dimension bound. -/
lemma arith_two_step {k w p s : ℕ} (hk : 2 ≤ k) (hkw : k ≤ w)
    (hps : p + s = w * w)
    (hs : s ≤ w * w - k * (k + 1) / 2 + 1) :
    k * (k + 1) / 2 - 1 ≤ p := by
  let C := k * (k + 1) / 2
  have h2 : 2 * C = k * (k + 1) :=
    ZpdPapers.div2_mul (k * (k + 1)) (Nat.even_mul_succ_self k)
  have hk1 : k + 1 ≤ 2 * k := by
    have hle : (1 : ℕ) ≤ k := le_trans (by norm_num) hk
    have h : k + 1 ≤ k + k := Nat.add_le_add_left hle k
    simpa only [two_mul] using h
  have hineq : k * (k + 1) ≤ 2 * (k * k) := by
    calc k * (k + 1) ≤ k * (2 * k) := Nat.mul_le_mul_left k hk1
      _ = 2 * (k * k) := by rw [← mul_assoc, mul_comm k 2, mul_assoc]
  have hCk : C ≤ k * k := by
    apply Nat.le_of_mul_le_mul_left (c := 2) ?_ (by norm_num : 0 < 2)
    rw [h2]
    exact hineq
  have hCw : C ≤ w * w := le_trans hCk (Nat.mul_le_mul hkw hkw)
  have hp_eq : p = w * w - s := Nat.eq_sub_of_add_eq hps
  have hsub := Nat.sub_le_sub_left hs (w * w)
  have heq : w * w - (w * w - C + 1) = C - 1 := by
    rw [← Nat.sub_sub (w * w) (w * w - C) 1, Nat.sub_sub_self hCw]
  rw [heq, ← hp_eq] at hsub
  exact hsub

/-- `thm:two-step`, conditional on the matrix-space upper bound (item 7). -/
theorem thm_two_step_conditional [FiniteDimensional K A]
    (hA3 : ∀ x y z : A, x * y * z = 0)
    (hMatrixSpace : MatrixSpaceUpper K)
    {k : ℕ} (hk : 2 ≤ k) (hn0 : k ≤ n0 (K := K) (A := A)) :
    k + k * (k + 1) / 2 - 1 ≤ Module.finrank K A := by
  classical
  obtain ⟨W, hWP⟩ : ∃ W : Submodule K A,
      IsCompl W (sqSubmodule (K := K) (A := A)) := by
    obtain ⟨W, h⟩ := Submodule.exists_isCompl (sqSubmodule (K := K) (A := A))
    exact ⟨W, h.symm⟩
  let w := Module.finrank K W
  let bW : Module.Basis (Fin w) K W := Module.finBasis K W
  let S := LinearMap.ker (beta (K := K) W hWP)
  let E := tensorToMatrix (K := K) bW
  let U : Submodule K (Matrix (Fin w) (Fin w) K) :=
    Submodule.map E.toLinearMap S
  have hw : k ≤ w := w_ge_k W hWP hA3 bW hk hn0
  have hk1 : 1 ≤ k := le_trans (by norm_num : (1 : ℕ) ≤ 2) hk
  have hUcond : ∀ n : ℕ, n < k → rankSpanMatrix K w n U ≠ U :=
    rankSpanMatrix_ne_of_n0_ge W hWP hA3 bW hk hn0
  have hbound : Module.finrank K U ≤ w ^ 2 - k * (k + 1) / 2 + 1 :=
    hMatrixSpace w k hk1 hw U hUcond
  have hfinU : Module.finrank K U = Module.finrank K S := by
    exact LinearEquiv.finrank_map_eq E S
  have hSbound : Module.finrank K S ≤ w ^ 2 - k * (k + 1) / 2 + 1 := by
    rw [← hfinU]
    simpa only [sq] using hbound
  have hadd := finrank_beta_add_finrank_ker W hWP hA3
  have hPge : k * (k + 1) / 2 - 1 ≤
      Module.finrank K (sqSubmodule (K := K) (A := A)) := by
    refine arith_two_step (k := k) (w := w)
      (p := Module.finrank K (sqSubmodule (K := K) (A := A)))
      (s := Module.finrank K S) hk hw ?_ ?_
    · simpa only [w] using hadd
    · simpa only [sq] using hSbound
  have hAeq := finrank_eq_finrank_add_of_isCompl W
    (sqSubmodule (K := K) (A := A)) hWP
  -- combine `w ≥ k` and `dim A² ≥ C - 1`
  have hwadd : k + (k * (k + 1) / 2 - 1) ≤
      w + Module.finrank K (sqSubmodule (K := K) (A := A)) :=
    Nat.add_le_add hw hPge
  let C := k * (k + 1) / 2
  have hCpos : 1 ≤ C := by
    have h2 : 2 * C = k * (k + 1) :=
      ZpdPapers.div2_mul (k * (k + 1)) (Nat.even_mul_succ_self k)
    rcases Nat.eq_zero_or_pos C with h0 | hp
    · exfalso
      have hp0 : k * (k + 1) = 0 := by rw [← h2, h0, mul_zero]
      have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_two hk
      have hk1pos : 0 < k + 1 := Nat.succ_pos k
      exact (Nat.ne_of_gt (Nat.mul_pos hkpos hk1pos)) hp0
    · exact hp
  have hgoal : k + k * (k + 1) / 2 - 1 = k + (C - 1) := by
    simpa only [C] using (Nat.add_sub_assoc hCpos k)
  rw [hgoal, hAeq]
  simpa only [w, C] using hwadd

end MainBound

end TwoStep
end ZpdPapers

namespace ZpdPapers
namespace TwoStep

/-! ## The equality case `A_k = CounterAlgebra K k` -/

section CounterEquality

variable (K : Type*) [Field K] (d : ℕ)

/-- The tensor corresponding to the identity matrix: `∑ e_i ⊗ e_i`. -/
noncomputable def counterTId : CounterAlgebra K d ⊗[K] CounterAlgebra K d :=
  ∑ i : Fin d, basisElem K d i ⊗ₜ[K] basisElem K d i

lemma counterTId_products_zero :
    (∑ i : Fin d, basisElem K d i * basisElem K d i) = 0 := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [basisElem_mul_basisElem]
  · rw [Prod.snd_sum]
    have hterm : ∀ i : Fin d,
        (basisElem K d i * basisElem K d i).2 =
          Submodule.mkQ (K0Submodule K d) (Matrix.single i i (1 : K)) := by
      intro i
      rw [basisElem_mul_basisElem]
      rfl
    calc (∑ i : Fin d, (basisElem K d i * basisElem K d i).2)
        = ∑ i : Fin d, Submodule.mkQ (K0Submodule K d)
            (Matrix.single i i (1 : K)) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = Submodule.mkQ (K0Submodule K d)
            (∑ i : Fin d, Matrix.single i i (1 : K)) :=
          (map_sum (Submodule.mkQ (K0Submodule K d))
            (fun i : Fin d => Matrix.single i i (1 : K)) Finset.univ).symm
      _ = Submodule.mkQ (K0Submodule K d) (1 : Matrix (Fin d) (Fin d) K) := by
          rw [Matrix.sum_single_one]
      _ = 0 := by
          apply (Submodule.Quotient.mk_eq_zero (K0Submodule K d)).mpr
          refine ⟨1, 0, ?_, ?_⟩
          · intro i j hij
            rfl
          · simp only [one_smul, add_zero]

lemma counterTId_mem_Rn (hd : 1 ≤ d) :
    counterTId K d ∈ Rn (K := K) (A := CounterAlgebra K d) d := by
  refine Submodule.subset_span
    ⟨d, le_rfl, fun i => basisElem K d i, fun i => basisElem K d i,
      counterTId_products_zero K d, rfl⟩

lemma counterTId_matrixProj :
    matrixProj K d (counterTId K d) = (1 : Matrix (Fin d) (Fin d) K) := by
  unfold counterTId
  rw [map_sum]
  calc (∑ i : Fin d,
        matrixProj K d (basisElem K d i ⊗ₜ[K] basisElem K d i))
      = ∑ i : Fin d, Matrix.single i i (1 : K) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [matrixProj_tmul]
        exact outer_basisElem K d i i
    _ = (1 : Matrix (Fin d) (Fin d) K) := Matrix.sum_single_one

lemma counterTId_mem_ker :
    counterTId K d ∈ LinearMap.ker (mulMap (K := K) (A := CounterAlgebra K d)) := by
  rw [LinearMap.mem_ker]
  unfold counterTId
  rw [map_sum]
  simp only [mulMap_tmul]
  exact counterTId_products_zero K d

lemma counterTId_not_mem_Z2 (hd : 2 ≤ d) :
    counterTId K d ∉ Z2Algebra (K := K) (A := CounterAlgebra K d) := by
  intro hz
  rw [Z2Algebra_eq_comap_strictUpper (K := K) (d := d) hd] at hz
  have hproj : matrixProj K d (counterTId K d) ∈ strictUpperSubmodule K d :=
    Submodule.mem_comap.mp hz
  rw [counterTId_matrixProj] at hproj
  have hpos : 0 < d := lt_of_lt_of_le Nat.zero_lt_two hd
  let i0 : Fin d := ⟨0, hpos⟩
  have hdiag : (1 : Matrix (Fin d) (Fin d) K) i0 i0 = 0 := hproj i0 i0 le_rfl
  rw [Matrix.one_apply_eq] at hdiag
  exact one_ne_zero hdiag

/-- `R_d` equals `ker m` for `A_d = CounterAlgebra K d`. -/
lemma counter_Rn_self_eq_ker (hd : 1 ≤ d) :
    Rn (K := K) (A := CounterAlgebra K d) d =
      LinearMap.ker (mulMap (K := K) (A := CounterAlgebra K d)) := by
  classical
  apply le_antisymm (Rn_le_ker _)
  let U : Submodule K (Matrix (Fin d) (Fin d) K) :=
    Submodule.map (matrixProj K d)
      (Rn (K := K) (A := CounterAlgebra K d) d)
  have h1mem : (1 : Matrix (Fin d) (Fin d) K) ∈ U :=
    Submodule.mem_map.mpr ⟨counterTId K d, counterTId_mem_Rn K d hd,
      counterTId_matrixProj K d⟩
  have hone_le : oneMatrixSubmodule K d ≤ U := by
    rw [oneMatrixSubmodule, Submodule.span_le]
    intro T hT
    rw [Set.mem_singleton_iff] at hT
    subst T
    exact h1mem
  have hsingle_mem : ∀ i j : Fin d, i < j →
      Matrix.single i j (1 : K) ∈ U := by
    intro i j hij
    have hmemK0 : Matrix.single i j (1 : K) ∈ K0Submodule K d := by
      apply strictUpper_le_K0 K d
      intro a b hba
      rw [Matrix.single_apply]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        exact (not_le_of_gt hij hba).elim
      · rfl
    have hprod : basisElem K d i * basisElem K d j = 0 := by
      rw [basisElem_mul_basisElem]
      apply Prod.ext
      · rfl
      · exact (Submodule.Quotient.mk_eq_zero (K0Submodule K d)).mpr hmemK0
    have hR1 : basisElem K d i ⊗ₜ[K] basisElem K d j ∈
        Rn (K := K) (A := CounterAlgebra K d) 1 :=
      tmul_mem_Rn_one hprod
    have hRd : basisElem K d i ⊗ₜ[K] basisElem K d j ∈
        Rn (K := K) (A := CounterAlgebra K d) d :=
      Rn_mono hd hR1
    exact Submodule.mem_map.mpr ⟨_, hRd, by
      rw [matrixProj_tmul]
      exact outer_basisElem K d i j⟩
  have hup_le : strictUpperSubmodule K d ≤ U := by
    rw [strictUpper_eq_span_single K d, Submodule.span_le]
    rintro M ⟨i, j, hij, rfl⟩
    exact hsingle_mem i j hij
  have hK0_le : K0Submodule K d ≤ U := by
    rw [K0_eq_one_sup_strictUpper K d]
    exact sup_le hone_le hup_le
  intro t ht
  have hmemK0 : matrixProj K d t ∈ K0Submodule K d :=
    Submodule.mem_comap.mp ((ker_mulMap_eq_comap_K0 K d).symm ▸ ht)
  have hmemU := hK0_le hmemK0
  rw [Submodule.mem_map] at hmemU
  obtain ⟨s, hsRn, hEs⟩ := hmemU
  have hdiffker : t - s ∈ LinearMap.ker (matrixProj K d) := by
    rw [LinearMap.mem_ker, map_sub, hEs, sub_self]
  have hdiffZ : t - s ∈ Z2Algebra (K := K) (A := CounterAlgebra K d) :=
    ker_matrixProj_le_Z2 K d hdiffker
  have hdiffRn : t - s ∈ Rn (K := K) (A := CounterAlgebra K d) d :=
    Z2Algebra_le_Rn d hd hdiffZ
  have hsum := Submodule.add_mem (Rn (K := K) (A := CounterAlgebra K d) d) hdiffRn hsRn
  have heq : t - s + s = t := sub_add_cancel t s
  rwa [heq] at hsum

lemma counter_Rn_pred_le_Z2 (hd : 2 ≤ d) :
    Rn (K := K) (A := CounterAlgebra K d) (d - 1) ≤
      Z2Algebra (K := K) (A := CounterAlgebra K d) := by
  rcases lt_or_eq_of_le hd with hlt | heq
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd))
    have hdn : 2 ≤ n := Nat.lt_succ_iff.mp hlt
    have h := Rn_counter_le_Z2 K n hdn
    simpa only [Nat.add_sub_cancel] using h
  · subst d
    have h := Z2Algebra_eq_Rn_one (K := K) (A := CounterAlgebra K 2)
    have h1 : 2 - 1 = 1 := rfl
    rw [h1]
    exact le_of_eq h.symm

lemma counter_Rn_pred_ne_ker (hd : 2 ≤ d) :
    Rn (K := K) (A := CounterAlgebra K d) (d - 1) ≠
      LinearMap.ker (mulMap (K := K) (A := CounterAlgebra K d)) := by
  intro heq
  have hsub := counter_Rn_pred_le_Z2 K d hd
  have hmem : counterTId K d ∈
      Rn (K := K) (A := CounterAlgebra K d) (d - 1) := by
    rw [heq]
    exact counterTId_mem_ker K d
  exact counterTId_not_mem_Z2 K d hd (hsub hmem)

/-- `n0(CounterAlgebra K d) = d` for `d ≥ 2`. -/
theorem n0_counter_eq (hd : 2 ≤ d) :
    n0 (K := K) (A := CounterAlgebra K d) = d := by
  haveI : FiniteDimensional K (CounterAlgebra K d) := inferInstance
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hupper : n0 (K := K) (A := CounterAlgebra K d) ≤ d :=
    n0_le (K := K) (A := CounterAlgebra K d) hd1 (counter_Rn_self_eq_ker K d hd1)
  have hspec := n0_spec_fin (K := K) (A := CounterAlgebra K d)
  have hlower : d ≤ n0 (K := K) (A := CounterAlgebra K d) := by
    by_contra hnot
    have hlt : n0 (K := K) (A := CounterAlgebra K d) < d := Nat.lt_of_not_ge hnot
    have hlepred : n0 (K := K) (A := CounterAlgebra K d) ≤ d - 1 :=
      Nat.le_sub_one_of_lt hlt
    have hmono : Rn (K := K) (A := CounterAlgebra K d) (n0 (K := K) (A := CounterAlgebra K d)) ≤
        Rn (K := K) (A := CounterAlgebra K d) (d - 1) :=
      Rn_mono hlepred
    have hker_le : LinearMap.ker (mulMap (K := K) (A := CounterAlgebra K d)) ≤
        Rn (K := K) (A := CounterAlgebra K d) (d - 1) := by
      rw [← hspec.2]
      exact hmono
    have hZ := le_trans hker_le (counter_Rn_pred_le_Z2 K d hd)
    exact counterTId_not_mem_Z2 K d hd (hZ (counterTId_mem_ker K d))
  exact le_antisymm hupper hlower

/-- Equality case of `thm:two-step`: `CounterAlgebra K k` attains the bound and
has `n0 = k`. -/
theorem thm_two_step_equality (k : ℕ) (hk : 2 ≤ k) :
    n0 (K := K) (A := CounterAlgebra K k) = k ∧
      Module.finrank K (CounterAlgebra K k) = k + k * (k + 1) / 2 - 1 := by
  constructor
  · exact n0_counter_eq K k hk
  · exact finrank_CounterAlgebra K k (lt_of_lt_of_le Nat.zero_lt_two hk)

lemma counter_A3_zero (k : ℕ) :
    ∀ x y z : CounterAlgebra K k, x * y * z = 0 :=
  fun x y z => counter_mul_mul_eq_zero K k x y z

end CounterEquality

end TwoStep
end ZpdPapers

namespace Zpd
namespace PaperMinimalNonunital

/-- Paper wrapper for the conditional form of `thm:two-step` (item 8). -/
theorem paper_thm_two_step_conditional {K A : Type*} [Field K] [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA3 : ∀ x y z : A, x * y * z = 0)
    (hMatrixSpace : ZpdPapers.TwoStep.MatrixSpaceUpper K)
    {k : ℕ} (hk : 2 ≤ k) (hn0 : k ≤ ZpdPapers.n0 (K := K) (A := A)) :
    k + k * (k + 1) / 2 - 1 ≤ Module.finrank K A :=
  ZpdPapers.TwoStep.thm_two_step_conditional hA3 hMatrixSpace hk hn0

/-- Paper wrapper for the equality case of `thm:two-step` (item 8):
`A_k = CounterAlgebra K k` attains the bound with `n0(A_k) = k`. -/
theorem paper_thm_two_step_equality (K : Type*) [Field K] (k : ℕ) (hk : 2 ≤ k) :
    ZpdPapers.n0 (K := K) (A := ZpdPapers.CounterAlgebra K k) = k ∧
      Module.finrank K (ZpdPapers.CounterAlgebra K k) =
        k + k * (k + 1) / 2 - 1 :=
  ZpdPapers.TwoStep.thm_two_step_equality K k hk

end PaperMinimalNonunital
end Zpd


/-!
# The matrix-space extremal theorem (`thm:matrix-space`)

Candidate formalization for item 7 of `zpd-minimal-nonunital.tex`.
We define the rank-spread invariant `tau(S)` of a matrix subspace, prove the
extremal dimension theorem conditionally on the upper-bound half of Rubei's
affine rank theorem (recorded as `RubeiUpperBound`), and prove the lower-bound
construction `S_{w,k}` unconditionally using `lemma_rank_recall`.
-/

open scoped TensorProduct
open LinearMap BigOperators
open Research.Zpd ZpdPapers

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Zpd.PaperMinimalNonunital

section Tau

variable {K : Type*} [Field K] {w : ℕ}

/-- `tau(S)`: the least `n` such that `S` is spanned by its elements of matrix
rank at most `n`.  This is the paper's invariant `τ(S)`. -/
noncomputable def tau (S : Submodule K (Matrix (Fin w) (Fin w) K)) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, S = Submodule.span K
      {T : Matrix (Fin w) (Fin w) K | T ∈ S ∧ Matrix.rank T ≤ n} then
    Nat.find h
  else 0

lemma tau_exists (S : Submodule K (Matrix (Fin w) (Fin w) K)) :
    ∃ n : ℕ, S = Submodule.span K
      {T : Matrix (Fin w) (Fin w) K | T ∈ S ∧ Matrix.rank T ≤ n} := by
  refine ⟨w, ?_⟩
  have hset : {T : Matrix (Fin w) (Fin w) K | T ∈ S ∧ Matrix.rank T ≤ w} =
      (S : Set (Matrix (Fin w) (Fin w) K)) := by
    ext T
    constructor
    · rintro ⟨hT, _⟩
      exact hT
    · intro hT
      refine ⟨hT, ?_⟩
      calc T.rank ≤ Fintype.card (Fin w) := Matrix.rank_le_card_width T
        _ = w := Fintype.card_fin w
  rw [hset, Submodule.span_eq]

lemma tau_spec (S : Submodule K (Matrix (Fin w) (Fin w) K)) :
    S = Submodule.span K
      {T : Matrix (Fin w) (Fin w) K | T ∈ S ∧ Matrix.rank T ≤ tau S} := by
  classical
  unfold tau
  rw [dif_pos (tau_exists S)]
  exact Nat.find_spec (tau_exists S)

lemma tau_le {S : Submodule K (Matrix (Fin w) (Fin w) K)} {n : ℕ}
    (h : S = Submodule.span K
      {T : Matrix (Fin w) (Fin w) K | T ∈ S ∧ Matrix.rank T ≤ n}) :
    tau S ≤ n := by
  classical
  unfold tau
  rw [dif_pos (tau_exists S)]
  exact Nat.find_min' (tau_exists S) h

/-- If `S` is not spanned by its elements of rank at most `k-1`, then
`τ(S) ≥ k`. -/
lemma le_tau_of_not_span {S : Submodule K (Matrix (Fin w) (Fin w) K)} {k : ℕ}
    (hk : 1 ≤ k)
    (hnot : S ≠ Submodule.span K
      {T : Matrix (Fin w) (Fin w) K | T ∈ S ∧ Matrix.rank T ≤ k - 1}) :
    k ≤ tau S := by
  by_contra hlt
  have hlt' : tau S < k := Nat.lt_of_not_le hlt
  have hle : tau S ≤ k - 1 := Nat.le_sub_one_of_lt hlt'
  have hspec := tau_spec S
  have hsub : Submodule.span K
        {T : Matrix (Fin w) (Fin w) K | T ∈ S ∧ Matrix.rank T ≤ tau S} ≤
      Submodule.span K
        {T : Matrix (Fin w) (Fin w) K | T ∈ S ∧ Matrix.rank T ≤ k - 1} := by
    apply Submodule.span_mono
    rintro T ⟨hTS, hrank⟩
    exact ⟨hTS, le_trans hrank hle⟩
  have hSle : S ≤ Submodule.span K
      {T : Matrix (Fin w) (Fin w) K | T ∈ S ∧ Matrix.rank T ≤ k - 1} := by
    exact hspec.le.trans hsub
  have hsp_le : Submodule.span K
      {T : Matrix (Fin w) (Fin w) K | T ∈ S ∧ Matrix.rank T ≤ k - 1} ≤ S := by
    rw [Submodule.span_le]
    rintro T ⟨hTS, _⟩
    exact hTS
  exact hnot (le_antisymm hSle hsp_le)

end Tau


section TopLeftBlock

variable (K : Type*) [Field K]

/-- Restriction of a `w × w` matrix to its top-left `k × k` block, using
`Fin.castLE h : Fin k → Fin w`. -/
def topLeft {w k : ℕ} (h : k ≤ w) :
    Matrix (Fin w) (Fin w) K →ₗ[K] Matrix (Fin k) (Fin k) K where
  toFun T := Matrix.of fun i j => T (Fin.castLE h i) (Fin.castLE h j)
  map_add' T U := by
    ext i j
    rfl
  map_smul' c T := by
    ext i j
    rfl

@[simp] lemma topLeft_apply {w k : ℕ} (h : k ≤ w)
    (T : Matrix (Fin w) (Fin w) K) (i j : Fin k) :
    topLeft K h T i j = T (Fin.castLE h i) (Fin.castLE h j) := rfl

/-- Embedding of a `k × k` matrix into the top-left corner of a `w × w`
matrix, with all other entries zero. -/
noncomputable def padLeft {w k : ℕ} (h : k ≤ w)
    (B : Matrix (Fin k) (Fin k) K) : Matrix (Fin w) (Fin w) K :=
  Matrix.of fun i j =>
    if hlt : i.val < k ∧ j.val < k then
      B ⟨i.val, hlt.1⟩ ⟨j.val, hlt.2⟩
    else 0

@[simp] lemma padLeft_apply {w k : ℕ} (h : k ≤ w)
    (B : Matrix (Fin k) (Fin k) K) (i j : Fin w) :
    padLeft K h B i j =
      if hlt : i.val < k ∧ j.val < k then
        B ⟨i.val, hlt.1⟩ ⟨j.val, hlt.2⟩
      else 0 := rfl

lemma topLeft_padLeft {w k : ℕ} (h : k ≤ w)
    (B : Matrix (Fin k) (Fin k) K) :
    topLeft K h (padLeft K h B) = B := by
  ext i j
  simp only [topLeft_apply, padLeft_apply, Fin.val_castLE]
  rw [dif_pos ⟨i.isLt, j.isLt⟩]

lemma topLeft_surjective {w k : ℕ} (h : k ≤ w) :
    Function.Surjective (topLeft K h) := by
  intro B
  exact ⟨padLeft K h B, topLeft_padLeft K h B⟩

/-- The subspace `S_{w,k}` of `w × w` matrices whose top-left `k × k` block
lies in `K_0 = K I_k ⊕ n_+^{(k)}`. -/
noncomputable def topLeftK0 {w k : ℕ} (h : k ≤ w) :
    Submodule K (Matrix (Fin w) (Fin w) K) :=
  (K0Submodule K k).comap (topLeft K h)

@[simp] lemma mem_topLeftK0 {w k : ℕ} (h : k ≤ w)
    (T : Matrix (Fin w) (Fin w) K) :
    T ∈ topLeftK0 K h ↔ topLeft K h T ∈ K0Submodule K k := Iff.rfl

lemma padLeft_mem_topLeftK0 {w k : ℕ} (h : k ≤ w)
    {B : Matrix (Fin k) (Fin k) K} (hB : B ∈ K0Submodule K k) :
    padLeft K h B ∈ topLeftK0 K h := by
  rw [mem_topLeftK0, topLeft_padLeft]
  exact hB

lemma finrank_matrix_square (d : ℕ) :
    Module.finrank K (Matrix (Fin d) (Fin d) K) = d * d := by
  rw [Module.finrank_matrix]
  simp only [Fintype.card_fin, Module.finrank_self, mul_one]

lemma finrank_ker_topLeft {w k : ℕ} (h : k ≤ w) :
    Module.finrank K (LinearMap.ker (topLeft K h)) = w * w - k * k := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (topLeft K h)
  have hrange : LinearMap.range (topLeft K h) = ⊤ :=
    LinearMap.range_eq_top.mpr (topLeft_surjective K h)
  rw [hrange, finrank_top, finrank_matrix_square K k,
    finrank_matrix_square K w] at hrn
  -- hrn : k * k + finrank ker = w * w
  exact Nat.eq_sub_of_add_eq' hrn

noncomputable def topLeftRestrict {w k : ℕ} (h : k ≤ w) :
    topLeftK0 K h →ₗ[K] K0Submodule K k where
  toFun T := ⟨topLeft K h T.1, T.2⟩
  map_add' T U := by
    apply Subtype.ext
    exact map_add (topLeft K h) T.1 U.1
  map_smul' c T := by
    apply Subtype.ext
    exact map_smul (topLeft K h) c T.1

lemma topLeftRestrict_surjective {w k : ℕ} (h : k ≤ w) :
    Function.Surjective (topLeftRestrict K h) := by
  intro B
  refine ⟨⟨padLeft K h B.1, padLeft_mem_topLeftK0 K h B.2⟩, ?_⟩
  apply Subtype.ext
  exact topLeft_padLeft K h B.1

noncomputable def kerTopLeftRestrictEquiv {w k : ℕ} (h : k ≤ w) :
    LinearMap.ker (topLeftRestrict K h) ≃ₗ[K]
      LinearMap.ker (topLeft K h) where
  toFun x := ⟨x.1.1, by
    have hx : topLeftRestrict K h x.1 = 0 := x.2
    have hval := congrArg Subtype.val hx
    exact hval⟩
  invFun y := ⟨⟨y.1, by
      rw [mem_topLeftK0]
      have hy : topLeft K h y.1 = 0 := y.2
      rw [hy]
      exact (K0Submodule K k).zero_mem⟩, by
    apply Subtype.ext
    have hy : topLeft K h y.1 = 0 := y.2
    exact hy⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl
  map_add' x z := by
    apply Subtype.ext
    rfl
  map_smul' c x := by
    apply Subtype.ext
    rfl


lemma topLeftK0_arith (w k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ w) :
    1 + k * (k - 1) / 2 + (w * w - k * k) =
      w ^ 2 - (k + 1).choose 2 + 1 := by
  set A : ℕ := k * (k - 1) / 2
  set C : ℕ := (k + 1).choose 2
  have hA2 : 2 * A = k * (k - 1) := by
    dsimp only [A]
    exact div2_mul (k * (k - 1)) (Nat.even_mul_pred_self k)
  have hCeq : C = (k + 1) * k / 2 := by
    dsimp only [C]
    rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
  have hC2 : 2 * C = (k + 1) * k := by
    rw [hCeq]
    exact div2_mul ((k + 1) * k)
      (by simpa only [Nat.mul_comm] using Nat.even_mul_succ_self k)
  have hB : k * k = 2 * A + k := by
    have hk1 : k - 1 + 1 = k :=
      Nat.succ_pred_eq_of_pos (lt_of_lt_of_le Nat.zero_lt_one hk)
    calc k * k = k * (k - 1 + 1) := by rw [hk1]
      _ = k * (k - 1) + k * 1 := by rw [Nat.mul_add]
      _ = k * (k - 1) + k := by rw [Nat.mul_one]
      _ = 2 * A + k := by rw [hA2]
  have hB2 : k * k = A + C := by
    have h2eq : 2 * C = 2 * (A + k) := by
      calc 2 * C = (k + 1) * k := hC2
        _ = k * k + k := by rw [Nat.succ_mul]
        _ = (2 * A + k) + k := by rw [hB]
        _ = 2 * (A + k) := by ring
    have hCA : C = A + k := Nat.mul_left_cancel (by norm_num : 0 < 2) h2eq
    rw [hB, hCA]
    ring
  have hkk_le_ww : k * k ≤ w * w := Nat.mul_le_mul hkw hkw
  have hC_le_ww : C ≤ w * w := by
    have hle : 2 * C ≤ 2 * (w * w) := by
      rw [hC2]
      have h2w : 2 * (w * w) = w * w + w * w := by ring
      rw [h2w]
      nlinarith [hkw, hk]
    exact Nat.le_of_mul_le_mul_left hle (by norm_num : 0 < 2)
  have hYX : (w * w - C) = (w * w - k * k) + A := by
    apply Nat.add_right_cancel (m := C)
    calc (w * w - C) + C = w * w := Nat.sub_add_cancel hC_le_ww
      _ = (w * w - k * k) + k * k := (Nat.sub_add_cancel hkk_le_ww).symm
      _ = (w * w - k * k) + (A + C) := by rw [hB2]
      _ = ((w * w - k * k) + A) + C := by rw [Nat.add_assoc]
  rw [Nat.pow_two, hYX]
  ac_rfl

lemma finrank_topLeftK0 {w k : ℕ} (hk : 1 ≤ k) (h : k ≤ w) :
    Module.finrank K (topLeftK0 K h) = w ^ 2 - (k + 1).choose 2 + 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (topLeftRestrict K h)
  have hrange : LinearMap.range (topLeftRestrict K h) = ⊤ :=
    LinearMap.range_eq_top.mpr (topLeftRestrict_surjective K h)
  rw [hrange, finrank_top] at hrn
  have hkerfin : Module.finrank K (LinearMap.ker (topLeftRestrict K h)) =
      Module.finrank K (LinearMap.ker (topLeft K h)) :=
    (kerTopLeftRestrictEquiv K h).finrank_eq
  rw [hkerfin, finrank_ker_topLeft K h,
      finrank_K0 K k (lt_of_lt_of_le Nat.zero_lt_one hk)] at hrn
  calc Module.finrank K (topLeftK0 K h)
      = 1 + k * (k - 1) / 2 + (w * w - k * k) := hrn.symm
    _ = w ^ 2 - (k + 1).choose 2 + 1 := topLeftK0_arith w k hk h


lemma one_mem_K0Submodule (k : ℕ) :
    (1 : Matrix (Fin k) (Fin k) K) ∈ K0Submodule K k := by
  refine ⟨1, 0, ?_, ?_⟩
  · intro i j hij
    rfl
  · simp only [one_smul, add_zero]

/-- Lower-bound half of `thm:matrix-space`: the explicit subspace `S_{w,k}` has
`τ(S_{w,k}) ≥ k`. -/
lemma matrixSpaceLower_tau {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w) :
    k ≤ tau (topLeftK0 K hkw) := by
  have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk
  let i0 : Fin k := ⟨0, hkpos⟩
  let idx : Fin w := Fin.castLE hkw i0
  let F : Matrix (Fin w) (Fin w) K →ₗ[K] K :=
    { toFun := fun T => T idx idx
      map_add' := by intro T U; rfl
      map_smul' := by intro c T; rfl }
  have hF_gen : ∀ T : Matrix (Fin w) (Fin w) K,
      T ∈ topLeftK0 K hkw → Matrix.rank T ≤ k - 1 → F T = 0 := by
    intro T hTS hrank
    have hK0 : topLeft K hkw T ∈ K0Submodule K k := by
      rw [mem_topLeftK0] at hTS
      exact hTS
    have hsub : topLeft K hkw T =
        T.submatrix (Fin.castLE hkw) (Fin.castLE hkw) := rfl
    have hrankTL : (topLeft K hkw T).rank ≤ T.rank := by
      rw [hsub]
      exact Matrix.rank_submatrix_le T
        (Fin.castLE hkw) (Fin.castLE hkw)
    have hrank_le : (topLeft K hkw T).rank ≤ k - 1 := le_trans hrankTL hrank
    have hUpper : topLeft K hkw T ∈ strictUpperSubmodule K k :=
      lemma_rank_recall K k hK0 hrank_le
    have hzero : topLeft K hkw T i0 i0 = 0 := hUpper i0 i0 le_rfl
    change T idx idx = 0
    rw [← topLeft_apply K hkw T i0 i0]
    exact hzero
  apply le_tau_of_not_span (hk := hk)
  intro hEq
  let Tid : Matrix (Fin w) (Fin w) K :=
    padLeft K hkw (1 : Matrix (Fin k) (Fin k) K)
  have hTidS : Tid ∈ topLeftK0 K hkw :=
    padLeft_mem_topLeftK0 K hkw (one_mem_K0Submodule K k)
  have hFtid : F Tid = 1 := by
    have htop : topLeft K hkw Tid i0 i0 = 1 := by
      rw [topLeft_padLeft]
      exact Matrix.one_apply_eq i0
    change Tid idx idx = 1
    rw [← topLeft_apply K hkw Tid i0 i0]
    exact htop
  have hF_zero_on_span : Submodule.span K
      {T : Matrix (Fin w) (Fin w) K |
        T ∈ topLeftK0 K hkw ∧ Matrix.rank T ≤ k - 1} ≤ LinearMap.ker F := by
    rw [Submodule.span_le]
    rintro T ⟨hTS, hrank⟩
    change F T = 0
    exact hF_gen T hTS hrank
  have hTid_span : Tid ∈ Submodule.span K
      {T : Matrix (Fin w) (Fin w) K |
        T ∈ topLeftK0 K hkw ∧ Matrix.rank T ≤ k - 1} := by
    rw [← hEq]
    exact hTidS
  have hzero : F Tid = 0 := hF_zero_on_span hTid_span
  rw [hFtid] at hzero
  exact one_ne_zero hzero

end TopLeftBlock


section CodimOne

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Any proper inclusion of finite-dimensional subspaces admits a codimension-one
subspace between them, with an explicit point outside. -/
lemma exists_codim_one_containing {U S : Submodule K V} (hUS : U < S) :
    ∃ (H : Submodule K V) (x0 : V), U ≤ H ∧ H ≤ S ∧
      Module.finrank K H + 1 = Module.finrank K S ∧ x0 ∈ S ∧ x0 ∉ H := by
  classical
  rcases exists_mem_notMem_of_lt hUS with ⟨v, hvS, hvU⟩
  rcases Submodule.exists_le_ker_of_notMem (p := U) hvU with ⟨F, hFv, hUker⟩
  let H : Submodule K V := S ⊓ LinearMap.ker F
  refine ⟨H, v, ?_, ?_, ?_, hvS, ?_⟩
  · exact le_inf hUS.le hUker
  · exact inf_le_left
  · let g : S →ₗ[K] K := F.comp S.subtype
    have hg_ne : g ≠ 0 := by
      intro hg0
      have hval : g ⟨v, hvS⟩ = F v := rfl
      rw [hg0] at hval
      change (0 : S →ₗ[K] K) ⟨v, hvS⟩ = F v at hval
      rw [LinearMap.zero_apply] at hval
      exact hFv hval.symm
    have hmap : (LinearMap.ker g).map S.subtype = H := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y.2, ?_⟩
        change F y.1 = 0
        have hy' : g y = 0 := hy
        exact hy'
      · rintro ⟨hxS, hxker⟩
        refine ⟨⟨x, hxS⟩, ?_, rfl⟩
        change F x = 0
        exact hxker
    have hrank := Module.Dual.finrank_ker_add_one_of_ne_zero hg_ne
    have hfin : Module.finrank K H + 1 = Module.finrank K S := by
      rw [← hmap, Submodule.finrank_map_subtype_eq]
      exact hrank
    exact hfin
  · intro hvH
    have hvker : F v = 0 := hvH.2
    exact hFv hvker

end CodimOne

section Rubei

universe u

/-- The upper-bound half of Rubei's affine rank theorem (`thm:rubei`): an
affine subspace of `m × n` matrices of dimension `d` whose elements all have
rank at least `s` satisfies `d ≤ mn - C(s+1,2)`. -/
def RubeiUpperBound : Prop :=
  ∀ (K : Type u) [Field K] (m n s : ℕ), s ≤ min m n →
    ∀ S : AffineSubspace K (Matrix (Fin m) (Fin n) K),
      (S : Set (Matrix (Fin m) (Fin n) K)).Nonempty →
      (∀ M ∈ S, s ≤ Matrix.rank M) →
      Module.finrank K S.direction ≤ m * n - (s + 1).choose 2

/-- The lower-bound (existence) half of Rubei's affine rank theorem. -/
def RubeiLowerBound : Prop :=
  ∀ (K : Type u) [Field K] (m n s : ℕ), s ≤ min m n →
    ∃ S : AffineSubspace K (Matrix (Fin m) (Fin n) K),
      (S : Set (Matrix (Fin m) (Fin n) K)).Nonempty ∧
      (∀ M ∈ S, s ≤ Matrix.rank M) ∧
      Module.finrank K S.direction = m * n - (s + 1).choose 2

/-- The full affine rank theorem of Rubei / de Seguins Pazzis. -/
def RubeiAffineRankBound : Prop := RubeiUpperBound.{u} ∧ RubeiLowerBound.{u}

/-- Upper-bound half of `thm:matrix-space`, conditional on Rubei's affine
rank theorem. -/
theorem matrix_space_upper (hR : RubeiUpperBound.{u})
    {K : Type u} [Field K] {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w)
    (S : Submodule K (Matrix (Fin w) (Fin w) K)) (htau : k ≤ tau S) :
    Module.finrank K S ≤ w ^ 2 - (k + 1).choose 2 + 1 := by
  classical
  let U : Submodule K (Matrix (Fin w) (Fin w) K) :=
    Submodule.span K {T : Matrix (Fin w) (Fin w) K |
      T ∈ S ∧ Matrix.rank T ≤ k - 1}
  have hUle : U ≤ S := by
    rw [Submodule.span_le]
    rintro T ⟨hTS, _⟩
    exact hTS
  have hUne : U ≠ S := by
    intro hEq
    have hSspan : S = Submodule.span K {T : Matrix (Fin w) (Fin w) K |
        T ∈ S ∧ Matrix.rank T ≤ k - 1} := hEq.symm
    have htau_le : tau S ≤ k - 1 := tau_le hSspan
    have hcontra : k ≤ k - 1 := le_trans htau htau_le
    have hklt : k - 1 < k :=
      Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one hk) Nat.one_pos
    exact (Nat.not_le_of_gt hklt) hcontra
  have hUlt : U < S := lt_of_le_of_ne hUle hUne
  obtain ⟨H, x0, hUH, hHS, hfinH, hx0S, hx0H⟩ :=
    exists_codim_one_containing hUlt
  let Saff : AffineSubspace K (Matrix (Fin w) (Fin w) K) :=
    AffineSubspace.mk' x0 H
  have hne : (Saff : Set (Matrix (Fin w) (Fin w) K)).Nonempty := by
    refine ⟨x0, ?_⟩
    change x0 ∈ AffineSubspace.mk' x0 H
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_self]
    exact H.zero_mem
  have hrank : ∀ M ∈ Saff, k ≤ Matrix.rank M := by
    intro M hM
    change M ∈ AffineSubspace.mk' x0 H at hM
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hM
    have hdiff : M - x0 ∈ H := hM
    have hMeq : M = x0 + (M - x0) := by abel
    have hMS : M ∈ S := by
      rw [hMeq]
      exact S.add_mem hx0S (hHS hdiff)
    have hnotle : ¬ Matrix.rank M ≤ k - 1 := by
      intro hr
      have hMU : M ∈ U := Submodule.subset_span ⟨hMS, hr⟩
      have hMH : M ∈ H := hUH hMU
      have hx0_in_H : x0 ∈ H := by
        have hm := H.sub_mem hMH hdiff
        have hsub : M - (M - x0) = x0 := by abel
        rwa [hsub] at hm
      exact hx0H hx0_in_H
    have hlt : k - 1 < Matrix.rank M := Nat.lt_of_not_le hnotle
    have hkpred : k - 1 + 1 = k :=
      Nat.succ_pred_eq_of_pos (lt_of_lt_of_le Nat.zero_lt_one hk)
    rw [← hkpred]
    exact Nat.succ_le_of_lt hlt
  have hRb := hR K w w k (le_min hkw hkw) Saff hne hrank
  have hdir : Saff.direction = H := by
    change (AffineSubspace.mk' x0 H).direction = H
    exact AffineSubspace.direction_mk' x0 H
  rw [hdir] at hRb
  calc Module.finrank K S = Module.finrank K H + 1 := hfinH.symm
    _ ≤ (w * w - (k + 1).choose 2) + 1 := Nat.add_le_add_right hRb 1
    _ = w ^ 2 - (k + 1).choose 2 + 1 := by rw [Nat.pow_two]


/-- Lower-bound half of `thm:matrix-space`, unconditional: the explicit
subspace `S_{w,k}` attains the extremal dimension and has `τ(S_{w,k}) ≥ k`. -/
theorem matrix_space_lower {K : Type*} [Field K] {w k : ℕ}
    (hk : 1 ≤ k) (hkw : k ≤ w) :
    ∃ S : Submodule K (Matrix (Fin w) (Fin w) K),
      k ≤ tau S ∧ Module.finrank K S = w ^ 2 - (k + 1).choose 2 + 1 := by
  refine ⟨topLeftK0 K hkw, ?_, ?_⟩
  · exact matrixSpaceLower_tau K hk hkw
  · exact finrank_topLeftK0 K hk hkw

/-- `thm:matrix-space`, conditional on the upper-bound half of Rubei's affine
rank theorem: for `1 ≤ k ≤ w`, the maximum dimension of `S ≤ M_w(K)` with
`τ(S) ≥ k` is `w^2 - C(k+1,2) + 1`. -/
theorem matrix_space_max_of_rubei (hR : RubeiUpperBound.{u})
    {K : Type u} [Field K] {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w) :
    (∃ S : Submodule K (Matrix (Fin w) (Fin w) K),
      k ≤ tau S ∧ Module.finrank K S = w ^ 2 - (k + 1).choose 2 + 1) ∧
    (∀ S : Submodule K (Matrix (Fin w) (Fin w) K), k ≤ tau S →
      Module.finrank K S ≤ w ^ 2 - (k + 1).choose 2 + 1) := by
  constructor
  · exact matrix_space_lower hk hkw
  · intro S hS
    exact matrix_space_upper hR hk hkw S hS

/-! ### Rectangular top-left blocks and a proof of the lower half of Rubei's theorem -/

section RubeiLowerProof

variable (K : Type u) [Field K]

/-- Restriction of an `m × n` matrix to its top-left `s × s` block. -/
def topLeftRect {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n) :
    Matrix (Fin m) (Fin n) K →ₗ[K] Matrix (Fin s) (Fin s) K where
  toFun T := Matrix.of fun i j => T (Fin.castLE hsm i) (Fin.castLE hsn j)
  map_add' T U := by
    ext i j
    rfl
  map_smul' c T := by
    ext i j
    rfl

@[simp] lemma topLeftRect_apply {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n)
    (T : Matrix (Fin m) (Fin n) K) (i j : Fin s) :
    topLeftRect K hsm hsn T i j = T (Fin.castLE hsm i) (Fin.castLE hsn j) := rfl

/-- Embedding of an `s × s` matrix into the top-left corner of an `m × n`
matrix. -/
noncomputable def padLeftRect {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n)
    (B : Matrix (Fin s) (Fin s) K) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j =>
    if hlt : i.val < s ∧ j.val < s then
      B ⟨i.val, hlt.1⟩ ⟨j.val, hlt.2⟩
    else 0

@[simp] lemma padLeftRect_apply {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n)
    (B : Matrix (Fin s) (Fin s) K) (i : Fin m) (j : Fin n) :
    padLeftRect K hsm hsn B i j =
      if hlt : i.val < s ∧ j.val < s then
        B ⟨i.val, hlt.1⟩ ⟨j.val, hlt.2⟩
      else 0 := rfl

lemma topLeftRect_padLeftRect {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n)
    (B : Matrix (Fin s) (Fin s) K) :
    topLeftRect K hsm hsn (padLeftRect K hsm hsn B) = B := by
  ext i j
  simp only [topLeftRect_apply, padLeftRect_apply, Fin.val_castLE]
  rw [dif_pos ⟨i.isLt, j.isLt⟩]

lemma topLeftRect_surjective {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n) :
    Function.Surjective (topLeftRect K hsm hsn) := by
  intro B
  exact ⟨padLeftRect K hsm hsn B, topLeftRect_padLeftRect K hsm hsn B⟩

/-- Rectangular version of `S_{m,n,s}`: matrices whose top-left `s × s`
block is strictly upper triangular. -/
noncomputable def rectUpperSpace {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n) :
    Submodule K (Matrix (Fin m) (Fin n) K) :=
  (strictUpperSubmodule K s).comap (topLeftRect K hsm hsn)

@[simp] lemma mem_rectUpperSpace {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n)
    (T : Matrix (Fin m) (Fin n) K) :
    T ∈ rectUpperSpace K hsm hsn ↔
      topLeftRect K hsm hsn T ∈ strictUpperSubmodule K s := Iff.rfl

lemma padLeftRect_mem_rectUpperSpace {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n)
    {B : Matrix (Fin s) (Fin s) K} (hB : B ∈ strictUpperSubmodule K s) :
    padLeftRect K hsm hsn B ∈ rectUpperSpace K hsm hsn := by
  rw [mem_rectUpperSpace, topLeftRect_padLeftRect]
  exact hB

lemma finrank_matrix_rect (m n : ℕ) :
    Module.finrank K (Matrix (Fin m) (Fin n) K) = m * n := by
  rw [Module.finrank_matrix]
  simp only [Fintype.card_fin, Module.finrank_self, mul_one]

lemma finrank_ker_topLeftRect {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n) :
    Module.finrank K (LinearMap.ker (topLeftRect K hsm hsn)) = m * n - s * s := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (topLeftRect K hsm hsn)
  have hrange : LinearMap.range (topLeftRect K hsm hsn) = ⊤ :=
    LinearMap.range_eq_top.mpr (topLeftRect_surjective K hsm hsn)
  rw [hrange, finrank_top, finrank_matrix_rect K s s,
    finrank_matrix_rect K m n] at hrn
  exact Nat.eq_sub_of_add_eq' hrn

noncomputable def topLeftRectRestrict {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n) :
    rectUpperSpace K hsm hsn →ₗ[K] strictUpperSubmodule K s where
  toFun T := ⟨topLeftRect K hsm hsn T.1, T.2⟩
  map_add' T U := by
    apply Subtype.ext
    exact map_add (topLeftRect K hsm hsn) T.1 U.1
  map_smul' c T := by
    apply Subtype.ext
    exact map_smul (topLeftRect K hsm hsn) c T.1

lemma topLeftRectRestrict_surjective {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n) :
    Function.Surjective (topLeftRectRestrict K hsm hsn) := by
  intro B
  refine ⟨⟨padLeftRect K hsm hsn B.1,
    padLeftRect_mem_rectUpperSpace K hsm hsn B.2⟩, ?_⟩
  apply Subtype.ext
  exact topLeftRect_padLeftRect K hsm hsn B.1

noncomputable def kerTopLeftRectRestrictEquiv {m n s : ℕ}
    (hsm : s ≤ m) (hsn : s ≤ n) :
    LinearMap.ker (topLeftRectRestrict K hsm hsn) ≃ₗ[K]
      LinearMap.ker (topLeftRect K hsm hsn) where
  toFun x := ⟨x.1.1, by
    have hx : topLeftRectRestrict K hsm hsn x.1 = 0 := x.2
    have hval := congrArg Subtype.val hx
    exact hval⟩
  invFun y := ⟨⟨y.1, by
      rw [mem_rectUpperSpace]
      have hy : topLeftRect K hsm hsn y.1 = 0 := y.2
      rw [hy]
      exact (strictUpperSubmodule K s).zero_mem⟩, by
    apply Subtype.ext
    have hy : topLeftRect K hsm hsn y.1 = 0 := y.2
    exact hy⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl
  map_add' x z := by
    apply Subtype.ext
    rfl
  map_smul' c x := by
    apply Subtype.ext
    rfl

lemma rubeiLower_arith (m n s : ℕ) (hsm : s ≤ m) (hsn : s ≤ n) :
    s * (s - 1) / 2 + (m * n - s * s) = m * n - (s + 1).choose 2 := by
  set A : ℕ := s * (s - 1) / 2
  set C : ℕ := (s + 1).choose 2
  have hA2 : 2 * A = s * (s - 1) := by
    dsimp only [A]
    exact div2_mul (s * (s - 1)) (Nat.even_mul_pred_self s)
  have hCeq : C = (s + 1) * s / 2 := by
    dsimp only [C]
    rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
  have hC2 : 2 * C = (s + 1) * s := by
    rw [hCeq]
    exact div2_mul ((s + 1) * s)
      (by simpa only [Nat.mul_comm] using Nat.even_mul_succ_self s)
  have hB : s * s = 2 * A + s := by
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · subst s
      dsimp only [A]
    · have hk : 1 ≤ s := Nat.succ_le_of_lt hspos
      have hk1 : s - 1 + 1 = s := Nat.succ_pred_eq_of_pos hspos
      calc s * s = s * (s - 1 + 1) := by rw [hk1]
        _ = s * (s - 1) + s * 1 := by rw [Nat.mul_add]
        _ = s * (s - 1) + s := by rw [Nat.mul_one]
        _ = 2 * A + s := by rw [hA2]
  have hB2 : s * s = A + C := by
    have h2eq : 2 * C = 2 * (A + s) := by
      calc 2 * C = (s + 1) * s := hC2
        _ = s * s + s := by rw [Nat.succ_mul]
        _ = (2 * A + s) + s := by rw [hB]
        _ = 2 * (A + s) := by ring
    have hCA : C = A + s := Nat.mul_left_cancel (by norm_num : 0 < 2) h2eq
    rw [hB, hCA]
    ring
  have hss_le_mn : s * s ≤ m * n := Nat.mul_le_mul hsm hsn
  have hC_le_ss : C ≤ s * s := by
    rw [hB2]
    exact Nat.le_add_left C A
  have hC_le_mn : C ≤ m * n := le_trans hC_le_ss hss_le_mn
  have hsub : (m * n - C) = (m * n - s * s) + A := by
    apply Nat.add_right_cancel (m := C)
    calc (m * n - C) + C = m * n := Nat.sub_add_cancel hC_le_mn
      _ = (m * n - s * s) + s * s := (Nat.sub_add_cancel hss_le_mn).symm
      _ = (m * n - s * s) + (A + C) := by rw [hB2]
      _ = ((m * n - s * s) + A) + C := by rw [Nat.add_assoc]
  rw [hsub]
  ac_rfl

lemma finrank_rectUpperSpace {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n) :
    Module.finrank K (rectUpperSpace K hsm hsn) = m * n - (s + 1).choose 2 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (topLeftRectRestrict K hsm hsn)
  have hrange : LinearMap.range (topLeftRectRestrict K hsm hsn) = ⊤ :=
    LinearMap.range_eq_top.mpr (topLeftRectRestrict_surjective K hsm hsn)
  rw [hrange, finrank_top] at hrn
  have hkerfin : Module.finrank K (LinearMap.ker (topLeftRectRestrict K hsm hsn)) =
      Module.finrank K (LinearMap.ker (topLeftRect K hsm hsn)) :=
    (kerTopLeftRectRestrictEquiv K hsm hsn).finrank_eq
  rw [hkerfin, finrank_ker_topLeftRect K hsm hsn, finrank_strictUpper K s] at hrn
  calc Module.finrank K (rectUpperSpace K hsm hsn)
      = s * (s - 1) / 2 + (m * n - s * s) := hrn.symm
    _ = m * n - (s + 1).choose 2 := rubeiLower_arith m n s hsm hsn

/-- Lower-bound half of Rubei's affine rank theorem, proved unconditionally
by the explicit top-left unipotent construction. -/
theorem rubei_lower_bound : RubeiLowerBound.{u} := by
  intro K _ m n s hle
  have hsm : s ≤ m := le_trans hle (min_le_left m n)
  have hsn : s ≤ n := le_trans hle (min_le_right m n)
  let V : Submodule K (Matrix (Fin m) (Fin n) K) := rectUpperSpace K hsm hsn
  let T0 : Matrix (Fin m) (Fin n) K :=
    padLeftRect K hsm hsn (1 : Matrix (Fin s) (Fin s) K)
  let Saff : AffineSubspace K (Matrix (Fin m) (Fin n) K) :=
    AffineSubspace.mk' T0 V
  refine ⟨Saff, ?_, ?_, ?_⟩
  · refine ⟨T0, ?_⟩
    change T0 ∈ AffineSubspace.mk' T0 V
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_self]
    exact V.zero_mem
  · intro M hM
    change M ∈ AffineSubspace.mk' T0 V at hM
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hM
    have hdiff : M - T0 ∈ V := hM
    have hMeq : M = T0 + (M - T0) := by abel
    have htop : topLeftRect K hsm hsn M =
        (1 : Matrix (Fin s) (Fin s) K) + topLeftRect K hsm hsn (M - T0) := by
      calc topLeftRect K hsm hsn M
          = topLeftRect K hsm hsn (T0 + (M - T0)) :=
            congrArg (topLeftRect K hsm hsn) hMeq
        _ = topLeftRect K hsm hsn T0 + topLeftRect K hsm hsn (M - T0) :=
            map_add (topLeftRect K hsm hsn) T0 (M - T0)
        _ = (1 : Matrix (Fin s) (Fin s) K) + topLeftRect K hsm hsn (M - T0) :=
            by rw [topLeftRect_padLeftRect]
    have hupper : topLeftRect K hsm hsn (M - T0) ∈ strictUpperSubmodule K s := by
      have hV := hdiff
      rw [mem_rectUpperSpace] at hV
      exact hV
    have htri : (topLeftRect K hsm hsn M).IsUpperTriangular := by
      intro i j hji
      rw [htop, Matrix.add_apply]
      have hu : topLeftRect K hsm hsn (M - T0) i j = 0 :=
        hupper i j (le_of_lt hji)
      have hne : i ≠ j := ne_of_gt hji
      simp only [Matrix.one_apply, if_neg hne, zero_add, hu, add_zero]
    have hdiag : ∀ i : Fin s, (topLeftRect K hsm hsn M) i i = 1 := by
      intro i
      rw [htop, Matrix.add_apply]
      have hu : topLeftRect K hsm hsn (M - T0) i i = 0 :=
        hupper i i le_rfl
      simp only [Matrix.one_apply_eq, hu, add_zero]
    have hdet : (topLeftRect K hsm hsn M).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular htri]
      apply Finset.prod_eq_one
      intro i hi
      exact hdiag i
    have hdet_ne : (topLeftRect K hsm hsn M).det ≠ 0 := by
      rw [hdet]
      exact one_ne_zero
    have hrank_block : (topLeftRect K hsm hsn M).rank = s := by
      rw [Matrix.rank_of_det_ne_zero hdet_ne, Fintype.card_fin]
    have hsub : topLeftRect K hsm hsn M =
        M.submatrix (Fin.castLE hsm) (Fin.castLE hsn) := rfl
    have hrank_le : (topLeftRect K hsm hsn M).rank ≤ M.rank := by
      rw [hsub]
      exact Matrix.rank_submatrix_le M
        (Fin.castLE hsm) (Fin.castLE hsn)
    rw [← hrank_block]
    exact hrank_le
  · have hdir : Saff.direction = V := by
      change (AffineSubspace.mk' T0 V).direction = V
      exact AffineSubspace.direction_mk' T0 V
    rw [hdir]
    exact finrank_rectUpperSpace K hsm hsn

end RubeiLowerProof

/-- The full affine rank theorem of Rubei becomes available once the upper
bound `RubeiUpperBound` is supplied. -/
theorem rubei_affineRankBound_of_upper (h : RubeiUpperBound.{u}) :
    RubeiAffineRankBound.{u} :=
  ⟨h, rubei_lower_bound⟩

/-- `thm:matrix-space`, conditional on the full affine rank bound of Rubei. -/
theorem matrix_space_max_of_rubei_bound (hR : RubeiAffineRankBound.{u})
    {K : Type u} [Field K] {w k : ℕ} (hk : 1 ≤ k) (hkw : k ≤ w) :
    (∃ S : Submodule K (Matrix (Fin w) (Fin w) K),
      k ≤ tau S ∧ Module.finrank K S = w ^ 2 - (k + 1).choose 2 + 1) ∧
    (∀ S : Submodule K (Matrix (Fin w) (Fin w) K), k ≤ tau S →
      Module.finrank K S ≤ w ^ 2 - (k + 1).choose 2 + 1) :=
  matrix_space_max_of_rubei hR.1 hk hkw

end Rubei

end Zpd.PaperMinimalNonunital

/-! ## Axiom audit -/


/-!
# Rubei's affine rank theorem

This module formalizes the affine rank lower-bound theorem of de Seguins Pazzis
(quoted as Theorem 9 in Rubei's survey and as Theorem `thm:rubei` in
`papers/zpd-minimal-nonunital.tex`):

> For a field `K` and integers `s ≤ min m n`, the maximal dimension of an
> affine subspace of `K^{m×n}` all of whose elements have rank at least `s`
> is `m*n - C(s+1, 2)`.

The proof follows de Seguins Pazzis's paper "On the matrices of given rank in a
large subspace" (Linear Algebra Appl. 435 (2011), 137--141).  The key auxiliary
result is the generalized Gerstenhaber theorem: every linear subspace of
`M_k(K)` whose elements have no nonzero eigenvalue in `K` has dimension at most
`k(k-1)/2`.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ZpdMinimalRubei

variable {K : Type*} [Field K]

/-- `n × n` matrices over `K`. -/
abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K

/-- A matrix has no nonzero eigenvalue in `K`. -/
def OnlyZeroEigenvalue {n : ℕ} (M : Mat K n) : Prop :=
  ∀ (a : K) (v : Fin n → K), v ≠ 0 → M.mulVec v = a • v → a = 0

/-- All rows of `M` except possibly row `i` vanish. -/
def OnlyRow {n : ℕ} (i : Fin n) (M : Mat K n) : Prop :=
  ∀ j : Fin n, j ≠ i → M j = 0

/-! ## Permutation conjugation -/

/-- Conjugation by a permutation of the index set (reindexing rows and columns). -/
def permConjEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Mat K n ≃ₗ[K] Mat K n where
  toFun M i j := M (σ.symm i) (σ.symm j)
  invFun M i j := M (σ i) (σ j)
  left_inv := by
    intro M
    ext i j
    simp only [Equiv.symm_apply_apply]
  right_inv := by
    intro M
    ext i j
    simp only [Equiv.apply_symm_apply]
  map_add' := by
    intro M N
    ext i j
    rfl
  map_smul' := by
    intro c M
    ext i j
    rfl

@[simp] lemma permConjEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Mat K n) (i j : Fin n) :
    permConjEquiv σ M i j = M (σ.symm i) (σ.symm j) := rfl

lemma permConjEquiv_single {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a b : Fin n) (c : K) :
    permConjEquiv σ (Matrix.single a b c) = Matrix.single (σ a) (σ b) c := by
  ext i j
  rw [permConjEquiv_apply, Matrix.single_apply, Matrix.single_apply]
  have e1 : a = σ.symm i ↔ σ a = i := by
    rw [eq_comm, Equiv.symm_apply_eq, eq_comm]
  have e2 : b = σ.symm j ↔ σ b = j := by
    rw [eq_comm, Equiv.symm_apply_eq, eq_comm]
  have hc : (a = σ.symm i ∧ b = σ.symm j) ↔ (σ a = i ∧ σ b = j) :=
    and_congr e1 e2
  by_cases h : σ a = i ∧ σ b = j
  · have h' : a = σ.symm i ∧ b = σ.symm j := hc.mpr h
    simp [h, h']
  · have h' : ¬ (a = σ.symm i ∧ b = σ.symm j) := fun hh => h (hc.mp hh)
    simp [h, h']

lemma row_permConj_eq_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Mat K n) (i : Fin n) :
    (permConjEquiv σ M) i = 0 ↔ M (σ.symm i) = 0 := by
  constructor
  · intro h
    funext j
    have h' := congrFun h (σ j)
    simpa using h'
  · intro h
    funext j
    have h' := congrFun h (σ.symm j)
    simpa using h'

lemma onlyRow_permConj_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Mat K n) (i : Fin n) :
    OnlyRow (σ i) (permConjEquiv σ M) ↔ OnlyRow i M := by
  constructor
  · intro h j hj
    have hrow := h (σ j)
    have hne : σ j ≠ σ i := by
      intro heq
      exact hj (σ.injective heq)
    have hz := hrow hne
    rw [row_permConj_eq_zero_iff] at hz
    simpa using hz
  · intro h j hj
    rw [row_permConj_eq_zero_iff]
    apply h
    intro heq
    apply hj
    have := congrArg σ heq
    simpa using this

lemma onlyZeroEigenvalue_permConj_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Mat K n) :
    OnlyZeroEigenvalue (permConjEquiv σ M) ↔ OnlyZeroEigenvalue M := by
  constructor
  · intro h a w hw hmw
    let v : Fin n → K := fun i => w (σ.symm i)
    have hv : v ≠ 0 := by
      intro hv0
      apply hw
      funext k
      have := congrFun hv0 (σ k)
      simpa [v] using this
    have hNv : permConjEquiv σ M *ᵥ v = a • v := by
      funext i
      simp only [Matrix.mulVec, dotProduct, permConjEquiv_apply, Pi.smul_apply, smul_eq_mul]
      -- reindex the sum by σ.symm
      calc (∑ j : Fin n, M (σ.symm i) (σ.symm j) * v j)
          = ∑ j : Fin n, M (σ.symm i) (σ.symm j) * w (σ.symm j) := by
              simp only [v]
        _ = ∑ k : Fin n, M (σ.symm i) k * w k := by
              refine Fintype.sum_equiv σ.symm _ _ ?_
              intro j
              simp only [Equiv.symm_apply_apply]
        _ = (M *ᵥ w) (σ.symm i) := rfl
        _ = (a • w) (σ.symm i) := by rw [hmw]
        _ = a * v i := by simp [v, Pi.smul_apply, smul_eq_mul]
    exact h a v hv hNv
  · intro h a v hv hNv
    let w : Fin n → K := fun k => v (σ k)
    have hw : w ≠ 0 := by
      intro hw0
      apply hv
      funext i
      have := congrFun hw0 (σ.symm i)
      simpa [w] using this
    have hMw : M *ᵥ w = a • w := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      have h' := congrFun hNv (σ i)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        permConjEquiv_apply, Equiv.symm_apply_apply] at h'
      calc (∑ j : Fin n, M i j * w j)
          = ∑ j : Fin n, M i j * v (σ j) := rfl
        _ = ∑ x : Fin n, M i (σ.symm x) * v x := by
              refine Fintype.sum_equiv σ (fun j => M i j * v (σ j))
                (fun x => M i (σ.symm x) * v x) ?_
              intro j
              simp only [Equiv.symm_apply_apply]
        _ = a * v (σ i) := h'
        _ = a * w i := rfl
    exact h a w hw hMw

/-! ## Deleting the last row and column -/

/-- Delete the last row and the last column. -/
def topLeftLinear (n : ℕ) : Mat K (n + 1) →ₗ[K] Mat K n where
  toFun M i j := M i.castSucc j.castSucc
  map_add' := by intro M N; ext i j; rfl
  map_smul' := by intro c M; ext i j; rfl

@[simp] lemma topLeftLinear_apply (n : ℕ) (M : Mat K (n + 1)) (i j : Fin n) :
    topLeftLinear (K := K) n M i j = M i.castSucc j.castSucc := rfl

/-- Matrices in `V` whose last row is zero. -/
def lastRowZeroSubmodule (n : ℕ) (V : Submodule K (Mat K (n + 1))) :
    Submodule K (Mat K (n + 1)) where
  carrier := {M | M ∈ V ∧ M (Fin.last n) = 0}
  zero_mem' := ⟨V.zero_mem, by funext j; rfl⟩
  add_mem' := by
    rintro M N ⟨hM, hMr⟩ ⟨hN, hNr⟩
    refine ⟨V.add_mem hM hN, ?_⟩
    funext j
    simp only [Pi.add_apply, Matrix.add_apply, Pi.zero_apply]
    rw [show M (Fin.last n) j = 0 by exact congrFun hMr j,
        show N (Fin.last n) j = 0 by exact congrFun hNr j]
    simp only [add_zero]
  smul_mem' := by
    rintro c M ⟨hM, hMr⟩
    refine ⟨V.smul_mem c hM, ?_⟩
    funext j
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [show M (Fin.last n) j = 0 by exact congrFun hMr j]
    simp only [mul_zero]

lemma mem_lastRowZero_iff {n : ℕ} {V : Submodule K (Mat K (n + 1))}
    {M : Mat K (n + 1)} :
    M ∈ lastRowZeroSubmodule n V ↔ M ∈ V ∧ M (Fin.last n) = 0 := Iff.rfl

/-- If `N = topLeftLinear M` and the last row of `M` is zero, then a nonzero
eigenvalue of `N` embeds as a nonzero eigenvalue of `M`. -/
lemma onlyZeroEigenvalue_topLeft_of_lastRowZero {n : ℕ} {M : Mat K (n + 1)}
    (hrow : M (Fin.last n) = 0) (hM : OnlyZeroEigenvalue M) :
    OnlyZeroEigenvalue (topLeftLinear (K := K) n M) := by
  intro a v hv hNv
  let v' : Fin (n + 1) → K := Fin.snoc v 0
  have hv' : v' ≠ 0 := by
    intro h0
    apply hv
    funext i
    have h' := congrFun h0 i.castSucc
    simpa [v'] using h'
  have hMv' : M *ᵥ v' = a • v' := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · -- last row
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      have hlast : M (Fin.last n) = 0 := hrow
      rw [show ∑ j : Fin (n + 1), M (Fin.last n) j * v' j = 0 from by
        apply Finset.sum_eq_zero
        intro j _
        rw [show M (Fin.last n) j = 0 from congrFun hlast j, zero_mul]]
      simp [v', Fin.snoc_last]
    · intro r
      -- r.castSucc row
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_castSucc]
      have hlastterm : M r.castSucc (Fin.last n) * v' (Fin.last n) = 0 := by
        simp [v', Fin.snoc_last]
      rw [hlastterm, add_zero]
      have hsum : (∑ j : Fin n, M r.castSucc j.castSucc * v' j.castSucc) =
          ∑ j : Fin n, topLeftLinear (K := K) n M r j * v j := by
        apply Finset.sum_congr rfl
        intro j _
        simp [topLeftLinear_apply, v', Fin.snoc_castSucc]
      rw [hsum]
      have hNv_r := congrFun hNv r
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hNv_r
      rw [hNv_r]
      simp [v', Fin.snoc_castSucc]
  exact hM a v' hv' hMv'


/-! ## From matrix units to an eigenvalue one -/

/-- If a linear subspace `V` of `N × N` matrices contains, for every column `k`,
a matrix unit `E_{j,k}` with `j ≠ k`, then some matrix of `V` admits `1` as an
eigenvalue.  This is the finite directed-graph cycle argument in the proof of
the generalized Gerstenhaber theorem. -/
lemma exists_eigenvalue_one_of_unit_mem {N : ℕ} (hN : 0 < N)
    (V : Submodule K (Mat K N))
    (h : ∀ k : Fin N, ∃ j : Fin N, j ≠ k ∧
      Matrix.single j k (1 : K) ∈ V) :
    ∃ M ∈ V, ∃ v : Fin N → K, v ≠ 0 ∧ M *ᵥ v = (1 : K) • v := by
  classical
  let f : Fin N → Fin N := fun k => Classical.choose (h k)
  have hf_ne : ∀ k : Fin N, f k ≠ k := fun k => (Classical.choose_spec (h k)).1
  have hf_mem : ∀ k : Fin N, Matrix.single (f k) k (1 : K) ∈ V :=
    fun k => (Classical.choose_spec (h k)).2
  let k0 : Fin N := ⟨0, hN⟩
  -- Some two iterates of `k0` coincide.
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by
    simp only [Fintype.card_fin]
    exact Nat.lt_succ_self N
  obtain ⟨t₁, t₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (N + 1) => f^[t.val] k0) hcard
  have hvalne : t₁.val ≠ t₂.val := by
    intro hv
    exact hne (Fin.ext hv)
  -- Convert to a positive period `a` of some point `y`.
  have hperiod : ∃ a : ℕ, 0 < a ∧ ∃ y : Fin N, f^[a] y = y := by
    rcases lt_or_gt_of_ne hvalne with hlt | hgt
    · refine ⟨t₂.val - t₁.val, Nat.sub_pos_of_lt hlt, f^[t₁.val] k0, ?_⟩
      have ht2 : t₂.val = (t₂.val - t₁.val) + t₁.val := by
        rw [Nat.sub_add_cancel (le_of_lt hlt)]
      have hf' : f^[t₂.val] k0 = f^[t₂.val - t₁.val] (f^[t₁.val] k0) := by
        conv_lhs => rw [ht2]
        rw [Function.iterate_add_apply]
      rw [hf'] at heq
      exact heq.symm
    · refine ⟨t₁.val - t₂.val, Nat.sub_pos_of_lt hgt, f^[t₂.val] k0, ?_⟩
      have ht1 : t₁.val = (t₁.val - t₂.val) + t₂.val := by
        rw [Nat.sub_add_cancel (le_of_lt hgt)]
      have hf' : f^[t₁.val] k0 = f^[t₁.val - t₂.val] (f^[t₂.val] k0) := by
        conv_lhs => rw [ht1]
        rw [Function.iterate_add_apply]
      rw [hf'] at heq
      exact heq
  let a : ℕ := Nat.find hperiod
  have ha_pos : 0 < a := (Nat.find_spec hperiod).1
  let y : Fin N := Classical.choose (Nat.find_spec hperiod).2
  have hy : f^[a] y = y := Classical.choose_spec (Nat.find_spec hperiod).2
  have hmin : ∀ b : ℕ, 0 < b → b < a → ∀ z : Fin N, f^[b] z ≠ z := by
    intro b hb0 hba z hbz
    have hnot := Nat.find_min hperiod hba
    exact hnot ⟨hb0, z, hbz⟩
  let x : Fin a → Fin N := fun t => f^[t.val] y
  have hx_inj : Function.Injective x := by
    intro t₁ t₂ hxt
    by_contra hnefin
    have hneval : t₁.val ≠ t₂.val := by
      intro hv
      exact hnefin (Fin.ext hv)
    rcases lt_or_gt_of_ne hneval with hlt | hgt
    · let b : ℕ := t₂.val - t₁.val
      have hb0 : 0 < b := Nat.sub_pos_of_lt hlt
      have hba : b < a := lt_of_le_of_lt (Nat.sub_le t₂.val t₁.val) t₂.isLt
      have ht2 : t₂.val = b + t₁.val := by
        dsimp [b]
        rw [Nat.sub_add_cancel (le_of_lt hlt)]
      have hfix : f^[b] (x t₁) = x t₁ := by
        have hx2 : x t₂ = f^[b] (x t₁) := by
          dsimp [x]
          conv_lhs => rw [ht2]
          rw [Function.iterate_add_apply]
        rw [hx2] at hxt
        exact hxt.symm
      exact hmin b hb0 hba (x t₁) hfix
    · let b : ℕ := t₁.val - t₂.val
      have hb0 : 0 < b := Nat.sub_pos_of_lt hgt
      have hba : b < a := lt_of_le_of_lt (Nat.sub_le t₁.val t₂.val) t₁.isLt
      have ht1 : t₁.val = b + t₂.val := by
        dsimp [b]
        rw [Nat.sub_add_cancel (le_of_lt hgt)]
      have hfix : f^[b] (x t₂) = x t₂ := by
        have hx1 : x t₁ = f^[b] (x t₂) := by
          dsimp [x]
          conv_lhs => rw [ht1]
          rw [Function.iterate_add_apply]
        rw [hx1] at hxt
        exact hxt
      exact hmin b hb0 hba (x t₂) hfix
  -- The cyclic successor of an index of `Fin a`.
  let succCyc : Fin a → Fin a := fun t =>
    if ht : t.val + 1 < a then ⟨t.val + 1, ht⟩ else ⟨0, ha_pos⟩
  have hf_x : ∀ t : Fin a, f (x t) = x (succCyc t) := by
    intro t
    dsimp [succCyc]
    split_ifs with ht
    · dsimp [x]
      change f (f^[t.val] y) = f^[t.val + 1] y
      rw [Function.iterate_succ_apply' f t.val y]
    · have hle : t.val + 1 ≤ a := Nat.succ_le_of_lt t.isLt
      have heq_a : t.val + 1 = a := le_antisymm hle (le_of_not_gt ht)
      dsimp [x]
      have : f (f^[t.val] y) = f^[t.val + 1] y := by
        rw [Function.iterate_succ_apply' f t.val y]
      rw [this, heq_a, hy]
  have hsucc_inj : Function.Injective succCyc := by
    intro s t hst
    by_cases hs : s.val + 1 < a <;> by_cases ht : t.val + 1 < a
    · simp only [succCyc, dif_pos hs, dif_pos ht] at hst
      apply Fin.ext
      exact Nat.succ.inj (congrArg Fin.val hst)
    · simp only [succCyc, dif_pos hs, dif_neg ht] at hst
      have hv := congrArg Fin.val hst
      simp only at hv
      exact absurd hv (Nat.succ_ne_zero s.val)
    · simp only [succCyc, dif_neg hs, dif_pos ht] at hst
      have hv := congrArg Fin.val hst
      simp only at hv
      exact absurd hv.symm (Nat.succ_ne_zero t.val)
    · have hs' : s.val + 1 = a :=
        le_antisymm (Nat.succ_le_of_lt s.isLt) (le_of_not_gt hs)
      have ht' : t.val + 1 = a :=
        le_antisymm (Nat.succ_le_of_lt t.isLt) (le_of_not_gt ht)
      apply Fin.ext
      exact Nat.succ.inj (hs'.trans ht'.symm)
  -- Build the matrix and its `{0,1}`-eigenvector.
  let M : Mat K N := ∑ t : Fin a, Matrix.single (f (x t)) (x t) (1 : K)
  have hMmem : M ∈ V := by
    apply Submodule.sum_mem
    intro t _
    exact hf_mem (x t)
  let v : Fin N → K := ∑ t : Fin a, Pi.single (x t) (1 : K)
  have hv_at : ∀ t : Fin a, v (x t) = 1 := by
    intro t
    simp only [v, Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_eq_single t]
    · simp [Pi.single_eq_same]
    · intro s _ hst
      have hne' : x t ≠ x s := by
        intro h
        exact hst (hx_inj h.symm)
      simp [hne']
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  have hv_ne : v ≠ 0 := by
    intro hv0
    let t0 : Fin a := ⟨0, ha_pos⟩
    have := hv_at t0
    rw [hv0] at this
    simp only [Pi.zero_apply] at this
    exact zero_ne_one this
  have hMv : M *ᵥ v = (1 : K) • v := by
    funext i
    simp only [Pi.smul_apply, one_smul]
    -- Evaluate the matrix-vector product as a sum of indicators.
    have hL : (M *ᵥ v) i = ∑ t : Fin a, if i = f (x t) then (1 : K) else 0 := by
      simp only [Matrix.mulVec, dotProduct, M, Finset.sum_apply, Matrix.sum_apply]
      calc (∑ j : Fin N, (∑ t : Fin a, Matrix.single (f (x t)) (x t) (1 : K) i j) * v j)
          = ∑ t : Fin a, ∑ j : Fin N,
              Matrix.single (f (x t)) (x t) (1 : K) i j * v j := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro t _
              rw [Finset.sum_mul]
        _ = ∑ t : Fin a, (if i = f (x t) then v (x t) else 0) := by
              apply Finset.sum_congr rfl
              intro t _
              rw [Finset.sum_eq_single (x t)]
              · by_cases hi : i = f (x t)
                · have hi' : f (x t) = i := hi.symm
                  simp [Matrix.single_apply, hi']
                · have hi' : f (x t) ≠ i := fun h => hi h.symm
                  simp [Matrix.single_apply, hi, hi']
              · intro j _ hj
                rw [Matrix.single_apply]
                rw [if_neg]
                · rw [zero_mul]
                · intro hcond
                  exact hj hcond.2.symm
              · intro hx; exact absurd (Finset.mem_univ _) hx
        _ = ∑ t : Fin a, if i = f (x t) then (1 : K) else 0 := by
              apply Finset.sum_congr rfl
              intro t _
              by_cases hi : i = f (x t)
              · simp only [hi, if_true, hv_at t]
              · rw [if_neg hi, if_neg hi]
    rw [hL]
    by_cases hrange : ∃ s : Fin a, i = x s
    · rcases hrange with ⟨s, rfl⟩
      -- `v (x s) = 1`.
      rw [hv_at s]
      -- Exactly one `t` maps to `x s`.
      let tstar : Fin a :=
        if hs : s.val = 0 then ⟨a - 1, Nat.sub_lt ha_pos Nat.zero_lt_one⟩
        else ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le s.val 1) s.isLt⟩
      have htstar_f : f (x tstar) = x s := by
        rw [hf_x tstar]
        dsimp [tstar]
        split_ifs with hs
        · -- predecessor of 0 is a-1
          have hnot : ¬ (a - 1) + 1 < a := by
            rw [Nat.sub_add_cancel (Nat.succ_le_of_lt ha_pos)]
            exact lt_irrefl a
          have hsucc : succCyc ⟨a - 1, Nat.sub_lt ha_pos Nat.zero_lt_one⟩ =
              ⟨0, ha_pos⟩ := by
            simp only [succCyc, dif_neg hnot]
          rw [hsucc]
          have hs0 : s = ⟨0, ha_pos⟩ := Fin.ext hs
          rw [hs0]
        · -- predecessor of positive s
          have hsucc : succCyc ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le s.val 1) s.isLt⟩ = s := by
            have hpos : 1 ≤ s.val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hs)
            have hlt : (s.val - 1) + 1 < a := by
              rw [Nat.sub_add_cancel hpos]
              exact s.isLt
            simp only [succCyc, dif_pos hlt]
            exact Fin.ext (by simp only; rw [Nat.sub_add_cancel hpos])
          rw [hsucc]
      rw [Finset.sum_eq_single tstar]
      · rw [if_pos htstar_f.symm]
      · intro t _ htne
        rw [if_neg]
        intro heq_i
        have hxeq : succCyc t = s := by
          apply hx_inj
          rw [← hf_x t, heq_i]
        have hsucc_star : succCyc tstar = s := by
          apply hx_inj
          rw [← hf_x tstar, htstar_f]
        exact htne (hsucc_inj (by rw [hxeq, hsucc_star]))
      · intro ht
        exact absurd (Finset.mem_univ tstar) ht
    · -- `i` is not in the orbit, so both sides vanish.
      have hvi : v i = 0 := by
        simp only [v, Finset.sum_apply, Pi.single_apply]
        apply Finset.sum_eq_zero
        intro t _
        have hne' : i ≠ x t := fun h => hrange ⟨t, h⟩
        simp [hne']
      rw [hvi]
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg]
      intro hif
      exact hrange ⟨succCyc t, by rw [← hf_x t, hif]⟩
  exact ⟨M, hMmem, v, hv_ne, hMv⟩



lemma mem_of_single_mem_map_permConj {n : ℕ} {V : Submodule K (Mat K n)}
    (σ : Equiv.Perm (Fin n)) {a b : Fin n}
    (h : Matrix.single a b (1 : K) ∈ V.map (permConjEquiv σ).toLinearMap) :
    Matrix.single (σ.symm a) (σ.symm b) (1 : K) ∈ V := by
  rcases Submodule.mem_map.mp h with ⟨M, hM, hMN⟩
  have h1 : permConjEquiv σ M = Matrix.single a b (1 : K) := hMN
  have hcomp : permConjEquiv σ.symm (permConjEquiv σ M) = M := by
    ext i j
    simp only [permConjEquiv_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  have hM' : M = permConjEquiv σ.symm (Matrix.single a b (1 : K)) := by
    calc M = permConjEquiv σ.symm (permConjEquiv σ M) := hcomp.symm
      _ = permConjEquiv σ.symm (Matrix.single a b (1 : K)) := by rw [h1]
  have hsingle : M = Matrix.single (σ.symm a) (σ.symm b) (1 : K) := by
    rw [hM', permConjEquiv_single]
  rw [hsingle] at hM
  exact hM

/-- Generalized Gerstenhaber theorem, first step: if a linear space of square
matrices has only zero eigenvalues, then some row supports the zero subspace. -/
theorem exists_row_support_zero : ∀ n : ℕ, ∀ (V : Submodule K (Mat K (n + 1))),
    (∀ M ∈ V, OnlyZeroEigenvalue M) →
    ∃ i : Fin (n + 1), ∀ M ∈ V, OnlyRow i M → M = 0 := by
  intro n
  induction n with
  | zero =>
      intro V hV
      refine ⟨0, ?_⟩
      intro M hM _
      let e : Fin 1 → K := Pi.single (0 : Fin 1) (1 : K)
      have he : e ≠ 0 := by
        intro h0
        have := congrFun h0 (0 : Fin 1)
        simp only [Pi.zero_apply, Pi.single_eq_same] at this
        exact one_ne_zero this
      have hmul : M *ᵥ e = (M 0 0) • e := by
        funext i
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, e, Pi.single_eq_same,
          mul_one]
        rw [Finset.sum_eq_single (0 : Fin 1)]
        · simp only [Pi.single_eq_same, mul_one]
        · intro x _ hx
          exact absurd (Fin.eq_zero x) hx
        · intro hx
          exact absurd (Finset.mem_univ (0 : Fin 1)) hx
      have h00 : M 0 0 = 0 := hV M hM (M 0 0) e he hmul
      ext i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      simp only [hi, hj, h00, Matrix.zero_apply]
  | succ n ih =>
      intro V hV
      classical
      -- The key local consequence of the induction hypothesis.
      have existsUnitLast : ∀ (V' : Submodule K (Mat K (n + 2))),
          (∀ M ∈ V', OnlyZeroEigenvalue M) →
          (∀ i : Fin (n + 2), ∃ M ∈ V', OnlyRow i M ∧ M ≠ 0) →
          ∃ i : Fin (n + 2), i ≠ Fin.last (n + 1) ∧
            Matrix.single i (Fin.last (n + 1)) (1 : K) ∈ V' := by
        intro V' hV' hfail'
        let W : Submodule K (Mat K (n + 2)) :=
          lastRowZeroSubmodule (K := K) (n + 1) V'
        let AW : Submodule K (Mat K (n + 1)) :=
          Submodule.map (topLeftLinear (K := K) (n + 1)) W
        have hV_AW : ∀ N ∈ AW, OnlyZeroEigenvalue N := by
          intro N hN
          rcases Submodule.mem_map.mp hN with ⟨M, hMW, rfl⟩
          have hMr : M (Fin.last (n + 1)) = 0 := (mem_lastRowZero_iff.mp hMW).2
          have hMmem : M ∈ V' := (mem_lastRowZero_iff.mp hMW).1
          exact onlyZeroEigenvalue_topLeft_of_lastRowZero (K := K) (n := n + 1)
            hMr (hV' M hMmem)
        obtain ⟨i0, hi0⟩ := ih AW hV_AW
        have hshape : ∀ M ∈ V', OnlyRow i0.castSucc M →
            ∃ c : K, M = Matrix.single i0.castSucc (Fin.last (n + 1)) c := by
          intro M hM hrow
          have hlastne : Fin.last (n + 1) ≠ i0.castSucc :=
            Ne.symm (Fin.castSucc_ne_last i0)
          have hMlast : M (Fin.last (n + 1)) = 0 := hrow (Fin.last (n + 1)) hlastne
          have hMW : M ∈ W := ⟨hM, hMlast⟩
          let N0 : Mat K (n + 1) := topLeftLinear (K := K) (n + 1) M
          have hN0mem : N0 ∈ AW := Submodule.mem_map.mpr ⟨M, hMW, rfl⟩
          have hN0row : OnlyRow i0 N0 := by
            intro j hj
            funext k
            have hjc : j.castSucc ≠ i0.castSucc := by
              intro h
              exact hj (Fin.castSucc_inj.mp h)
            have hrowzero : M j.castSucc = 0 := hrow j.castSucc hjc
            have hentry := congrFun hrowzero k.castSucc
            simpa [N0, topLeftLinear_apply] using hentry
          have hN0zero : N0 = 0 := hi0 N0 hN0mem hN0row
          refine ⟨M i0.castSucc (Fin.last (n + 1)), ?_⟩
          ext r c
          refine Fin.lastCases ?_ ?_ r
          · have h0 := hrow (Fin.last (n + 1)) hlastne
            have h0c : M (Fin.last (n + 1)) c = 0 := by simpa using congrFun h0 c
            rw [h0c, Matrix.single_apply]
            have hne : ¬ (i0.castSucc = Fin.last (n + 1) ∧ Fin.last (n + 1) = c) := by
              intro h; exact hlastne h.1.symm
            rw [if_neg hne]
          · intro j
            by_cases hj : j = i0
            · subst j
              refine Fin.lastCases ?_ ?_ c
              · simp only [Matrix.single_apply_same]
              · intro k
                have hzeroentry : N0 i0 k = 0 := by rw [hN0zero]; rfl
                have hzeroentry' : M i0.castSucc k.castSucc = 0 := by
                  simpa [N0, topLeftLinear_apply] using hzeroentry
                rw [hzeroentry', Matrix.single_apply]
                have hne : ¬ (i0.castSucc = i0.castSucc ∧
                    Fin.last (n + 1) = k.castSucc) := by
                  intro h
                  exact (Fin.castSucc_ne_last k) h.2.symm
                rw [if_neg hne]
            · have hrow0 : M j.castSucc = 0 := by
                apply hrow
                intro h
                exact hj (Fin.castSucc_inj.mp h)
              have h0c : M j.castSucc c = 0 := by simpa using congrFun hrow0 c
              rw [h0c, Matrix.single_apply]
              have hne : ¬ (i0.castSucc = j.castSucc ∧ Fin.last (n + 1) = c) := by
                intro h
                exact hj (Fin.castSucc_inj.mp h.1.symm)
              rw [if_neg hne]
        rcases hfail' i0.castSucc with ⟨M, hM, hrowM, hMne⟩
        rcases hshape M hM hrowM with ⟨c, hMeq⟩
        have hc : c ≠ 0 := by
          intro hc0
          apply hMne
          rw [hMeq, hc0]
          exact Matrix.single_zero _ _
        have hEff : Matrix.single i0.castSucc (Fin.last (n + 1)) (1 : K) ∈ V' := by
          have hsm : c⁻¹ • M ∈ V' := V'.smul_mem c⁻¹ hM
          have heq : c⁻¹ • M =
              Matrix.single i0.castSucc (Fin.last (n + 1)) (1 : K) := by
            rw [hMeq]
            ext p q
            by_cases hpq : p = i0.castSucc ∧ q = Fin.last (n + 1)
            · rcases hpq with ⟨rfl, rfl⟩
              simp only [Matrix.smul_apply, Matrix.single_apply_same, smul_eq_mul,
                inv_mul_cancel₀ hc]
            · have hcond : ¬ (i0.castSucc = p ∧ Fin.last (n + 1) = q) := by
                intro h
                exact hpq ⟨h.1.symm, h.2.symm⟩
              simp [Matrix.smul_apply, Matrix.single_apply, if_neg hcond]
          rwa [← heq]
        exact ⟨i0.castSucc, Fin.castSucc_ne_last i0, hEff⟩
      -- Now suppose all row-support spaces are nonzero.
      by_contra hcon
      have hfailV : ∀ i : Fin (n + 2), ∃ M ∈ V, OnlyRow i M ∧ M ≠ 0 := by
        intro i
        by_contra hno
        apply hcon
        refine ⟨i, ?_⟩
        intro M hM hrow
        by_contra hMne
        exact hno ⟨M, hM, hrow, hMne⟩
      rcases existsUnitLast V hV hfailV with ⟨iLast, hiLast_ne, hiLast_mem⟩
      have hunits : ∀ k : Fin (n + 2), ∃ j : Fin (n + 2), j ≠ k ∧
          Matrix.single j k (1 : K) ∈ V := by
        intro k
        let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap k (Fin.last (n + 1))
        let V' : Submodule K (Mat K (n + 2)) := V.map (permConjEquiv σ).toLinearMap
        have hV' : ∀ N ∈ V', OnlyZeroEigenvalue N := by
          intro N hN
          rcases Submodule.mem_map.mp hN with ⟨M, hM, rfl⟩
          exact (onlyZeroEigenvalue_permConj_iff σ M).mpr (hV M hM)
        have hfail' : ∀ i : Fin (n + 2), ∃ N ∈ V', OnlyRow i N ∧ N ≠ 0 := by
          intro i
          rcases hfailV (σ.symm i) with ⟨M, hM, hrow, hMne⟩
          refine ⟨permConjEquiv σ M, Submodule.mem_map.mpr ⟨M, hM, rfl⟩, ?_, ?_⟩
          · have h := (onlyRow_permConj_iff (K := K) σ M (σ.symm i)).mpr hrow
            simpa using h
          · intro hN0
            apply hMne
            have h' := congrArg (permConjEquiv σ.symm) hN0
            simpa [permConjEquiv_apply] using h'
        rcases existsUnitLast V' hV' hfail' with ⟨i', hi'ne, hi'mem⟩
        have hVin := mem_of_single_mem_map_permConj (V := V) σ hi'mem
        have hσlast : σ.symm (Fin.last (n + 1)) = k := by
          simpa [σ] using Equiv.swap_apply_right k (Fin.last (n + 1))
        have hE : Matrix.single (σ.symm i') k (1 : K) ∈ V := by
          simpa [hσlast] using hVin
        refine ⟨σ.symm i', ?_, hE⟩
        intro hjk
        apply hi'ne
        have h1 : σ (σ.symm i') = σ k := by rw [hjk]
        rw [Equiv.apply_symm_apply] at h1
        dsimp [σ] at h1
        rw [Equiv.swap_apply_left] at h1
        exact h1
      obtain ⟨M, hM, v, hv, hMv⟩ :=
        exists_eigenvalue_one_of_unit_mem (K := K) (N := n + 2)
          (Nat.succ_pos (n + 1)) V hunits
      have hzero : (1 : K) = 0 := hV M hM (1 : K) v hv hMv
      exact one_ne_zero hzero



/-- If the top part of the last column of `M` vanishes, then a nonzero
eigenvalue of the top-left block of `M` is a nonzero eigenvalue of `M`. -/
lemma onlyZeroEigenvalue_topLeft_of_topRightZero {n : ℕ} {M : Mat K (n + 1)}
    (hcol : ∀ i : Fin n, M i.castSucc (Fin.last n) = 0)
    (hM : OnlyZeroEigenvalue M) :
    OnlyZeroEigenvalue (topLeftLinear (K := K) n M) := by
  intro a v hv hAv
  by_cases ha : a = 0
  · exact ha
  · exfalso
    -- The bottom-right entry is an eigenvalue, hence is zero.
    let e : Fin (n + 1) → K := fun j => if j = Fin.last n then (1 : K) else 0
    have he : e ≠ 0 := by
      intro h0
      have := congrFun h0 (Fin.last n)
      simp only [Pi.zero_apply] at this
      have h1 : e (Fin.last n) = 1 := by simp [e]
      rw [h1] at this
      exact one_ne_zero this
    have hMe : M *ᵥ e = (M (Fin.last n) (Fin.last n)) • e := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, e]
      rw [Finset.sum_eq_single (Fin.last n)]
      · refine Fin.lastCases ?_ ?_ i
        · simp only [Pi.single_eq_same, mul_one]
        · intro r
          have hne : r.castSucc ≠ Fin.last n := Fin.castSucc_ne_last r
          simp [hcol r, hne]
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_univ (Fin.last n)) h
    have hα : M (Fin.last n) (Fin.last n) = 0 := hM _ e he hMe
    -- Choose the last coordinate so that the full vector is an eigenvector.
    let L : K := ∑ j : Fin n, M (Fin.last n) j.castSucc * v j
    let t : K := L * a⁻¹
    let w : Fin (n + 1) → K := Fin.snoc v t
    have hw : w ≠ 0 := by
      intro hw0
      apply hv
      funext i
      have h' := congrFun hw0 i.castSucc
      simpa [w] using h'
    have hMw : M *ᵥ w = a • w := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · -- last row
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [Fin.sum_univ_castSucc]
        have hlastcol : M (Fin.last n) (Fin.last n) * w (Fin.last n) = 0 := by
          rw [hα]
          simp only [zero_mul]
        rw [hlastcol, add_zero]
        have hcast : ∀ j : Fin n, w j.castSucc = v j := by
          intro j; simp [w, Fin.snoc_castSucc]
        simp only [hcast]
        change L = a * w (Fin.last n)
        simp only [w, Fin.snoc_last]
        change L = a * (L * a⁻¹)
        rw [← mul_assoc, mul_comm a L, mul_assoc, mul_inv_cancel₀ ha, mul_one]
      · intro r
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [Fin.sum_univ_castSucc]
        have hlastrow : M r.castSucc (Fin.last n) * w (Fin.last n) = 0 := by
          rw [hcol r, zero_mul]
        rw [hlastrow, add_zero]
        have hcast : ∀ j : Fin n, w j.castSucc = v j := by
          intro j; simp [w, Fin.snoc_castSucc]
        have hsum : (∑ j : Fin n, M r.castSucc j.castSucc * w j.castSucc) =
            ∑ j : Fin n, topLeftLinear (K := K) n M r j * v j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hcast j]
          rfl
        rw [hsum]
        have hAv' := congrFun hAv r
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hAv'
        rw [hAv']
        simp [w, Fin.snoc_castSucc]
    have hzero : a = 0 := hM a w hw hMw
    exact ha hzero



/-- Generalized Gerstenhaber theorem: a linear subspace of `n × n` matrices
whose elements have no nonzero eigenvalue in `K` has dimension at most
`n(n-1)/2`. -/
theorem generalized_gerstenhaber_matrix : ∀ n : ℕ,
    ∀ (V : Submodule K (Mat K n)),
      (∀ M ∈ V, OnlyZeroEigenvalue M) →
      Module.finrank K V ≤ n * (n - 1) / 2 := by
  intro n
  induction n with
  | zero =>
      intro V hV
      have hsub : Subsingleton V :=
        ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
      change Module.finrank K V ≤ 0
      exact le_of_eq (Module.finrank_eq_zero_of_subsingleton K V)
  | succ n ih =>
      intro V hV
      obtain ⟨i0, hi0⟩ := exists_row_support_zero n V hV
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i0 (Fin.last n)
      let V1 : Submodule K (Mat K (n + 1)) := V.map (permConjEquiv σ).toLinearMap
      have hV1 : ∀ M ∈ V1, OnlyZeroEigenvalue M := by
        intro M hM
        rcases Submodule.mem_map.mp hM with ⟨N, hN, rfl⟩
        exact (onlyZeroEigenvalue_permConj_iff σ N).mpr (hV N hN)
      have hfinV1 : Module.finrank K V1 = Module.finrank K V :=
        LinearEquiv.finrank_map_eq (permConjEquiv σ) V
      have hrow_last : ∀ M ∈ V1, OnlyRow (Fin.last n) M → M = 0 := by
        intro M hM hrow
        rcases Submodule.mem_map.mp hM with ⟨N, hN, rfl⟩
        have hσlast : σ.symm (Fin.last n) = i0 := by
          simpa [σ] using Equiv.swap_apply_right i0 (Fin.last n)
        have hiff :=
          (onlyRow_permConj_iff (K := K) σ N (σ.symm (Fin.last n))).mp (by
            simpa using hrow)
        rw [hσlast] at hiff
        have hN0 : N = 0 := hi0 N hN hiff
        simp [hN0]
      -- Projection to the entries of the last column above the bottom-right corner.
      let φ : V1 →ₗ[K] (Fin n → K) :=
        { toFun := fun M i => M.1 i.castSucc (Fin.last n)
          map_add' := by
            intro M N
            funext i
            rfl
          map_smul' := by
            intro c M
            funext i
            rfl }
      let Kφ : Submodule K V1 := LinearMap.ker φ
      -- The top-left block map on `Kφ`.
      let Aφ : Kφ →ₗ[K] Mat K n :=
        { toFun := fun x => topLeftLinear (K := K) n x.1.1
          map_add' := by
            intro x y
            ext i j
            rfl
          map_smul' := by
            intro c x
            ext i j
            rfl }
      have hAinj : Function.Injective Aφ := by
        intro x y hxy
        have hxφ : φ x.1 = 0 := LinearMap.mem_ker.mp x.2
        have hyφ : φ y.1 = 0 := LinearMap.mem_ker.mp y.2
        let M : Mat K (n + 1) := x.1.1 - y.1.1
        have hMmem : M ∈ V1 := V1.sub_mem x.1.2 y.1.2
        have hrowM : OnlyRow (Fin.last n) M := by
          intro j hj
          funext col
          rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
          · refine Fin.lastCases ?_ ?_ col
            · have hxi : x.1.1 i.castSucc (Fin.last n) = 0 :=
                congrFun hxφ i
              have hyi : y.1.1 i.castSucc (Fin.last n) = 0 :=
                congrFun hyφ i
              change x.1.1 i.castSucc (Fin.last n) -
                y.1.1 i.castSucc (Fin.last n) = 0
              rw [hxi, hyi, sub_self]
            · intro k
              have hxyik := congrFun (congrFun hxy i) k
              change x.1.1 i.castSucc k.castSucc =
                y.1.1 i.castSucc k.castSucc at hxyik
              change x.1.1 i.castSucc k.castSucc - y.1.1 i.castSucc k.castSucc = 0
              rw [hxyik, sub_self]
          · exact absurd rfl hj
        have hM0 : M = 0 := hrow_last M hMmem hrowM
        have hval : x.1.1 = y.1.1 := sub_eq_zero.mp hM0
        apply Subtype.ext
        apply Subtype.ext
        exact hval
      have hOnlyA : ∀ N ∈ LinearMap.range Aφ, OnlyZeroEigenvalue N := by
        rintro N ⟨x, rfl⟩
        have hxφ : φ x.1 = 0 := LinearMap.mem_ker.mp x.2
        have hcol : ∀ i : Fin n, x.1.1 i.castSucc (Fin.last n) = 0 := by
          intro i
          exact congrFun hxφ i
        exact onlyZeroEigenvalue_topLeft_of_topRightZero (K := K) (n := n)
          hcol (hV1 x.1.1 x.1.2)
      have hAle : Module.finrank K (LinearMap.range Aφ) ≤ n * (n - 1) / 2 :=
        ih (LinearMap.range Aφ) hOnlyA
      have hker_eq : Module.finrank K Kφ =
          Module.finrank K (LinearMap.range Aφ) :=
        (LinearMap.finrank_range_of_inj hAinj).symm
      have hφ_range_le : Module.finrank K (LinearMap.range φ) ≤ n := by
        calc Module.finrank K (LinearMap.range φ)
            ≤ Module.finrank K (Fin n → K) := Submodule.finrank_le _
          _ = n := Module.finrank_fin_fun K
      have hrnk := LinearMap.finrank_range_add_finrank_ker φ
      have harith : n + n * (n - 1) / 2 = (n + 1) * ((n + 1) - 1) / 2 := by
        have hchoose : Nat.choose (n + 1) 2 = n + Nat.choose n 2 := by
          simpa using Nat.choose_succ_succ' n 1
        calc n + n * (n - 1) / 2
            = n + Nat.choose n 2 := by rw [Nat.choose_two_right]
          _ = Nat.choose (n + 1) 2 := hchoose.symm
          _ = (n + 1) * ((n + 1) - 1) / 2 := by rw [Nat.choose_two_right]
      calc Module.finrank K V = Module.finrank K V1 := hfinV1.symm
        _ = Module.finrank K (LinearMap.range φ) +
              Module.finrank K (LinearMap.ker φ) := hrnk.symm
        _ = Module.finrank K (LinearMap.range φ) +
              Module.finrank K (LinearMap.range Aφ) := by rw [hker_eq]
        _ ≤ n + n * (n - 1) / 2 := Nat.add_le_add hφ_range_le hAle
        _ = (n + 1) * ((n + 1) - 1) / 2 := harith



/-- Coordinate-free generalized Gerstenhaber theorem: a linear subspace of
endomorphisms of a finite-dimensional vector space over `K`, all of whose
elements have no nonzero eigenvalue in `K`, has dimension at most
`n(n-1)/2`, where `n = dim E`. -/
theorem generalized_gerstenhaber_end (E : Type*) [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (V : Submodule K (E →ₗ[K] E))
    (hV : ∀ f ∈ V, ∀ (a : K) (x : E), x ≠ 0 → f x = a • x → a = 0) :
    Module.finrank K V ≤
      Module.finrank K E * (Module.finrank K E - 1) / 2 := by
  classical
  let n : ℕ := Module.finrank K E
  let b : Module.Basis (Fin n) K E := Module.finBasis K E
  let e : (E →ₗ[K] E) ≃ₗ[K] Mat K n := LinearMap.toMatrix b b
  let Vmat : Submodule K (Mat K n) := V.map e.toLinearMap
  have hdim : Module.finrank K Vmat = Module.finrank K V :=
    LinearEquiv.finrank_map_eq e V
  have hmat : ∀ M ∈ Vmat, OnlyZeroEigenvalue M := by
    intro M hM a v hv hMv
    rcases Submodule.mem_map.mp hM with ⟨f, hf, rfl⟩
    let x : E := b.equivFun.symm v
    have hx : x ≠ 0 := by
      intro hx0
      apply hv
      have h' : b.equivFun x = 0 := by rw [hx0, map_zero]
      exact (b.equivFun.apply_symm_apply v).symm.trans h'
    have hrepr : (⇑(b.repr x) : Fin n → K) = v := by
      rw [← b.equivFun_apply x]
      exact b.equivFun.apply_symm_apply v
    have hm := LinearMap.toMatrix_mulVec_repr b b f x
    rw [hrepr] at hm
    have hfx_coord : b.equivFun (f x) = (LinearMap.toMatrix b b f) *ᵥ v := by
      rw [b.equivFun_apply]
      exact hm.symm
    have hfx : f x = a • x := by
      apply b.equivFun.injective
      calc b.equivFun (f x) = (LinearMap.toMatrix b b f) *ᵥ v := hfx_coord
        _ = a • v := hMv
        _ = a • b.equivFun x := by rw [b.equivFun.apply_symm_apply v]
        _ = b.equivFun (a • x) := by rw [map_smul]
    exact hV f hf a x hx hfx
  have hbound := generalized_gerstenhaber_matrix n Vmat hmat
  rw [hdim] at hbound
  exact hbound



/-! ## The upper bound of Rubei's affine rank theorem -/

lemma sq_eq_choose (s : ℕ) :
    s * s = Nat.choose s 2 + Nat.choose (s + 1) 2 := by
  cases s with
  | zero => simp
  | succ n =>
      have hch : Nat.choose (n + 1 + 1) 2 = (n + 1) + Nat.choose (n + 1) 2 := by
        simpa using Nat.choose_succ_succ' (n + 1) 1
      have htwo : 2 * Nat.choose (n + 1) 2 = (n + 1) * n := by
        simpa using Nat.two_mul_choose_two (n + 1)
      rw [hch]
      nlinarith

lemma sub_choose_arith (k c s : ℕ) :
    ((k + s) * (s + c)) - Nat.choose (s + 1) 2 =
      (s * c + k * s + k * c) + Nat.choose s 2 := by
  have hprod : (k + s) * (s + c) = s * s + (s * c + k * s + k * c) := by ring
  rw [hprod, sq_eq_choose s]
  have hre : Nat.choose s 2 + Nat.choose (s + 1) 2 + (s * c + k * s + k * c) =
      (Nat.choose s 2 + (s * c + k * s + k * c)) + Nat.choose (s + 1) 2 := by ring
  rw [hre, Nat.add_sub_cancel_right]
  ring

/-- The case where the affine space contains a matrix of rank exactly `s`.  This
is the main reduction to the generalized Gerstenhaber theorem. -/
lemma affine_rank_upper_of_rank_eq {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (s : ℕ) (T : V →ₗ[K] W) (U : Submodule K (V →ₗ[K] W))
    (hT : Module.finrank K (LinearMap.range T) = s)
    (hU : ∀ u ∈ U, s ≤ Module.finrank K (LinearMap.range (T + u))) :
    Module.finrank K U ≤
      Module.finrank K V * Module.finrank K W - Nat.choose (s + 1) 2 := by
  classical
  let K0 : Submodule K V := LinearMap.ker T
  let R : Submodule K W := LinearMap.range T
  have hK0 : ∀ x : V, x ∈ K0 ↔ T x = 0 := fun x => LinearMap.mem_ker
  obtain ⟨D, hKD⟩ := Submodule.exists_isCompl K0
  obtain ⟨C, hRC⟩ := Submodule.exists_isCompl R
  let projD : V →ₗ[K] D := Submodule.projectionOnto D K0 hKD.symm
  let projK0 : V →ₗ[K] K0 := Submodule.projectionOnto K0 D hKD
  let projR : W →ₗ[K] R := Submodule.projectionOnto R C hRC
  let projC : W →ₗ[K] C := Submodule.projectionOnto C R hRC.symm
  -- Dimensions: `dim V = dim K0 + s`, `dim W = s + dim C`, `dim D = dim R = s`.
  have hrnkT := LinearMap.finrank_range_add_finrank_ker T
  rw [hT] at hrnkT
  have hdimKD := Submodule.finrank_add_eq_of_isCompl hKD
  have hDdim : Module.finrank K D = s := by
    apply Nat.add_left_cancel (n := Module.finrank K K0)
    calc Module.finrank K K0 + Module.finrank K D = Module.finrank K V := hdimKD
      _ = s + Module.finrank K K0 := hrnkT.symm
      _ = Module.finrank K K0 + s := Nat.add_comm _ _
  have hdimRC := Submodule.finrank_add_eq_of_isCompl hRC
  rw [hT] at hdimRC
  let k : ℕ := Module.finrank K K0
  let c : ℕ := Module.finrank K C
  have hdv : k + s = Module.finrank K V := by
    change Module.finrank K K0 + s = _
    rw [← hdimKD, ← hDdim]
  have hdw : s + c = Module.finrank K W := by
    change s + Module.finrank K C = _
    exact hdimRC
  -- Block maps.
  let embed : (D →ₗ[K] R) →ₗ[K] (V →ₗ[K] W) :=
    { toFun := fun A => R.subtype.comp (A.comp projD)
      map_add' := by
        intro A B
        ext v
        simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.coe_add]
      map_smul' := by
        intro a A
        ext v
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.coe_smul, map_smul, RingHom.id_apply] }
  have hemb_inj : Function.Injective embed := by
    intro A B hAB
    ext d
    have h := congrArg (fun F : V →ₗ[K] W => F (d : V)) hAB
    have hd : projD (d : V) = d := Submodule.projectionOnto_apply_left hKD.symm d
    have h' : (A d : W) = (B d : W) := by
      simpa [embed, hd] using h
    exact h'
  let Rest : Type _ := (D →ₗ[K] C) × ((K0 →ₗ[K] R) × (K0 →ₗ[K] C))
  let restProj : (V →ₗ[K] W) →ₗ[K] Rest :=
    { toFun := fun S =>
        (projC.comp (S.comp D.subtype),
          (projR.comp (S.comp K0.subtype), projC.comp (S.comp K0.subtype)))
      map_add' := by
        intro S T
        apply Prod.ext
        · simp only [LinearMap.add_comp, LinearMap.comp_add, Prod.fst_add]
          rfl
        · apply Prod.ext
          · simp only [LinearMap.add_comp, LinearMap.comp_add, Prod.fst_add, Prod.snd_add]
            rfl
          · simp only [LinearMap.add_comp, LinearMap.comp_add, Prod.snd_add]
            rfl
      map_smul' := by
        intro a S
        apply Prod.ext
        · simp only [LinearMap.smul_comp, LinearMap.comp_smul, Prod.smul_fst, RingHom.id_apply]
          rfl
        · apply Prod.ext
          · simp only [LinearMap.smul_comp, LinearMap.comp_smul, Prod.smul_fst, Prod.smul_snd,
              RingHom.id_apply]
            rfl
          · simp only [LinearMap.smul_comp, LinearMap.comp_smul, Prod.smul_snd,
              RingHom.id_apply]
            rfl }
  have hker_rest : LinearMap.ker restProj = LinearMap.range embed := by
    apply le_antisymm
    · intro S hS
      have hS0 : restProj S = 0 := LinearMap.mem_ker.mp hS
      change (projC.comp (S.comp D.subtype),
        (projR.comp (S.comp K0.subtype), projC.comp (S.comp K0.subtype))) =
        (0, (0, 0)) at hS0
      have h1 : projC.comp (S.comp D.subtype) = 0 := by
        simpa using congrArg Prod.fst hS0
      have h2 : projR.comp (S.comp K0.subtype) = 0 := by
        simpa using congrArg (fun p : Rest => p.2.1) hS0
      have h3 : projC.comp (S.comp K0.subtype) = 0 := by
        simpa using congrArg (fun p : Rest => p.2.2) hS0
      have hSd_inR : ∀ d : D, S (d : V) ∈ R := by
        intro d
        have hz : projC (S (d : V)) = 0 := by
          have := LinearMap.congr_fun h1 d
          simpa [LinearMap.comp_apply] using this
        exact (Submodule.projectionOnto_apply_eq_zero_iff hRC.symm).mp hz
      let A : D →ₗ[K] R :=
        { toFun := fun d => ⟨S (d : V), hSd_inR d⟩
          map_add' := by intro d e; apply Subtype.ext; simp
          map_smul' := by intro a d; apply Subtype.ext; simp }
      have hSk0 : ∀ z : K0, S (z : V) = 0 := by
        intro z
        have hzR : projR (S (z : V)) = 0 := by
          have := LinearMap.congr_fun h2 z
          simpa [LinearMap.comp_apply] using this
        have hzC : projC (S (z : V)) = 0 := by
          have := LinearMap.congr_fun h3 z
          simpa [LinearMap.comp_apply] using this
        have hdec := LinearMap.congr_fun
          (Submodule.subtype_comp_projectionOnto_add_eq_id hRC) (S (z : V))
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hdec
        rw [hzR, hzC] at hdec
        simpa using hdec.symm
      rw [LinearMap.mem_range]
      refine ⟨A, ?_⟩
      ext v
      symm
      have hdecV := LinearMap.congr_fun
        (Submodule.subtype_comp_projectionOnto_add_eq_id hKD) v
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hdecV
      have hv : v = (projK0 v : V) + (projD v : V) := hdecV.symm
      have hSsum : S v = S ((projK0 v : V) + (projD v : V)) := congrArg S hv
      calc S v = S ((projK0 v : V) + (projD v : V)) := hSsum
        _ = S (projK0 v : V) + S (projD v : V) := map_add S _ _
        _ = 0 + S (projD v : V) := by rw [hSk0 (projK0 v)]
        _ = S (projD v : V) := zero_add _
        _ = (A (projD v) : W) := rfl
        _ = (embed A) v := rfl
    · intro S hS
      rcases LinearMap.mem_range.mp hS with ⟨A, rfl⟩
      rw [LinearMap.mem_ker]
      change (projC.comp ((embed A).comp D.subtype),
        (projR.comp ((embed A).comp K0.subtype),
          projC.comp ((embed A).comp K0.subtype))) = (0, (0, 0))
      apply Prod.ext
      · apply LinearMap.ext
        intro d
        have h : projD (d : V) = d := Submodule.projectionOnto_apply_left hKD.symm d
        change projC (R.subtype (A (projD (d : V)))) = 0
        rw [h]
        exact Submodule.projectionOnto_apply_right hRC.symm (A d)
      · apply Prod.ext
        · apply LinearMap.ext
          intro z
          have h : projD (z : V) = 0 := by
            have hz : (z : V) ∈ K0 := z.2
            exact (Submodule.projectionOnto_apply_eq_zero_iff hKD.symm).mpr hz
          change projR (R.subtype (A (projD (z : V)))) = 0
          rw [h, map_zero]
          exact map_zero projR
        · apply LinearMap.ext
          intro z
          have h : projD (z : V) = 0 := by
            have hz : (z : V) ∈ K0 := z.2
            exact (Submodule.projectionOnto_apply_eq_zero_iff hKD.symm).mpr hz
          change projC (R.subtype (A (projD (z : V)))) = 0
          rw [h, map_zero]
          exact map_zero projC

  -- The top-left block subspace `Wblock`.
  let Wblock : Submodule K (D →ₗ[K] R) := Submodule.comap embed U
  -- Identification `T|_D : D ≃ R`.
  let TD : D →ₗ[K] R := LinearMap.codRestrict R (T.comp D.subtype) (fun d => ⟨(d : V), rfl⟩)
  have hTD_bij : Function.Bijective TD := by
    constructor
    · intro d e hde
      apply Subtype.ext
      have hTde : T ((d : V) - (e : V)) = 0 := by
        have h1 : T (d : V) = T (e : V) := congrArg Subtype.val hde
        rw [map_sub, h1, sub_self]
      have hmem : ((d : V) - (e : V)) ∈ K0 := (hK0 _).mpr hTde
      have hDmem : ((d : V) - (e : V)) ∈ D := D.sub_mem d.2 e.2
      have hzero : ((d : V) - (e : V)) = 0 :=
        (Submodule.disjoint_def.mp hKD.disjoint) _ hmem hDmem
      exact sub_eq_zero.mp hzero
    · intro r
      rcases r.2 with ⟨v, hv⟩
      refine ⟨projD v, ?_⟩
      apply Subtype.ext
      have hdecV := LinearMap.congr_fun
        (Submodule.subtype_comp_projectionOnto_add_eq_id hKD) v
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hdecV
      have hTv : T v = T (projD v : V) := by
        have hdec := congrArg T hdecV
        simp only [map_add] at hdec
        have hk0 : T (K0.subtype (projK0 v)) = 0 := (hK0 _).mp (projK0 v).2
        have hsum : T (K0.subtype (projK0 v)) + T (D.subtype (projD v)) = T v := by
          simpa [projK0, projD] using hdec
        rw [hk0, zero_add] at hsum
        exact hsum.symm
      change T (projD v : V) = (r : W)
      rw [← hTv, hv]
  let TD_equiv : D ≃ₗ[K] R := LinearEquiv.ofBijective TD hTD_bij
  let toEndEquiv : (D →ₗ[K] R) ≃ₗ[K] (D →ₗ[K] D) :=
    LinearEquiv.arrowCongr (LinearEquiv.refl K D) TD_equiv.symm
  let Bspace : Submodule K (D →ₗ[K] D) := Wblock.map toEndEquiv.toLinearMap
  have hBspace_dim : Module.finrank K Bspace = Module.finrank K Wblock :=
    LinearEquiv.finrank_map_eq toEndEquiv Wblock
  have hOnlyB : ∀ B ∈ Bspace, ∀ (a : K) (x : D), x ≠ 0 → B x = a • x → a = 0 := by
    intro B hB a x hx hBx
    rcases Submodule.mem_map.mp hB with ⟨A, hA, rfl⟩
    by_contra ha
    let Ac : D →ₗ[K] R := (-a⁻¹) • A
    have hAc_mem : Ac ∈ Wblock := Wblock.smul_mem (-a⁻¹) hA
    have hAcU : embed Ac ∈ U := Submodule.mem_comap.mp hAc_mem
    let S : V →ₗ[K] W := T + embed Ac
    have hSrank : s ≤ Module.finrank K (LinearMap.range S) := hU (embed Ac) hAcU
    have hBx0 : x + (-a⁻¹) • (toEndEquiv A) x = 0 := by
      have hstep : x + (-a⁻¹) • (toEndEquiv A) x =
          x + (-a⁻¹) • (a • x) := congrArg (fun y => x + (-a⁻¹) • y) hBx
      rw [hstep, smul_smul, neg_mul, inv_mul_cancel₀ ha, neg_one_smul, add_neg_cancel]
    have hSx0 : S (x : V) = 0 := by
      have hTD_toEnd : TD (toEndEquiv A x) = A x := by
        change TD (TD_equiv.symm (A x)) = A x
        exact TD_equiv.apply_symm_apply (A x)
      have hTDsum : TD x + (-a⁻¹) • A x = 0 := by
        have h := congrArg TD hBx0
        simpa only [map_add, map_smul, map_zero, hTD_toEnd] using h
      have hsumW : (TD x : W) + (((-a⁻¹) • A x : R) : W) = 0 := by
        have h := congrArg (fun y : R => (y : W)) hTDsum
        simpa using h
      change T (x : V) + embed Ac (x : V) = 0
      have hTval : T (x : V) = (TD x : W) := rfl
      have hEval : embed Ac (x : V) = (Ac x : W) := by
        change R.subtype (Ac (projD (x : V))) = R.subtype (Ac x)
        rw [Submodule.projectionOnto_apply_left hKD.symm x]
      rw [hTval, hEval]
      exact hsumW
    -- `K0 ≤ ker S` and `(x : V) ∈ ker S \ K0`, hence strict dimension increase.
    have hK0_le : K0 ≤ LinearMap.ker S := by
      intro z hz
      rw [LinearMap.mem_ker]
      have hTz : T z = 0 := (hK0 z).mp hz
      have hpz : projD z = 0 :=
        (Submodule.projectionOnto_apply_eq_zero_iff hKD.symm).mpr hz
      change T z + embed Ac z = 0
      simp [hTz, embed, hpz]
    have hxker : (x : V) ∈ LinearMap.ker S := by
      rw [LinearMap.mem_ker]
      exact hSx0
    have hxnotK0 : (x : V) ∉ K0 := by
      intro hxK0
      have hzeroV : (x : V) = 0 :=
        (Submodule.disjoint_def.mp hKD.disjoint) (x : V) hxK0 x.2
      exact hx (Subtype.ext hzeroV)
    have hstrict : K0 < LinearMap.ker S := by
      refine lt_of_le_of_ne hK0_le ?_
      intro heq
      apply hxnotK0
      rw [heq]
      exact hxker
    have hlt := Submodule.finrank_lt_finrank_of_lt hstrict
    have hker_ge : k + 1 ≤ Module.finrank K (LinearMap.ker S) := by
      exact Nat.succ_le_of_lt hlt
    have hrnkS := LinearMap.finrank_range_add_finrank_ker S
    have hcontra : s + (k + 1) ≤ Module.finrank K (LinearMap.range S) +
        Module.finrank K (LinearMap.ker S) := Nat.add_le_add hSrank hker_ge
    rw [hrnkS] at hcontra
    rw [hdv.symm] at hcontra
    have hsucc : s + (k + 1) = k + s + 1 := by ring
    rw [hsucc] at hcontra
    exact (Nat.not_succ_le_self (k + s)) hcontra
  have hWblock_le : Module.finrank K Wblock ≤ Nat.choose s 2 := by
    have hGen := generalized_gerstenhaber_end (K := K) D Bspace hOnlyB
    have hGen' : Module.finrank K Bspace ≤ s * (s - 1) / 2 := by
      simpa [hDdim] using hGen
    rw [← hBspace_dim, Nat.choose_two_right s]
    exact hGen'
  -- Dimension of the residual block space.
  have hRest : Module.finrank K Rest = s * c + k * s + k * c := by
    dsimp [Rest, k, c]
    rw [Module.finrank_prod, Module.finrank_prod]
    rw [Module.finrank_linearMap, Module.finrank_linearMap, Module.finrank_linearMap]
    rw [hDdim, hT]
    ring
  -- Relate `dim U` to `Wblock` and `Rest`.
  let restOnU : U →ₗ[K] Rest := restProj.comp U.subtype
  let Φ : Wblock →ₗ[K] LinearMap.ker restOnU :=
    { toFun := fun A =>
        let hAU : embed A.1 ∈ U := Submodule.mem_comap.mp A.2
        ⟨⟨embed A.1, hAU⟩, by
          rw [LinearMap.mem_ker]
          change restProj (embed A.1) = 0
          have hem : embed A.1 ∈ LinearMap.ker restProj := by
            rw [hker_rest]
            exact LinearMap.mem_range.mpr ⟨A.1, rfl⟩
          exact LinearMap.mem_ker.mp hem⟩
      map_add' := by
        intro A B
        apply Subtype.ext
        apply Subtype.ext
        exact map_add embed A.1 B.1
      map_smul' := by
        intro a A
        apply Subtype.ext
        apply Subtype.ext
        exact map_smul embed a A.1 }
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro A B hAB
      apply Subtype.ext
      have hval : embed A.1 = embed B.1 := by
        have := congrArg (fun y : LinearMap.ker restOnU => (y.1.1 : V →ₗ[K] W)) hAB
        simpa [Φ] using this
      exact hemb_inj hval
    · intro y
      have hy : restOnU y = 0 := LinearMap.mem_ker.mp y.2
      have hxrest : restProj (y.1.1) = 0 := hy
      have hyrange : y.1.1 ∈ LinearMap.range embed := by
        rw [← hker_rest]
        exact LinearMap.mem_ker.mpr hxrest
      rcases LinearMap.mem_range.mp hyrange with ⟨A, hA⟩
      have hAU : embed A ∈ U := by
        rw [hA]
        exact y.1.2
      let A0 : Wblock := ⟨A, Submodule.mem_comap.mpr hAU⟩
      refine ⟨A0, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hA
  let eW : Wblock ≃ₗ[K] LinearMap.ker restOnU := LinearEquiv.ofBijective Φ hΦ_bij
  have hkerdim : Module.finrank K (LinearMap.ker restOnU) = Module.finrank K Wblock :=
    (LinearEquiv.finrank_eq eW).symm
  have hrnkRest := LinearMap.finrank_range_add_finrank_ker restOnU
  have hUbound : Module.finrank K U ≤ (s * c + k * s + k * c) + Nat.choose s 2 := by
    calc Module.finrank K U
        = Module.finrank K (LinearMap.range restOnU) +
            Module.finrank K (LinearMap.ker restOnU) := hrnkRest.symm
      _ = Module.finrank K (LinearMap.range restOnU) + Module.finrank K Wblock := by
            rw [hkerdim]
      _ ≤ Module.finrank K Rest + Nat.choose s 2 :=
            Nat.add_le_add (Submodule.finrank_le _) hWblock_le
      _ = (s * c + k * s + k * c) + Nat.choose s 2 := by rw [hRest]
  have hprod : Module.finrank K V * Module.finrank K W =
      s * s + (s * c + k * s + k * c) := by
    rw [← hdv, ← hdw]
    ring
  have hRHS : Module.finrank K V * Module.finrank K W - Nat.choose (s + 1) 2 =
      (s * c + k * s + k * c) + Nat.choose s 2 := by
    rw [hprod, sq_eq_choose s]
    have hre : Nat.choose s 2 + Nat.choose (s + 1) 2 + (s * c + k * s + k * c) =
        (Nat.choose s 2 + (s * c + k * s + k * c)) + Nat.choose (s + 1) 2 := by ring
    rw [hre, Nat.add_sub_cancel_right]
    ring
  rw [hRHS]
  exact hUbound



/-- Upper bound in Rubei's affine rank theorem, stated for affine subspaces of
linear maps: every affine subspace of `Hom(V,W)` whose elements have rank at
least `s` has direction dimension at most `dim V * dim W - C(s+1,2)`. -/
theorem affine_rank_upper_linear {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (s : ℕ) (hsV : s ≤ Module.finrank K V) (hsW : s ≤ Module.finrank K W)
    (T0 : V →ₗ[K] W) (U : Submodule K (V →ₗ[K] W))
    (hU : ∀ u ∈ U, s ≤ Module.finrank K (LinearMap.range (T0 + u))) :
    Module.finrank K U ≤
      Module.finrank K V * Module.finrank K W - Nat.choose (s + 1) 2 := by
  classical
  let r : ℕ := min (Module.finrank K V) (Module.finrank K W)
  have hs : s ≤ r := le_min hsV hsW
  let P : ℕ → Prop := fun k =>
    ∀ (T : V →ₗ[K] W) (U : Submodule K (V →ₗ[K] W)),
      (∀ u ∈ U, k ≤ Module.finrank K (LinearMap.range (T + u))) →
      Module.finrank K U ≤
        Module.finrank K V * Module.finrank K W - Nat.choose (k + 1) 2
  have hbase : P r := by
    intro T U hTU
    by_cases hrank : ∃ u ∈ U, Module.finrank K (LinearMap.range (T + u)) = r
    · rcases hrank with ⟨u0, hu0, hrank_u0⟩
      have hU' : ∀ u ∈ U, r ≤
          Module.finrank K (LinearMap.range ((T + u0) + u)) := by
        intro u hu
        have heq : (T + u0) + u = T + (u0 + u) := by abel
        rw [heq]
        exact hTU (u0 + u) (U.add_mem hu0 hu)
      exact affine_rank_upper_of_rank_eq r (T + u0) U hrank_u0 hU'
    · exfalso
      have h0 := hTU 0 U.zero_mem
      rw [add_zero] at h0
      have hner : Module.finrank K (LinearMap.range T) ≠ r := by
        intro heq
        have heq' : Module.finrank K (LinearMap.range (T + 0)) = r := by
          rw [add_zero]
          exact heq
        exact hrank ⟨0, U.zero_mem, heq'⟩
      have hsucc : r + 1 ≤ Module.finrank K (LinearMap.range T) :=
        Nat.succ_le_of_lt (lt_of_le_of_ne h0 (Ne.symm hner))
      have hleV : Module.finrank K (LinearMap.range T) ≤ Module.finrank K V :=
        LinearMap.finrank_range_le T
      have hleW : Module.finrank K (LinearMap.range T) ≤ Module.finrank K W :=
        Submodule.finrank_le _
      have hle : Module.finrank K (LinearMap.range T) ≤ r := le_min hleV hleW
      exact (Nat.not_succ_le_self r) (le_trans hsucc hle)
  have hstep : ∀ k : ℕ, k < r → P (k + 1) → P k := by
    intro k hk ih T U hTU
    by_cases hrank : ∃ u ∈ U, Module.finrank K (LinearMap.range (T + u)) = k
    · rcases hrank with ⟨u0, hu0, hrank_u0⟩
      have hU' : ∀ u ∈ U, k ≤
          Module.finrank K (LinearMap.range ((T + u0) + u)) := by
        intro u hu
        have heq : (T + u0) + u = T + (u0 + u) := by abel
        rw [heq]
        exact hTU (u0 + u) (U.add_mem hu0 hu)
      exact affine_rank_upper_of_rank_eq k (T + u0) U hrank_u0 hU'
    · have hTU' : ∀ u ∈ U, k + 1 ≤
          Module.finrank K (LinearMap.range (T + u)) := by
        intro u hu
        have hle := hTU u hu
        have hne : Module.finrank K (LinearMap.range (T + u)) ≠ k := by
          intro heq
          exact hrank ⟨u, hu, heq⟩
        exact Nat.succ_le_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
      have hb := ih T U hTU'
      refine le_trans hb ?_
      have hchoose_le : Nat.choose (k + 1) 2 ≤ Nat.choose (k + 2) 2 := by
        have h := Nat.choose_succ_succ' (k + 1) 1
        rw [h]
        exact Nat.le_add_left _ _
      exact Nat.sub_le_sub_left hchoose_le _
  have hresult : P s :=
    Nat.decreasingInduction (n := r) (motive := fun m _ => P m) hstep hbase hs
  exact hresult T0 U hU



/-- Upper bound in Rubei's affine rank theorem for matrices. -/
theorem rubei_affine_rank_upper {m n s : ℕ} (hs : s ≤ min m n)
    (S : AffineSubspace K (Matrix (Fin m) (Fin n) K))
    (hne : (S : Set (Matrix (Fin m) (Fin n) K)).Nonempty)
    (hS : ∀ M ∈ S, s ≤ M.rank) :
    Module.finrank K S.direction ≤
      m * n - Nat.choose (s + 1) 2 := by
  classical
  rcases hne with ⟨M0, hM0⟩
  let T0 : (Fin n → K) →ₗ[K] (Fin m → K) := Matrix.toLin' M0
  let U : Submodule K ((Fin n → K) →ₗ[K] (Fin m → K)) :=
    S.direction.map (Matrix.toLin' (R := K) (m := Fin m) (n := Fin n)).toLinearMap
  have hdimU : Module.finrank K U = Module.finrank K S.direction :=
    LinearEquiv.finrank_map_eq (Matrix.toLin' (R := K) (m := Fin m) (n := Fin n))
      S.direction
  have hU : ∀ u ∈ U, s ≤ Module.finrank K (LinearMap.range (T0 + u)) := by
    intro u hu
    rcases Submodule.mem_map.mp hu with ⟨D, hD, rfl⟩
    have hMD : M0 + D ∈ S := by
      have hv := AffineSubspace.vadd_mem_of_mem_direction hD hM0
      simpa [add_comm] using hv
    have hrank : s ≤ (M0 + D).rank := hS (M0 + D) hMD
    have hmap : T0 + (Matrix.toLin' (R := K) (m := Fin m) (n := Fin n)) D =
        Matrix.toLin' (R := K) (m := Fin m) (n := Fin n) (M0 + D) := by
      change Matrix.toLin' M0 + Matrix.toLin' D = Matrix.toLin' (M0 + D)
      exact (map_add _ _ _).symm
    calc s ≤ (M0 + D).rank := hrank
      _ = Module.finrank K (LinearMap.range (Matrix.mulVecLin (M0 + D))) :=
            (Matrix.finrank_range_mulVecLin (M0 + D)).symm
      _ = Module.finrank K (LinearMap.range
            (Matrix.toLin' (R := K) (m := Fin m) (n := Fin n) (M0 + D))) := by
            rw [Matrix.toLin'_apply']
      _ = Module.finrank K (LinearMap.range (T0 + Matrix.toLin' D)) := by rw [hmap]
  have hsV : s ≤ Module.finrank K (Fin n → K) := by
    have := le_trans hs (min_le_right m n)
    simpa using this
  have hsW : s ≤ Module.finrank K (Fin m → K) := by
    have := le_trans hs (min_le_left m n)
    simpa using this
  have hupper := affine_rank_upper_linear s hsV hsW T0 U hU
  rw [hdimU] at hupper
  have hprod : Module.finrank K (Fin n → K) * Module.finrank K (Fin m → K) = m * n := by
    simp [Module.finrank_fin_fun, Nat.mul_comm]
  rw [hprod] at hupper
  exact hupper


end ZpdMinimalRubei

namespace Zpd.PaperMinimalNonunital

universe u

theorem rubeiUpperBound_proved : RubeiUpperBound.{u} := by
  intro K hField m n s hsm S hne hrank
  classical
  letI := hField
  obtain ⟨x0, hx0⟩ := hne
  let L : Matrix (Fin m) (Fin n) K ≃ₗ[K] ((Fin n → K) →ₗ[K] (Fin m → K)) :=
    Matrix.toLin'
  let T0 : (Fin n → K) →ₗ[K] (Fin m → K) := L x0
  let U : Submodule K ((Fin n → K) →ₗ[K] (Fin m → K)) :=
    Submodule.map L.toLinearMap S.direction
  have hsV : s ≤ Module.finrank K (Fin n → K) := by
    have h := le_trans hsm (min_le_right m n)
    simpa only [Module.finrank_pi, Fintype.card_fin] using h
  have hsW : s ≤ Module.finrank K (Fin m → K) := by
    have h := le_trans hsm (min_le_left m n)
    simpa only [Module.finrank_pi, Fintype.card_fin] using h
  have hU : ∀ u ∈ U, s ≤ Module.finrank K (LinearMap.range (T0 + u)) := by
    intro u hu
    rw [Submodule.mem_map] at hu
    obtain ⟨d, hd, rfl⟩ := hu
    have hxd : x0 + d ∈ S := by
      have hv := AffineSubspace.vadd_mem_of_mem_direction hd hx0
      simpa only [vadd_eq_add, add_comm] using hv
    have hrank_ge := hrank (x0 + d) hxd
    have hxrank : (x0 + d).rank =
        Module.finrank K (LinearMap.range (T0 + L.toLinearMap d)) := by
      have h1 : (x0 + d).rank =
          Module.finrank K (LinearMap.range (Matrix.toLin' (x0 + d))) := by
        rw [Matrix.toLin'_apply']
        exact (Matrix.finrank_range_mulVecLin (x0 + d)).symm
      rw [h1, map_add]
      rfl
    rw [← hxrank]
    exact hrank_ge
  have hbound := ZpdMinimalRubei.affine_rank_upper_linear (K := K) (V := Fin n → K)
    (W := Fin m → K) s hsV hsW T0 U hU
  have hfinU : Module.finrank K U = Module.finrank K S.direction :=
    LinearEquiv.finrank_map_eq L S.direction
  have hVW : Module.finrank K (Fin n → K) * Module.finrank K (Fin m → K) = n * m := by
    simp only [Module.finrank_pi, Fintype.card_fin]
  rw [hfinU, hVW, Nat.mul_comm n m] at hbound
  exact hbound

lemma choose_two_succ_eq (k : ℕ) : (k + 1).choose 2 = k * (k + 1) / 2 := by
  rw [Nat.choose_two_right]
  have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hsub, Nat.mul_comm (k + 1) k]

end Zpd.PaperMinimalNonunital

namespace ZpdPapers
namespace TwoStep

theorem matrixSpaceUpper_of_rubeiUpperBound {K : Type u} [Field K]
    (hR : Zpd.PaperMinimalNonunital.RubeiUpperBound.{u}) :
    MatrixSpaceUpper K := by
  intro w k hk1 hkw U hnot
  have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk1
  have hklt : k - 1 < k := Nat.sub_lt hkpos Nat.zero_lt_one
  have hnotprev : rankSpanMatrix K w (k - 1) U ≠ U := hnot (k - 1) hklt
  have hnot_tau : U ≠ Submodule.span K
      {T : Matrix (Fin w) (Fin w) K | T ∈ U ∧ Matrix.rank T ≤ k - 1} := by
    intro heq
    exact hnotprev heq.symm
  have htau : k ≤ Zpd.PaperMinimalNonunital.tau U :=
    Zpd.PaperMinimalNonunital.le_tau_of_not_span (K := K) (w := w) hk1 hnot_tau
  have hbound := Zpd.PaperMinimalNonunital.matrix_space_upper (K := K) (w := w) (k := k)
    hR hk1 hkw U htau
  have hchoose := Zpd.PaperMinimalNonunital.choose_two_succ_eq k
  simpa only [hchoose] using hbound

theorem matrixSpaceUpper_proved {K : Type u} [Field K] : MatrixSpaceUpper K :=
  matrixSpaceUpper_of_rubeiUpperBound (K := K)
    Zpd.PaperMinimalNonunital.rubeiUpperBound_proved.{u}

/-- `thm:two-step`, unconditional. -/
theorem thm_two_step {K A : Type*} [Field K] [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA3 : ∀ x y z : A, x * y * z = 0)
    {k : ℕ} (hk : 2 ≤ k) (hn0 : k ≤ n0 (K := K) (A := A)) :
    k + k * (k + 1) / 2 - 1 ≤ Module.finrank K A :=
  thm_two_step_conditional hA3 (matrixSpaceUpper_proved (K := K)) hk hn0

/-- `thm:two-step` conditional directly on Rubei's upper bound. -/
theorem thm_two_step_of_rubeiUpperBound {K : Type u} {A : Type*} [Field K] [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA3 : ∀ x y z : A, x * y * z = 0)
    (hR : Zpd.PaperMinimalNonunital.RubeiUpperBound.{u})
    {k : ℕ} (hk : 2 ≤ k) (hn0 : k ≤ n0 (K := K) (A := A)) :
    k + k * (k + 1) / 2 - 1 ≤ Module.finrank K A :=
  thm_two_step_conditional hA3 (matrixSpaceUpper_of_rubeiUpperBound hR) hk hn0

end TwoStep
end ZpdPapers

namespace Zpd
namespace PaperMinimalNonunital

/-- Paper wrapper for unconditional `thm:two-step` (item 8). -/
theorem paper_thm_two_step {K A : Type*} [Field K] [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA3 : ∀ x y z : A, x * y * z = 0)
    {k : ℕ} (hk : 2 ≤ k) (hn0 : k ≤ ZpdPapers.n0 (K := K) (A := A)) :
    k + k * (k + 1) / 2 - 1 ≤ Module.finrank K A :=
  ZpdPapers.TwoStep.thm_two_step hA3 hk hn0

end PaperMinimalNonunital
end Zpd
