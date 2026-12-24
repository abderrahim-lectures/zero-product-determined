import Research.Zpd.ZadCalculus

open Research.Zpd

/-!
# Zero action determined modules over truncated polynomial algebras

This file formalizes Theorem `thm:truncated-modules` and Corollary
`cor:truncated-modules` of *Zero Action Determined Modules for Associative
Algebras*.

For a field `K` and `m : ℕ`, the algebra `TruncAlg K m` is the truncated
polynomial algebra `K[t]/(t^m)`, realised as `AdjoinRoot (X^m)`; its standard
`K`-basis is `1, t, ..., t^(m-1)`.  A finite-dimensional module is encoded by a
linear operator `T` with `T^m = 0`; the module laws are not needed in the
tensor calculations, only the linear action
`a • v = ∑ i, coeff_i(a) • T^i v`.

The main results are:
* `mulMap_trunc`, `zadK_trunc`, `zadZ_trunc`: the action, kernel and
  zero-action span of a truncated module;
* `zadZ_J_eq_span`: the span formula for `Z(A_m, J_k)`;
* `finrank_zadZ_J`, `finrank_zadK_J`, `defect_J`: the exact dimensions and
  `δ(A_m, J_k) = binom k 2`;
* `exists_jordan_basis`: every finite-dimensional nilpotent operator over any
  field admits a Jordan-chain basis;
* `zad_iff_tV_eq_zero`, `defect_eq_sum_choose`: the classification and defect
  formula for an arbitrary finite-dimensional module.
-/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace ZadTruncated

/-! ## The truncated polynomial algebra `K[t]/(t^m)` -/

section TruncatedAlgebra

variable {K : Type*} [Field K]

/-- The truncated polynomial algebra `K[t]/(t^m)`, realised as
`AdjoinRoot (X^m)`. -/
abbrev TruncAlg (K : Type*) [Field K] (m : ℕ) : Type _ :=
  AdjoinRoot ((Polynomial.X : Polynomial K) ^ m)

/-- The standard `K`-basis `1, t, ..., t^(m-1)` of `K[t]/(t^m)`. -/
noncomputable def truncBasis (m : ℕ) :
    Module.Basis (Fin m) K (TruncAlg K m) :=
  let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := K) m)
  pb.basis.reindex (finCongr (show pb.dim = m from Polynomial.natDegree_X_pow (R := K) m))

/-- The `i`-th basis vector of `K[t]/(t^m)` is the class of `t^i`. -/
lemma truncBasis_apply (m : ℕ) (i : Fin m) :
    truncBasis (K := K) m i =
      (AdjoinRoot.root ((Polynomial.X : Polynomial K) ^ m)) ^ (i : ℕ) := by
  let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := K) m)
  change (pb.basis.reindex (finCongr (show pb.dim = m from Polynomial.natDegree_X_pow (R := K) m))) i = _
  rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
  have hval : (((finCongr (show pb.dim = m from Polynomial.natDegree_X_pow (R := K) m)).symm i : Fin pb.dim) : ℕ) = i := by
    simp [finCongr_apply]
  rw [hval]
  rfl

/-- `t^m = 0` in `K[t]/(t^m)`. -/
lemma root_pow_m (m : ℕ) :
    (AdjoinRoot.root ((Polynomial.X : Polynomial K) ^ m)) ^ m = 0 := by
  have h : (AdjoinRoot.mk ((Polynomial.X : Polynomial K) ^ m))
      ((Polynomial.X : Polynomial K) ^ m) = 0 := AdjoinRoot.mk_self
  rw [map_pow, AdjoinRoot.mk_X] at h
  exact h

/-- All powers `t^n` with `n ≥ m` vanish in `K[t]/(t^m)`. -/
lemma root_pow_eq_zero {m n : ℕ} (hn : m ≤ n) :
    (AdjoinRoot.root ((Polynomial.X : Polynomial K) ^ m)) ^ n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, root_pow_m m, zero_mul]

/-- The dimension of `K[t]/(t^m)` is `m`. -/
lemma finrank_truncAlg (m : ℕ) : Module.finrank K (TruncAlg K m) = m := by
  rw [Module.finrank_eq_card_basis (truncBasis (K := K) m)]
  simp only [Fintype.card_fin]

/-- Coefficient extraction on the standard basis. -/
noncomputable def truncCoeff (m : ℕ) (a : TruncAlg K m) (i : Fin m) : K :=
  (truncBasis (K := K) m).repr a i

/-- Expansion of an element of `K[t]/(t^m)` in the standard basis. -/
lemma trunc_sum_repr (m : ℕ) (a : TruncAlg K m) :
    ∑ i : Fin m, truncCoeff m a i • truncBasis (K := K) m i = a :=
  (truncBasis (K := K) m).sum_repr a

end TruncatedAlgebra

/-! ## The linear action attached to a linear operator -/

section TruncatedAction

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The linear map `K[t]/(t^m) →ₗ End_K(V)` sending `t^i` to `T^i`. -/
noncomputable def truncActionLin (m : ℕ) (T : V →ₗ[K] V) :
    TruncAlg K m →ₗ[K] (V →ₗ[K] V) where
  toFun a := ∑ i : Fin m, truncCoeff m a i • (T ^ (i : ℕ))
  map_add' a b := by
    simp only [truncCoeff, map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [truncCoeff, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, RingHom.id_apply]

/-- The bilinear action `A_m × V → V`, `(a, v) ↦ ∑ i, coeff_i(a) • T^i v`. -/
noncomputable def truncAction (m : ℕ) (T : V →ₗ[K] V) :
    TruncAlg K m →ₗ[K] V →ₗ[K] V :=
  truncActionLin m T

/-- On the basis element `t^i`, the action is `T^i`. -/
lemma truncAction_basis (m : ℕ) (T : V →ₗ[K] V) (i : Fin m) (v : V) :
    truncAction m T (truncBasis (K := K) m i) v = (T ^ (i : ℕ)) v := by
  change (∑ j : Fin m, truncCoeff m (truncBasis (K := K) m i) j • (T ^ (j : ℕ))) v = _
  rw [LinearMap.sum_apply]
  have hcoeff : ∀ j : Fin m,
      truncCoeff m (truncBasis (K := K) m i) j = if j = i then (1 : K) else 0 := by
    intro j
    rw [truncCoeff, Module.Basis.repr_self]
    exact Finsupp.single_apply
  simp only [hcoeff, LinearMap.smul_apply]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, one_smul]
  · intro j _ hji
    simp only [hji, ite_false, zero_smul, LinearMap.zero_apply]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The action map attached to `T` is surjective when `m ≥ 1`: the class of `1`
(the basis element `t^0`) acts as the identity. -/
lemma actTensor_truncAction_surjective {m : ℕ} (hm : 1 ≤ m) (T : V →ₗ[K] V) :
    Function.Surjective (Zad.actTensor (truncAction (K := K) m T)) := by
  intro v
  refine ⟨truncBasis (K := K) m ⟨0, hm⟩ ⊗ₜ[K] v, ?_⟩
  rw [Zad.actTensor_tmul, truncAction_basis]
  simp only [pow_zero, one_apply_eq_self]

/-- Expansion of the action in the basis of `A_m`. -/
lemma truncAction_apply_expand (m : ℕ) (T : V →ₗ[K] V) (a : TruncAlg K m) (v : V) :
    truncAction m T a v = ∑ i : Fin m, truncCoeff m a i • (T ^ (i : ℕ)) v := by
  change (∑ i : Fin m, truncCoeff m a i • (T ^ (i : ℕ))) v = _
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

end TruncatedAction

/-! ## The cyclic module `J_k = K[t]/(t^k)` -/

section JordanBlock

variable {K : Type*} [Field K]

/-- The vector space underlying the cyclic module `J_k = K[t]/(t^k)`:
coefficient vectors indexed by `Fin k`. -/
abbrev JMod (K : Type*) [Field K] (k : ℕ) := Fin k → K

/-- The standard basis `e_0, ..., e_{k-1}` of `J_k`. -/
noncomputable def stdBasis (k : ℕ) : Module.Basis (Fin k) K (JMod K k) :=
  Pi.basisFun K (Fin k)

/-- The `b`-th standard basis vector is `Pi.single b 1`. -/
lemma stdBasis_apply (k : ℕ) (b : Fin k) :
    stdBasis (K := K) k b = Pi.single b (1 : K) :=
  Pi.basisFun_apply K (Fin k) b

/-- The nilpotent Jordan shift `T_k` on `J_k`: `T_k e_b = e_{b+1}` for
`b + 1 < k`, and `T_k e_{k-1} = 0`. -/
noncomputable def jordanShift (k : ℕ) : JMod K k →ₗ[K] JMod K k where
  toFun v j := if _h : 0 < (j : ℕ) then
    v ⟨(j : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ else 0
  map_add' v w := by
    funext j
    by_cases h : 0 < (j : ℕ)
    · simp only [Pi.add_apply, h, dite_true]
    · simp only [Pi.add_apply, h, dite_false, add_zero]
  map_smul' c v := by
    funext j
    by_cases h : 0 < (j : ℕ)
    · simp only [Pi.smul_apply, h, dite_true, smul_eq_mul, RingHom.id_apply]
    · simp only [Pi.smul_apply, h, dite_false, smul_zero]

/-- Coordinate formula for `jordanShift`. -/
lemma jordanShift_apply (k : ℕ) (v : JMod K k) (j : Fin k) :
    (jordanShift (K := K) k v) j =
      if _h : 0 < (j : ℕ) then
        v ⟨(j : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ else 0 := rfl

/-- `j - 1 < j` for a positive natural number `j`. -/
lemma nat_sub_one_lt {j : ℕ} (h : 0 < j) : j - 1 < j :=
  Nat.sub_lt h Nat.zero_lt_one

/-- Coordinate formula for powers of `jordanShift`: `(T_k^a v)_j = v_{j-a}`
if `a ≤ j`, and `0` otherwise. -/
lemma jordanShift_pow_apply (k a : ℕ) (v : JMod K k) (j : Fin k) :
    ((jordanShift (K := K) k ^ a) v) j =
      if h : a ≤ (j : ℕ) then
        v ⟨(j : ℕ) - a, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ else 0 := by
  induction a generalizing j with
  | zero =>
      rw [pow_zero, one_apply_eq_self]
      rw [dite_eq_left (Nat.zero_le (j : ℕ))]
      congr 1
  | succ a ih =>
      rw [pow_succ']
      by_cases hpos : 0 < (j : ℕ)
      · rw [mul_apply_eq_comp, jordanShift_apply]
        rw [dite_eq_left hpos]
        rw [ih]
        by_cases hle : a + 1 ≤ (j : ℕ)
        · rw [dite_eq_left hle]
          have hle' : a ≤ (j : ℕ) - 1 := by
            have h := Nat.sub_le_sub_right hle 1
            rw [Nat.add_sub_cancel] at h
            exact h
          rw [dite_eq_left hle']
          congr 1
          apply Fin.ext
          simp only
          rw [Nat.sub_sub, Nat.add_comm]
        · rw [dite_eq_right hle]
          have hnot : ¬ a ≤ (j : ℕ) - 1 := by
            intro h
            apply hle
            have hlt : (j : ℕ) - 1 < (j : ℕ) := nat_sub_one_lt hpos
            exact Nat.succ_le_of_lt (lt_of_le_of_lt h hlt)
          rw [dite_eq_right hnot]
      · rw [mul_apply_eq_comp, jordanShift_apply]
        rw [dite_eq_right hpos]
        have hj0 : (j : ℕ) = 0 := Nat.eq_zero_of_not_pos hpos
        have hle : ¬ a + 1 ≤ (j : ℕ) := by rw [hj0]; exact Nat.not_succ_le_zero a
        rw [dite_eq_right hle]

/-- The action of `jordanShift ^ a` on a standard basis vector. -/
lemma jordanShift_pow_single (k a : ℕ) (b : Fin k) :
    (jordanShift (K := K) k ^ a) (stdBasis (K := K) k b) =
      if h : (b : ℕ) + a < k then
        stdBasis (K := K) k ⟨(b : ℕ) + a, h⟩ else 0 := by
  funext j
  rw [jordanShift_pow_apply]
  by_cases h : (b : ℕ) + a < k
  · simp only [h, dite_true, stdBasis_apply, Pi.single_apply]
    by_cases hle : a ≤ (j : ℕ)
    · simp only [hle, dite_true]
      by_cases hj : (j : ℕ) = (b : ℕ) + a
      · have hidx : (⟨(j : ℕ) - a, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin k) = b := by
          apply Fin.ext
          simp only [Fin.val_mk]
          rw [hj, Nat.add_sub_cancel]
        have hfin : (⟨(b : ℕ) + a, h⟩ : Fin k) = j := by
          apply Fin.ext
          simp only [Fin.val_mk]
          exact hj.symm
        simp only [hidx, hfin, ite_true]
      · have hidx_ne : ¬ (⟨(j : ℕ) - a, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin k) = b := by
          intro hEq
          apply hj
          have hv := congrArg Fin.val hEq
          simp only [Fin.val_mk] at hv
          rw [← Nat.sub_add_cancel hle, hv]
        have hfin_ne : ¬ j = (⟨(b : ℕ) + a, h⟩ : Fin k) := by
          intro hEq
          apply hj
          have hv := congrArg Fin.val hEq
          simp only [Fin.val_mk] at hv
          exact hv
        simp only [hidx_ne, hfin_ne, ite_false]
    · simp only [hle, dite_false, Pi.zero_apply]
      have hfin_ne : ¬ j = (⟨(b : ℕ) + a, h⟩ : Fin k) := by
        intro hEq
        have hv := congrArg Fin.val hEq
        simp only [Fin.val_mk] at hv
        have hjlt : (j : ℕ) < a := Nat.lt_of_not_le hle
        have hale : a ≤ (b : ℕ) + a := Nat.le_add_left a (b : ℕ)
        have hlt : (j : ℕ) < (b : ℕ) + a := lt_of_lt_of_le hjlt hale
        rw [hv] at hlt
        exact Nat.lt_irrefl _ hlt
      simp only [hfin_ne, ite_false]
  · simp only [h, dite_false, Pi.zero_apply, stdBasis_apply, Pi.single_apply]
    by_cases hle : a ≤ (j : ℕ)
    · simp only [hle, dite_true]
      have hidx_ne : ¬ (⟨(j : ℕ) - a, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin k) = b := by
        intro hEq
        apply h
        have hv := congrArg Fin.val hEq
        simp only [Fin.val_mk] at hv
        rw [← hv, Nat.sub_add_cancel hle]
        exact j.isLt
      simp only [hidx_ne, ite_false]
    · simp only [hle, dite_false]

/-- `jordanShift k` is nilpotent of index `k`. -/
lemma jordanShift_pow_k_eq_zero (k : ℕ) : jordanShift (K := K) k ^ k = 0 := by
  apply (stdBasis (K := K) k).ext
  intro b
  rw [jordanShift_pow_single]
  have h : ¬ (b : ℕ) + k < k :=
    Nat.not_lt_of_le (Nat.le_add_left k (b : ℕ))
  simp only [h, dite_false, LinearMap.zero_apply]

/-- The bilinear action of `A_m` on the cyclic module `J_k`. -/
noncomputable def truncActionJ (m k : ℕ) :
    TruncAlg K m →ₗ[K] JMod K k →ₗ[K] JMod K k :=
  truncAction m (jordanShift k)

lemma truncActionJ_basis (m k : ℕ) (a : Fin m) (b : Fin k) :
    truncActionJ (K := K) m k (truncBasis (K := K) m a) (stdBasis (K := K) k b) =
      if h : (b : ℕ) + (a : ℕ) < k then
        stdBasis (K := K) k ⟨(b : ℕ) + (a : ℕ), h⟩ else 0 := by
  rw [truncActionJ, truncAction_basis, jordanShift_pow_single]

end JordanBlock

/-! ## Jordan-chain bases and the zero-action span -/

/-! ### A scalar convolution lemma

If the product of two truncated coefficient polynomials has zero
coefficients below degree `k`, then every product `x_a w_b` with
`a + b < k` vanishes.  This is the coefficient form of the fact that
`K[t]/(t^k)` has no zero divisors other than the ones coming from
`t^k = 0`. -/

section ScalarConvolution

variable {K : Type*} [Field K]

/-- The polynomial attached to a finite coefficient vector. -/
noncomputable def finPoly {n : ℕ} (f : Fin n → K) : Polynomial K :=
  ∑ i : Fin n, Polynomial.monomial (i : ℕ) (f i)

/-- Coefficients of `finPoly f`. -/
lemma finPoly_coeff {n : ℕ} (f : Fin n → K) (d : ℕ) :
    (finPoly f).coeff d = if h : d < n then f ⟨d, h⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply]
  rw [finPoly]
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hd : d < n
  · rw [dite_eq_left hd]
    have hmem : (⟨d, hd⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single (⟨d, hd⟩ : Fin n)]
    · simp only [ite_true]
    · intro b _ hb
      have hne : d ≠ (b : ℕ) := by
        intro heq
        apply hb
        exact Fin.ext heq.symm
      simp only [hne, ite_false]
    · intro hnot
      exact absurd hmem hnot
  · rw [dite_eq_right hd]
    apply Finset.sum_eq_zero
    intro b _
    have hne : d ≠ (b : ℕ) := by
      intro heq
      apply hd
      rw [heq]
      exact b.isLt
    simp only [hne, ite_false]

/-- Coefficient formula for `finPoly f` in its degree range. -/
lemma coeff_finPoly_of_lt {n : ℕ} (f : Fin n → K) {d : ℕ} (hd : d < n) :
    (finPoly f).coeff d = f ⟨d, hd⟩ := by
  rw [finPoly_coeff, dite_eq_left hd]

/-- Coefficients of a product of two finite coefficient polynomials. -/
lemma coeff_finPoly_mul {m k : ℕ} (hkm : k ≤ m) (x : Fin m → K) (w : Fin k → K)
    (c : Fin k) :
    (finPoly x * finPoly w).coeff (c : ℕ) =
      ∑ a : Fin m, if h : (a : ℕ) ≤ (c : ℕ) then
        x a * w ⟨(c : ℕ) - (a : ℕ), lt_of_le_of_lt (Nat.sub_le _ _) c.isLt⟩ else 0 := by
  rw [Polynomial.coeff_mul (finPoly x) (finPoly w) (c : ℕ),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (finPoly x).coeff i * (finPoly w).coeff j) (c : ℕ)]
  have hmc : (c : ℕ) < m := lt_of_lt_of_le c.isLt hkm
  have hR : (∑ a : Fin m, if h : (a : ℕ) ≤ (c : ℕ) then
        x a * w ⟨(c : ℕ) - (a : ℕ), lt_of_le_of_lt (Nat.sub_le _ _) c.isLt⟩ else 0)
      = ∑ i ∈ Finset.range m, if hi : i < m then
          (if i ≤ (c : ℕ) then
            x ⟨i, hi⟩ * w ⟨(c : ℕ) - i, lt_of_le_of_lt (Nat.sub_le _ _) c.isLt⟩ else 0)
          else 0 := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i < m
    · simp only [hi, dite_true]
      by_cases hle : i ≤ (c : ℕ)
      · simp only [hle, dite_true, ite_true]
      · simp only [hle, dite_false, ite_false]
    · simp only [hi, dite_false]
  rw [hR]
  have hsub : Finset.range ((c : ℕ) + 1) ⊆ Finset.range m := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    exact lt_of_lt_of_le hi (Nat.succ_le_of_lt hmc)
  have htrim : (∑ i ∈ Finset.range m, if hi : i < m then
          (if i ≤ (c : ℕ) then
            x ⟨i, hi⟩ * w ⟨(c : ℕ) - i, lt_of_le_of_lt (Nat.sub_le _ _) c.isLt⟩ else 0)
          else 0)
      = ∑ i ∈ Finset.range ((c : ℕ) + 1), if hi : i < m then
          (if i ≤ (c : ℕ) then
            x ⟨i, hi⟩ * w ⟨(c : ℕ) - i, lt_of_le_of_lt (Nat.sub_le _ _) c.isLt⟩ else 0)
          else 0 := by
    symm
    apply Finset.sum_subset hsub
    intro i hi hnot
    have hnot' : ¬ i < (c : ℕ) + 1 := by
      simpa only [Finset.mem_range] using hnot
    have hge : (c : ℕ) + 1 ≤ i := Nat.le_of_not_lt hnot'
    have hgt : (c : ℕ) < i := Nat.lt_of_succ_le hge
    have hnotle : ¬ i ≤ (c : ℕ) := Nat.not_le_of_gt hgt
    by_cases him : i < m
    · simp only [him, dite_true, hnotle, ite_false]
    · simp only [him, dite_false]
  rw [htrim]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have him : i < m := lt_of_lt_of_le hi (Nat.succ_le_of_lt hmc)
  have hik : i < k := lt_of_lt_of_le hi (Nat.succ_le_of_lt c.isLt)
  have hcik : (c : ℕ) - i < k := lt_of_le_of_lt (Nat.sub_le _ _) c.isLt
  have hle : i ≤ (c : ℕ) := Nat.le_of_lt_succ hi
  rw [finPoly_coeff, finPoly_coeff]
  rw [dite_eq_left him, dite_eq_left hcik, dite_eq_left him]
  simp only [hle, ite_true]

/-- If the convolution product of `x` and `w` has all coefficients below
`k` equal to zero, then `x_a * w_b = 0` whenever `a + b < k`. -/
lemma scalar_conv_zero {m k : ℕ} (x : Fin m → K) (w : Fin k → K)
    (hconv : ∀ c : Fin k, (finPoly x * finPoly w).coeff (c : ℕ) = 0) :
    ∀ (a : Fin m) (b : Fin k), (a : ℕ) + (b : ℕ) < k → x a * w b = 0 := by
  by_cases hx : finPoly x = 0
  · intro a b _
    have hxa : x a = 0 := by
      have h := coeff_finPoly_of_lt x a.isLt
      rw [hx, Polynomial.coeff_zero] at h
      exact h.symm
    simp only [hxa, zero_mul]
  by_cases hw : finPoly w = 0
  · intro a b _
    have hwb : w b = 0 := by
      have h := coeff_finPoly_of_lt w b.isLt
      rw [hw, Polynomial.coeff_zero] at h
      exact h.symm
    simp only [hwb, mul_zero]
  have hpq : finPoly x * finPoly w ≠ 0 := mul_ne_zero hx hw
  have hcoeffzero : ∀ d < k, (finPoly x * finPoly w).coeff d = 0 := by
    intro d hd
    exact hconv ⟨d, hd⟩
  have hk_le : k ≤ (finPoly x * finPoly w).natTrailingDegree :=
    Polynomial.le_natTrailingDegree hpq hcoeffzero
  rw [Polynomial.natTrailingDegree_mul hx hw] at hk_le
  intro a b hab
  by_cases ha : (a : ℕ) < (finPoly x).natTrailingDegree
  · have h0 := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree ha
    have hxa : x a = 0 := by
      rw [← coeff_finPoly_of_lt x a.isLt]
      exact h0
    simp only [hxa, zero_mul]
  · have hb : (b : ℕ) < (finPoly w).natTrailingDegree := by
      have ha' : (finPoly x).natTrailingDegree ≤ (a : ℕ) := Nat.le_of_not_lt ha
      have h1 : (finPoly x).natTrailingDegree + (b : ℕ) ≤ (a : ℕ) + (b : ℕ) :=
        Nat.add_le_add_right ha' (b : ℕ)
      have h2 : (a : ℕ) + (b : ℕ) <
          (finPoly x).natTrailingDegree + (finPoly w).natTrailingDegree :=
        lt_of_lt_of_le hab hk_le
      have h3 : (finPoly x).natTrailingDegree + (b : ℕ) <
          (finPoly x).natTrailingDegree + (finPoly w).natTrailingDegree :=
        lt_of_le_of_lt h1 h2
      exact Nat.lt_of_add_lt_add_left h3
    have h0 := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hb
    have hwb : w b = 0 := by
      rw [← coeff_finPoly_of_lt w b.isLt]
      exact h0
    simp only [hwb, mul_zero]

end ScalarConvolution

section GeneralJordan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {ι : Type*} [Fintype ι]
  {T : V →ₗ[K] V} {k : ι → ℕ} {b : Module.Basis (Σ i : ι, Fin (k i)) K V}

/-- A Jordan-chain basis of a linear operator `T`: the basis is indexed by
pairs `(i, j)` with `i` a block and `j < k i` a position in that block, and `T`
shifts the position up by one and kills the top of each block. -/
structure JordanBasis (T : V →ₗ[K] V) (k : ι → ℕ)
    (b : Module.Basis (Σ i : ι, Fin (k i)) K V) : Prop where
  /-- Every block has positive length. -/
  pos : ∀ i, 1 ≤ k i
  /-- `T` acts as the nilpotent Jordan shift on each block. -/
  shift : ∀ (i : ι) (j : Fin (k i)),
    T (b ⟨i, j⟩) =
      if h : (j : ℕ) + 1 < k i then b ⟨i, ⟨(j : ℕ) + 1, h⟩⟩ else 0

/-- Powers of `T` on a Jordan-chain basis vector. -/
lemma JordanBasis.pow_shift (hJ : JordanBasis (K := K) T k b) (a : ℕ) (i : ι) (j : Fin (k i)) :
    (T ^ a) (b ⟨i, j⟩) =
      if h : (j : ℕ) + a < k i then b ⟨i, ⟨(j : ℕ) + a, h⟩⟩ else 0 := by
  induction a with
  | zero =>
      rw [pow_zero, one_apply_eq_self]
      have h : (j : ℕ) + 0 < k i := by simpa only [Nat.add_zero] using j.isLt
      rw [dite_eq_left h]
      congr 1
  | succ a ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      by_cases h : (j : ℕ) + a < k i
      · rw [dite_eq_left h]
        rw [hJ.shift]
        by_cases h' : (j : ℕ) + (a + 1) < k i
        · have h2 : ((⟨(j : ℕ) + a, h⟩ : Fin (k i)) : ℕ) + 1 < k i := by
            simp only [Fin.val_mk]
            rw [Nat.add_assoc]
            exact h'
          rw [dite_eq_left h2, dite_eq_left h']
          congr 1
        · have h2 : ¬ ((⟨(j : ℕ) + a, h⟩ : Fin (k i)) : ℕ) + 1 < k i := by
            simp only [Fin.val_mk]
            rw [Nat.add_assoc]
            exact h'
          rw [dite_eq_right h2, dite_eq_right h']
      · rw [dite_eq_right h]
        have h' : ¬ (j : ℕ) + (a + 1) < k i := by
          intro hc
          apply h
          rw [← Nat.add_assoc] at hc
          exact lt_trans (Nat.lt_succ_self _) hc
        rw [dite_eq_right h']
        exact map_zero T

/-- The coordinate functional at a Jordan-basis vector, applied to `T^a` of a
basis vector in the same block, is `1` exactly when the shifted index equals
the coordinate index. -/
lemma JordanBasis.coord_pow_same_block (hJ : JordanBasis (K := K) T k b)
    (a : ℕ) (i : ι) (j c : Fin (k i)) :
    b.coord ⟨i, c⟩ ((T ^ a) (b ⟨i, j⟩)) =
      if (j : ℕ) + a = (c : ℕ) then (1 : K) else 0 := by
  classical
  rw [Module.Basis.coord_apply, hJ.pow_shift]
  by_cases h : (j : ℕ) + a < k i
  · rw [dite_eq_left h, Module.Basis.repr_self]
    rw [Finsupp.single_apply]
    by_cases heq : (j : ℕ) + a = (c : ℕ)
    · have hfin : (⟨i, ⟨(j : ℕ) + a, h⟩⟩ : Σ i' : ι, Fin (k i')) = ⟨i, c⟩ := by
        exact Sigma.ext rfl (heq_of_eq (Fin.ext heq))
      rw [if_pos heq, if_pos hfin.symm]
    · have hfin : (⟨i, ⟨(j : ℕ) + a, h⟩⟩ : Σ i' : ι, Fin (k i')) ≠ ⟨i, c⟩ := by
        intro hEq
        apply heq
        have hv := congrArg (fun x : Σ i' : ι, Fin (k i') => (x.2 : ℕ)) hEq
        simpa only using hv
      rw [if_neg heq, if_neg (Ne.symm hfin)]
  · rw [dite_eq_right h, map_zero, Finsupp.zero_apply]
    have heq : ¬ (j : ℕ) + a = (c : ℕ) := by
      intro he
      apply h
      rw [he]
      exact c.isLt
    rw [if_neg heq]

/-- The coordinate functional at a Jordan-basis vector, applied to `T^a` of a
basis vector in a different block, vanishes. -/
lemma JordanBasis.coord_pow_other_block (hJ : JordanBasis (K := K) T k b)
    (a : ℕ) {i i' : ι} (hne : i' ≠ i) (j : Fin (k i')) (c : Fin (k i)) :
    b.coord ⟨i, c⟩ ((T ^ a) (b ⟨i', j⟩)) = 0 := by
  classical
  rw [Module.Basis.coord_apply, hJ.pow_shift]
  by_cases h : (j : ℕ) + a < k i'
  · rw [dite_eq_left h, Module.Basis.repr_self, Finsupp.single_apply]
    have hfin : (⟨i', ⟨(j : ℕ) + a, h⟩⟩ : Σ i'' : ι, Fin (k i'')) ≠ ⟨i, c⟩ := by
      intro hEq
      apply hne
      have hv := congrArg Sigma.fst hEq
      exact hv
    rw [if_neg (Ne.symm hfin)]
  · rw [dite_eq_right h, map_zero, Finsupp.zero_apply]

/-- Coefficient of `T^a v` in a Jordan-chain basis. -/
lemma JordanBasis.coeff_pow (hJ : JordanBasis (K := K) T k b) (a : ℕ) (v : V)
    (i : ι) (c : Fin (k i)) :
    b.repr ((T ^ a) v) ⟨i, c⟩ =
      if h : a ≤ (c : ℕ) then
        b.repr v ⟨i, ⟨(c : ℕ) - a, lt_of_le_of_lt (Nat.sub_le _ _) c.isLt⟩⟩ else 0 := by
  classical
  rw [← Module.Basis.coord_apply]
  have hcoord : b.coord ⟨i, c⟩ ((T ^ a) v) =
      ∑ σ : Σ i' : ι, Fin (k i'),
        b.repr v σ * b.coord ⟨i, c⟩ ((T ^ a) (b σ)) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hcoord, Fintype.sum_sigma]
  have hinner : ∀ i' : ι,
      (∑ j : Fin (k i'), b.repr v ⟨i', j⟩ * b.coord ⟨i, c⟩ ((T ^ a) (b ⟨i', j⟩))) =
        if i' = i then
          (if h : a ≤ (c : ℕ) then
            b.repr v ⟨i, ⟨(c : ℕ) - a, lt_of_le_of_lt (Nat.sub_le _ _) c.isLt⟩⟩ else 0)
        else 0 := by
    intro i'
    by_cases hieq : i' = i
    · subst hieq
      rw [if_pos rfl]
      -- sum over the block, using `coord_pow_same_block`
      have hsum : (∑ j : Fin (k i'),
            b.repr v ⟨i', j⟩ * b.coord ⟨i', c⟩ ((T ^ a) (b ⟨i', j⟩))) =
          ∑ j : Fin (k i'),
            b.repr v ⟨i', j⟩ * (if (j : ℕ) + a = (c : ℕ) then (1 : K) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hJ.coord_pow_same_block]
      rw [hsum]
      by_cases hle : a ≤ (c : ℕ)
      · rw [dite_eq_left hle]
        let j0 : Fin (k i') :=
          ⟨(c : ℕ) - a, lt_of_le_of_lt (Nat.sub_le _ _) c.isLt⟩
        have hj0 : (j0 : ℕ) + a = (c : ℕ) := by
          change ((c : ℕ) - a) + a = (c : ℕ)
          exact Nat.sub_add_cancel hle
        rw [Finset.sum_eq_single j0]
        · rw [if_pos hj0, mul_one]
        · intro j _ hjne
          by_cases heq : (j : ℕ) + a = (c : ℕ)
          · exfalso
            apply hjne
            apply Fin.ext
            change (j : ℕ) = (c : ℕ) - a
            rw [← heq, Nat.add_sub_cancel]
          · rw [if_neg heq, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ j0) hnot
      · rw [dite_eq_right hle]
        apply Finset.sum_eq_zero
        intro j _
        have heq : ¬ (j : ℕ) + a = (c : ℕ) := by
          intro he
          apply hle
          rw [← he]
          exact Nat.le_add_left a (j : ℕ)
        rw [if_neg heq, mul_zero]
    · rw [if_neg hieq]
      apply Finset.sum_eq_zero
      intro j _
      rw [hJ.coord_pow_other_block a hieq j c, mul_zero]
  simp only [hinner]
  rw [Finset.sum_eq_single i]
  · simp only [if_true]
  · intro i' _ hne
    rw [if_neg hne]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

/-- Coordinate of the truncated action in a Jordan-chain basis. -/
lemma JordanBasis.repr_truncAction (hJ : JordanBasis (K := K) T k b)
    (m : ℕ) (x : TruncAlg K m) (v : V) (i : ι) (c : Fin (k i)) :
    b.repr (truncAction m T x v) ⟨i, c⟩ =
      ∑ a : Fin m, if h : (a : ℕ) ≤ (c : ℕ) then
        truncCoeff m x a *
          b.repr v ⟨i, ⟨(c : ℕ) - (a : ℕ), lt_of_le_of_lt (Nat.sub_le _ _) c.isLt⟩⟩
      else 0 := by
  rw [← Module.Basis.coord_apply, truncAction_apply_expand]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, hJ.coeff_pow]
  by_cases h : (a : ℕ) ≤ (c : ℕ)
  · simp only [h, dite_true]
  · simp only [h, dite_false, mul_zero]

/-- The index set of allowed zero tensors for a Jordan-chain basis: the pair
`(a, (i, j))` corresponds to `t^a ⊗ b_{i,j}`, which has zero action exactly
when `j + a ≥ k i`. -/
def JordanAllowed (m : ℕ) (k : ι → ℕ) : Set (Fin m × Σ i : ι, Fin (k i)) :=
  {p | k p.2.1 ≤ (p.2.2 : ℕ) + (p.1 : ℕ)}

/-- The zero-action tensor span in a Jordan-chain basis is spanned by the
basis tensors `t^a ⊗ b_{i,j}` with `j + a ≥ k i`. -/
lemma JordanBasis.zadZ_truncAction_eq_span (hJ : JordanBasis (K := K) T k b)
    (m : ℕ) (hlen : ∀ i, k i ≤ m) :
    Zad.zadZ (truncAction m T) =
      Submodule.span K ((truncBasis (K := K) m).tensorProduct b '' JordanAllowed m k) := by
  classical
  let B := (truncBasis (K := K) m).tensorProduct b
  let S := JordanAllowed m k
  apply le_antisymm
  · rw [Zad.zadZ, Submodule.span_le]
    rintro t ⟨x, v, hxv, rfl⟩
    change x ⊗ₜ[K] v ∈ Submodule.span K (B '' S)
    rw [Module.Basis.mem_span_image B]
    intro p hp
    rcases p with ⟨a, σ⟩
    rcases σ with ⟨i, j⟩
    by_contra hpS
    simp only [S, JordanAllowed, Set.mem_ofPred_eq, not_le] at hpS
    have hconv : ∀ c : Fin (k i),
        (finPoly (fun a : Fin m => truncCoeff m x a)
          * finPoly (fun j : Fin (k i) => b.repr v ⟨i, j⟩)).coeff (c : ℕ) = 0 := by
      intro c
      rw [coeff_finPoly_mul (hlen i) (fun a : Fin m => truncCoeff m x a)
        (fun j : Fin (k i) => b.repr v ⟨i, j⟩) c]
      rw [← hJ.repr_truncAction m x v i c, hxv]
      simp only [map_zero, Finsupp.zero_apply]
    have hprod := scalar_conv_zero (m := m) (k := k i)
      (fun a : Fin m => truncCoeff m x a)
      (fun j : Fin (k i) => b.repr v ⟨i, j⟩) hconv a j (by rw [Nat.add_comm]; exact hpS)
    have hcoord : B.repr (x ⊗ₜ[K] v) (a, ⟨i, j⟩) = 0 := by
      have h := Module.Basis.tensorProduct_repr_tmul_apply
        (truncBasis (K := K) m) b x v a ⟨i, j⟩
      rw [h]
      rw [smul_eq_mul, mul_comm]
      change truncCoeff m x a * b.repr v ⟨i, j⟩ = 0
      exact hprod
    exact (Finsupp.mem_support_iff.mp hp) hcoord
  · rw [Submodule.span_le]
    rintro t ⟨p, hpS, rfl⟩
    rcases p with ⟨a, σ⟩
    rcases σ with ⟨i, j⟩
    simp only [JordanAllowed, Set.mem_ofPred_eq] at hpS
    rw [Module.Basis.tensorProduct_apply]
    apply Zad.tmul_mem_zadZ
    rw [truncAction_basis, hJ.pow_shift]
    have hnot : ¬ (j : ℕ) + (a : ℕ) < k i := Nat.not_lt.mpr hpS
    rw [dite_eq_right hnot]


/-! ## The standard Jordan block `J_k` -/

section JordanBlockResults

variable {K : Type*} [Field K]

/-- Dimension of the standard Jordan block `J_k = Fin k → K`. -/
lemma finrank_JMod (k : ℕ) : Module.finrank K (JMod K k) = k := by
  rw [Module.finrank_eq_card_basis (stdBasis (K := K) k)]
  simp only [Fintype.card_fin]

/-- The basis vector `stdBasis k j` as a vector in the reindexed Jordan basis
with index `Σ i : Unit, Fin k`. -/
lemma stdJordanBasisVec_apply (k : ℕ) (i : Unit) (j : Fin k) :
    ((stdBasis (K := K) k).reindex
      (Equiv.uniqueSigma (fun _ : Unit => Fin k)).symm) ⟨i, j⟩ =
      stdBasis (K := K) k j := by
  cases i
  rw [Module.Basis.reindex_apply]
  rfl

/-- The standard basis of `J_k` packaged as a Jordan-chain basis of the
Jordan shift `jordanShift k`. -/
noncomputable def stdJordanBasis (k : ℕ) (hk : 1 ≤ k) :
    JordanBasis (K := K) (jordanShift k) (fun _ : Unit => k)
      ((stdBasis (K := K) k).reindex
        (Equiv.uniqueSigma (fun _ : Unit => Fin k)).symm) where
  pos := fun _ => hk
  shift := by
    intro i j
    rw [stdJordanBasisVec_apply]
    rw [← pow_one (jordanShift (K := K) k), jordanShift_pow_single k 1 j]
    by_cases h : (j : ℕ) + 1 < k
    · rw [dite_eq_left h, dite_eq_left h, stdJordanBasisVec_apply]
    · rw [dite_eq_right h, dite_eq_right h]

/-- The monomial span formula for `Z(A_m, J_k)`: it is spanned by the pure
tensors `t^a ⊗ \bar t^b` with `a + b ≥ k`. -/
theorem zadZ_J_eq_monomials (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    Zad.zadZ (truncActionJ (K := K) m k) =
      Submodule.span K {T : TruncAlg K m ⊗[K] JMod K k |
        ∃ (a : Fin m) (b : Fin k), k ≤ (b : ℕ) + (a : ℕ) ∧
          T = truncBasis (K := K) m a ⊗ₜ[K] stdBasis (K := K) k b} := by
  classical
  let hJ : JordanBasis (K := K) (jordanShift k) (fun _ : Unit => k)
      ((stdBasis (K := K) k).reindex
        (Equiv.uniqueSigma (fun _ : Unit => Fin k)).symm) := stdJordanBasis k hk
  have hlen : ∀ _ : Unit, k ≤ m := fun _ => hkm
  have hJspan := JordanBasis.zadZ_truncAction_eq_span (K := K) (T := jordanShift k)
    (k := fun _ : Unit => k) (b := (stdBasis (K := K) k).reindex
      (Equiv.uniqueSigma (fun _ : Unit => Fin k)).symm) hJ m hlen
  rw [show truncActionJ (K := K) m k = truncAction m (jordanShift k) from rfl]
  rw [hJspan]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro T ⟨p, hp, rfl⟩
    rcases p with ⟨a, i, b⟩
    refine Submodule.subset_span ⟨a, b, ?_, ?_⟩
    · simpa only [JordanAllowed, Set.mem_ofPred_eq] using hp
    · rw [Module.Basis.tensorProduct_apply]
      rw [stdJordanBasisVec_apply]
  · rw [Submodule.span_le]
    rintro T ⟨a, b, hkab, rfl⟩
    refine Submodule.subset_span ?_
    refine ⟨(a, ⟨(), b⟩), ?_, ?_⟩
    · simp only [JordanAllowed, Set.mem_ofPred_eq]
      exact hkab
    · rw [Module.Basis.tensorProduct_apply, stdJordanBasisVec_apply]


/-! ## Counting the allowed monomials -/

section CountAllowed

variable {K : Type*} [Field K]

/-- Arithmetic identity: `m - (k - b) = m - k + b` for `b ≤ k ≤ m`. -/
lemma nat_sub_sub_eq_add (m k b : ℕ) (hb : b ≤ k) (hkm : k ≤ m) :
    m - (k - b) = m - k + b := by
  have h := Nat.sub_add_sub_cancel hkm (Nat.sub_le k b)
  have hkb : k - (k - b) = b := by
    rw [Nat.sub_eq_iff_eq_add (Nat.sub_le k b)]
    rw [Nat.add_comm]
    exact (Nat.sub_add_cancel hb).symm
  rw [hkb] at h
  exact h.symm

/-- Arithmetic identity: `2 * (n / 2) = n` when `n` is even. -/
lemma two_mul_div_two_of_dvd (n : ℕ) (h : 2 ∣ n) : 2 * (n / 2) = n := by
  rw [Nat.mul_comm, Nat.div_mul_cancel h]

/-- Arithmetic identity for positive `k ≤ m`:
`2m - k - 1 = 2(m - k) + (k - 1)`. -/
lemma nat_two_mul_sub_sub_eq (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    2 * m - k - 1 = 2 * (m - k) + (k - 1) := by
  apply Nat.cast_injective (R := ℤ)
  have h1 : k + 1 ≤ 2 * m := by
    have hk' : (k : ℤ) ≤ m := by exact_mod_cast hkm
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have h2 : (k : ℤ) + 1 ≤ 2 * m := by linarith
    exact_mod_cast h2
  rw [Nat.sub_sub, Nat.cast_sub h1]
  push_cast
  rw [Nat.cast_sub hkm, Nat.cast_sub hk]
  ring

/-- For positive `k ≤ m`, the numerator `k(2m - k - 1)` is even. -/
lemma dvd_allowed_num (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    2 ∣ k * (2 * m - k - 1) := by
  have hsub := nat_two_mul_sub_sub_eq m k hk hkm
  have hdecomp : k * (2 * m - k - 1) = 2 * (k * (m - k)) + k * (k - 1) := by
    rw [hsub, Nat.mul_add]
    congr 1
    ring
  rw [hdecomp]
  apply Nat.dvd_add
  · refine ⟨k * (m - k), ?_⟩
    ring
  · exact even_iff_two_dvd.mp (Nat.even_mul_pred_self k)

/-- The key numerical identity behind `δ(A_m, J_k) = binom(k,2)`:
`k(2m - k - 1)/2 + binom(k,2) = (m - 1)k`. -/
lemma choose_plus_allowed (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    k * (2 * m - k - 1) / 2 + Nat.choose k 2 = (m - 1) * k := by
  have hm1 : 1 ≤ m := le_trans hk hkm
  have h1 : k + 1 ≤ 2 * m := by
    have hk' : (k : ℤ) ≤ m := by exact_mod_cast hkm
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have h2 : (k : ℤ) + 1 ≤ 2 * m := by linarith
    exact_mod_cast h2
  have hdvd1 := dvd_allowed_num m k hk hkm
  have hdvd2 : 2 ∣ k * (k - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self k)
  apply Nat.mul_left_cancel (n := 2) (by norm_num : 0 < 2)
  rw [Nat.mul_add, two_mul_div_two_of_dvd _ hdvd1, Nat.choose_two_right,
      two_mul_div_two_of_dvd _ hdvd2]
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [Nat.sub_sub, Nat.cast_sub h1, Nat.cast_sub hk, Nat.cast_sub hm1]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- The set of pairs `(a,b)` with `a < m`, `b < k`, `a + b ≥ k`. -/
def allowedSet (m k : ℕ) : Set (Fin m × Fin k) :=
  {p | k ≤ (p.2 : ℕ) + (p.1 : ℕ)}

/-- Cardinality of one fiber: for fixed `b < k`, there are `m - k + b`
choices of `a < m` with `a + b ≥ k`. -/
lemma allowed_fiber_card (m k : ℕ) (hkm : k ≤ m) (b : Fin k) :
    (Finset.univ.filter (fun a : Fin m => k ≤ (b : ℕ) + (a : ℕ))).card = m - k + b := by
  have hb : (b : ℕ) ≤ k := Nat.le_of_lt b.isLt
  have hle : k - (b : ℕ) ≤ m := le_trans (Nat.sub_le k b) hkm
  by_cases hlt : k - (b : ℕ) < m
  · have hfilter :
        (Finset.univ.filter (fun a : Fin m => k ≤ (b : ℕ) + (a : ℕ))) =
          Finset.Ici (⟨k - (b : ℕ), hlt⟩ : Fin m) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Fin.le_def]
      constructor
      · intro h
        exact Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact h)
      · intro h
        have h' := Nat.sub_le_iff_le_add.mp h
        rw [Nat.add_comm] at h'
        exact h'
    rw [hfilter, Fin.card_Ici]
    exact nat_sub_sub_eq_add m k (b : ℕ) hb hkm
  · have heq : k - (b : ℕ) = m := le_antisymm hle (Nat.le_of_not_lt hlt)
    have hempty :
        (Finset.univ.filter (fun a : Fin m => k ≤ (b : ℕ) + (a : ℕ))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have h1 : k - (b : ℕ) ≤ (a : ℕ) :=
        Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact ha)
      rw [heq] at h1
      exact Nat.not_lt_of_ge h1 a.isLt
    rw [hempty, Finset.card_empty]
    have hkm' : m ≤ k := by rw [← heq]; exact Nat.sub_le k b
    have hkm_eq : m = k := le_antisymm hkm' hkm
    have hkb_eq : k - (b : ℕ) = k := by rw [heq, hkm_eq]
    have hb0 : (b : ℕ) = 0 := by
      have hkb : k = k + (b : ℕ) :=
        (Nat.sub_eq_iff_eq_add hb).mp hkb_eq
      have hzero : k + (b : ℕ) = k + 0 := by
        rw [Nat.add_zero]
        exact hkb.symm
      exact Nat.add_left_cancel hzero
    rw [hkm_eq, hb0]
    simp only [Nat.sub_self, Nat.zero_add]

/-- Cardinality of the set of allowed monomials:
`#{(a,b) : a < m, b < k, a + b ≥ k} = k(2m - k - 1)/2`. -/
lemma card_allowedFilter (m k : ℕ) (hkm : k ≤ m) :
    (Finset.univ.filter (fun p : Fin m × Fin k => k ≤ (p.2 : ℕ) + (p.1 : ℕ))).card
      = k * (2 * m - k - 1) / 2 := by
  classical
  let s : Finset (Fin m × Fin k) :=
    Finset.univ.filter (fun p : Fin m × Fin k => k ≤ (p.2 : ℕ) + (p.1 : ℕ))
  let t : Finset (Fin k) := Finset.univ
  have H : Set.MapsTo Prod.snd (↑s : Set (Fin m × Fin k)) (↑t : Set (Fin k)) := by
    intro p hp
    simp only [t, Finset.mem_coe, Finset.mem_univ]
  have hcard := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := s) (t := t) H
  change s.card = k * (2 * m - k - 1) / 2
  rw [hcard]
  have hfiber : ∀ b : Fin k, {a ∈ s | Prod.snd a = b}.card =
      (Finset.univ.filter (fun a : Fin m => k ≤ (b : ℕ) + (a : ℕ))).card := by
    intro b
    have himg : {p ∈ s | Prod.snd p = b} =
        (Finset.univ.filter (fun a : Fin m => k ≤ (b : ℕ) + (a : ℕ))).image
          (fun a : Fin m => (a, b)) := by
      ext p
      constructor
      · intro hp
        rcases p with ⟨a, b'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hp
        rcases hp with ⟨hkab, hb'⟩
        subst hb'
        exact Finset.mem_image.mpr ⟨a, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hkab, rfl⟩
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at ha ⊢
        exact ⟨ha, trivial⟩
    rw [himg, Finset.card_image_of_injective _ (fun a1 a2 h => congrArg Prod.fst h)]
  have hsum : (∑ b ∈ t, {a ∈ s | Prod.snd a = b}.card) =
      ∑ b : Fin k, (Finset.univ.filter (fun a : Fin m => k ≤ (b : ℕ) + (a : ℕ))).card := by
    apply Finset.sum_congr rfl
    intro b hb
    exact hfiber b
  rw [hsum]
  have hfib : (∑ b : Fin k, (Finset.univ.filter (fun a : Fin m => k ≤ (b : ℕ) + (a : ℕ))).card)
      = ∑ b : Fin k, (m - k + (b : ℕ)) := by
    apply Finset.sum_congr rfl
    intro b hb
    exact allowed_fiber_card m k hkm b
  rw [hfib]
  have hsplit : (∑ b : Fin k, (m - k + (b : ℕ))) =
      (∑ b : Fin k, (m - k)) + (∑ b : Fin k, (b : ℕ)) := by
    rw [Finset.sum_add_distrib]
  rw [hsplit]
  have hconst : (∑ b : Fin k, (m - k)) = k * (m - k) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have hlin : (∑ b : Fin k, (b : ℕ)) = k * (k - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) k, Finset.sum_range_id]
  rw [hconst, hlin]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.zero_mul, Nat.zero_div, Nat.add_zero]
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have htwo : 2 * (k * (m - k) + k * (k - 1) / 2) = k * (2 * m - k - 1) := by
      have h2c : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
        two_mul_div_two_of_dvd _ (even_iff_two_dvd.mp (Nat.even_mul_pred_self k))
      have hsub := nat_two_mul_sub_sub_eq m k hk hkm
      calc 2 * (k * (m - k) + k * (k - 1) / 2)
          = 2 * (k * (m - k)) + 2 * (k * (k - 1) / 2) := by rw [Nat.mul_add]
        _ = 2 * (k * (m - k)) + k * (k - 1) := by rw [h2c]
        _ = k * (2 * (m - k)) + k * (k - 1) := by
              congr 1
              ring
        _ = k * (2 * (m - k) + (k - 1)) := by rw [Nat.mul_add]
        _ = k * (2 * m - k - 1) := by rw [← hsub]
    have heq : k * (2 * m - k - 1) =
        (k * (m - k) + k * (k - 1) / 2) * 2 := by
      rw [Nat.mul_comm (k * (m - k) + k * (k - 1) / 2) 2]
      exact htwo.symm
    exact (Nat.div_eq_of_eq_mul_left (by norm_num : 0 < 2) heq).symm


/-- The monomial span formula rewritten as the span of the standard tensor
basis over the allowed index set. -/
lemma zadZ_J_eq_span_basis (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    Zad.zadZ (truncActionJ (K := K) m k) =
      Submodule.span K (Set.range (fun p : {p : Fin m × Fin k // p ∈ allowedSet m k} =>
        truncBasis (K := K) m p.1.1 ⊗ₜ[K] stdBasis (K := K) k p.1.2)) := by
  rw [zadZ_J_eq_monomials m k hk hkm]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro T ⟨a, b, hkab, rfl⟩
    exact Submodule.subset_span ⟨⟨(a, b), hkab⟩, rfl⟩
  · rintro T ⟨p, rfl⟩
    rcases p with ⟨⟨a, b⟩, hp⟩
    exact Submodule.subset_span ⟨a, b, hp, rfl⟩

/-- Dimension formula `dim_F Z(A_m, J_k) = k(2m - k - 1)/2`. -/
theorem finrank_zadZ_J (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    Module.finrank K (Zad.zadZ (truncActionJ (K := K) m k))
      = k * (2 * m - k - 1) / 2 := by
  classical
  rw [zadZ_J_eq_span_basis m k hk hkm]
  let B := (truncBasis (K := K) m).tensorProduct (stdBasis (K := K) k)
  have hB : ∀ (a : Fin m) (b : Fin k),
      B (a, b) = truncBasis (K := K) m a ⊗ₜ[K] stdBasis (K := K) k b := by
    intro a b
    rw [Module.Basis.tensorProduct_apply]
  have hfam : (fun p : {p : Fin m × Fin k // p ∈ allowedSet m k} =>
      truncBasis (K := K) m p.1.1 ⊗ₜ[K] stdBasis (K := K) k p.1.2)
      = fun p : {p : Fin m × Fin k // p ∈ allowedSet m k} => B p.1 := by
    funext p
    rw [hB p.1.1 p.1.2]
  rw [hfam]
  have hlin : LinearIndependent K
      (fun p : {p : Fin m × Fin k // p ∈ allowedSet m k} => B p.1) :=
    B.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hlin]
  rw [Fintype.card_subtype]
  have hf : (Finset.univ.filter (fun x : Fin m × Fin k => x ∈ allowedSet m k)) =
      Finset.univ.filter (fun p : Fin m × Fin k => k ≤ (p.2 : ℕ) + (p.1 : ℕ)) := by
    apply Finset.filter_congr
    intro x hx
    rfl
  rw [hf]
  exact card_allowedFilter m k hkm

/-- `K[t]/(t^m)` is finite dimensional over `K`. -/
instance truncAlgFiniteDimensional (m : ℕ) : FiniteDimensional K (TruncAlg K m) :=
  Module.Finite.of_basis (truncBasis (K := K) m)

/-- `J_k = K^k` is finite dimensional over `K`. -/
instance jModFiniteDimensional (k : ℕ) : FiniteDimensional K (JMod K k) :=
  Module.Finite.of_basis (stdBasis (K := K) k)

/-- Dimension formula `dim_F K(A_m, V) = (m - 1) dim_F V` for any
finite-dimensional vector space `V` and `m ≥ 1`. -/
lemma finrank_zadK_truncAction {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (m : ℕ) (hm : 1 ≤ m) (T : V →ₗ[K] V) :
    Module.finrank K (Zad.zadK (truncAction (K := K) m T))
      = (m - 1) * Module.finrank K V := by
  have hsurj := actTensor_truncAction_surjective (K := K) (V := V) (m := m) hm T
  have hrange : LinearMap.range (Zad.actTensor (truncAction (K := K) m T)) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (Zad.actTensor (truncAction (K := K) m T))
  rw [hrange, finrank_top] at hrank
  have hdom : Module.finrank K (TruncAlg K m ⊗[K] V) = m * Module.finrank K V := by
    rw [Module.finrank_tensorProduct, finrank_truncAlg]
  rw [hdom] at hrank
  have hk : Module.finrank K (LinearMap.ker (Zad.actTensor (truncAction (K := K) m T)))
      = m * Module.finrank K V - Module.finrank K V :=
    Nat.eq_sub_of_add_eq' hrank
  change Module.finrank K (LinearMap.ker (Zad.actTensor (truncAction (K := K) m T))) = _
  rw [hk, Nat.sub_mul, one_mul]

/-- Dimension formula `dim_F K(A_m, J_k) = (m - 1)k`. -/
lemma finrank_zadK_J (m k : ℕ) (hm : 1 ≤ m) :
    Module.finrank K (Zad.zadK (truncActionJ (K := K) m k)) = (m - 1) * k := by
  change Module.finrank K (Zad.zadK (truncAction (K := K) m (jordanShift k))) = _
  rw [finrank_zadK_truncAction (K := K) (V := JMod K k) (m := m) hm (jordanShift k), finrank_JMod]

/-- Defect formula `δ(A_m, J_k) = binom(k,2)`. -/
theorem defect_J (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) :
    Zad.zadDefect (truncActionJ (K := K) m k) = (Nat.choose k 2 : ℤ) := by
  unfold Zad.zadDefect
  rw [finrank_zadK_J m k hm, finrank_zadZ_J m k hk hkm]
  have hq := choose_plus_allowed m k hk hkm
  have hcast : (((m - 1) * k : ℕ) : ℤ) =
      ((k * (2 * m - k - 1) / 2 : ℕ) : ℤ) + (Nat.choose k 2 : ℤ) := by
    exact_mod_cast hq.symm
  rw [hcast]
  ring

end CountAllowed

end JordanBlockResults

end GeneralJordan

end ZadTruncated
end Zpd
