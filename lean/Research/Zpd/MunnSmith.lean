import Research.Zpd.Foundation

open Research.Zpd

/-!
# Truncated polynomial ring `F[t]/(t^k)` and its t-adic valuation

This file formalizes the coefficient and valuation layer used in
Proposition `prop:smith` of *Zero Product Determined Munn Algebras*.
The ring `Rk F k` is Mathlib's `AdjoinRoot (X^k)` over a field `F`; its
standard basis is `1, t, ..., t^(k-1)`.
-/

open Polynomial
open scoped BigOperators

namespace Zpd
namespace MunnSmith

variable {F : Type*} [Field F]

/-- The truncated polynomial ring `R_k = F[t]/(t^k)`. -/
abbrev Rk (F : Type*) [Field F] (k : ℕ) : Type _ :=
  AdjoinRoot ((Polynomial.X : Polynomial F) ^ k)

/-- The class of `t` in `R_k = F[t]/(t^k)`. -/
noncomputable def truncT (F : Type*) [Field F] (k : ℕ) : Rk F k :=
  AdjoinRoot.root ((Polynomial.X : Polynomial F) ^ k)

/-- The standard `F`-basis `1, t, ..., t^(k-1)` of `R_k`. -/
noncomputable def truncBasis (F : Type*) [Field F] (k : ℕ) :
    Module.Basis (Fin k) F (Rk F k) :=
  (AdjoinRoot.powerBasisAux' (g := (Polynomial.X : Polynomial F) ^ k)
      (Polynomial.monic_X_pow (R := F) k)).reindex
    (finCongr (Polynomial.natDegree_X_pow (R := F) k))

/-- The power-basis auxiliaries send `j` to `t^j`. -/
lemma powerBasisAux'_eq_pow (F : Type*) [Field F] (k : ℕ)
    (j : Fin ((Polynomial.X : Polynomial F) ^ k).natDegree) :
    AdjoinRoot.powerBasisAux' (g := (Polynomial.X : Polynomial F) ^ k)
        (Polynomial.monic_X_pow (R := F) k) j =
      truncT F k ^ (j : ℕ) := by
  /- Reuse `PowerBasis.basis_eq_pow` for `powerBasis'`. -/
  let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := F) k)
  exact pb.basis_eq_pow j

/-- The `i`-th basis vector is `t^i`. -/
lemma truncBasis_apply (F : Type*) [Field F] (k : ℕ) (i : Fin k) :
    truncBasis F k i = truncT F k ^ (i : ℕ) := by
  /- Unfold reindexing and use the power-basis description. -/
  rw [truncBasis, Module.Basis.reindex_apply]
  let j : Fin ((Polynomial.X : Polynomial F) ^ k).natDegree :=
    (finCongr (Polynomial.natDegree_X_pow (R := F) k)).symm i
  exact powerBasisAux'_eq_pow F k j

/-- `t^k = 0` in `R_k`. -/
lemma truncT_pow_k (F : Type*) [Field F] (k : ℕ) : truncT F k ^ k = 0 := by
  /- `AdjoinRoot.mk` kills its defining polynomial. -/
  have h : (AdjoinRoot.mk ((Polynomial.X : Polynomial F) ^ k))
      ((Polynomial.X : Polynomial F) ^ k) = 0 := AdjoinRoot.mk_self
  rw [map_pow, AdjoinRoot.mk_X] at h
  exact h

/-- All powers `t^n` with `n ≥ k` vanish. -/
lemma truncT_pow_eq_zero (F : Type*) [Field F] {k n : ℕ} (hn : k ≤ n) :
    truncT F k ^ n = 0 := by
  /- Factor `n = k + r` and use `t^k = 0`. -/
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, truncT_pow_k F k, zero_mul]

/-- The `i`-th coefficient in the standard basis. -/
noncomputable def truncCoeff (F : Type*) [Field F] (k : ℕ) (a : Rk F k) (i : Fin k) : F :=
  (truncBasis F k).repr a i

/-- Expansion of an element of `R_k` in the standard basis. -/
lemma trunc_sum_repr (F : Type*) [Field F] (k : ℕ) (a : Rk F k) :
    ∑ i : Fin k, truncCoeff F k a i • truncBasis F k i = a :=
  (truncBasis F k).sum_repr a

/-- Two elements of `R_k` with equal coefficients are equal. -/
lemma truncCoeff_injective (F : Type*) [Field F] (k : ℕ) {a b : Rk F k}
    (h : ∀ i : Fin k, truncCoeff F k a i = truncCoeff F k b i) : a = b := by
  /- Apply injectivity of the coordinate map of the basis. -/
  apply (truncBasis F k).repr.injective
  ext i
  exact h i

/-- Coefficient of a basis monomial `t^j`. -/
lemma truncCoeff_basis (F : Type*) [Field F] (k : ℕ) (j i : Fin k) :
    truncCoeff F k (truncBasis F k j) i = if i = j then (1 : F) else 0 := by
  rw [truncCoeff, Module.Basis.repr_self]
  exact Finsupp.single_apply

/-- Coefficient of `t^(n)` for `n < k`. -/
lemma truncCoeff_pow (F : Type*) [Field F] (k : ℕ) {n : ℕ} (hn : n < k) (i : Fin k) :
    truncCoeff F k (truncT F k ^ n) i =
      if i = ⟨n, hn⟩ then (1 : F) else 0 := by
  /- Rewrite `t^n` as the corresponding basis vector. -/
  rw [← truncBasis_apply F k ⟨n, hn⟩]
  exact truncCoeff_basis F k ⟨n, hn⟩ i

/-- The coefficient map is additive. -/
lemma truncCoeff_add (F : Type*) [Field F] (k : ℕ) (a b : Rk F k) (i : Fin k) :
    truncCoeff F k (a + b) i = truncCoeff F k a i + truncCoeff F k b i := by
  simp only [truncCoeff, map_add, Finsupp.add_apply]

/-- The coefficient map is `F`-linear. -/
lemma truncCoeff_smul (F : Type*) [Field F] (k : ℕ) (c : F) (a : Rk F k) (i : Fin k) :
    truncCoeff F k (c • a) i = c * truncCoeff F k a i := by
  simp only [truncCoeff, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The coefficient map is additive over finite sums. -/
lemma truncCoeff_finset_sum (F : Type*) [Field F] (k : ℕ) {ι : Type*}
    (s : Finset ι) (f : ι → Rk F k) (i : Fin k) :
    truncCoeff F k (∑ j ∈ s, f j) i = ∑ j ∈ s, truncCoeff F k (f j) i := by
  simp only [truncCoeff, map_sum]
  exact Finset.sum_apply' i

/-- The coefficient of `0` is zero. -/
lemma truncCoeff_zero (F : Type*) [Field F] (k : ℕ) (i : Fin k) :
    truncCoeff F k (0 : Rk F k) i = 0 := by
  simp only [truncCoeff, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- An element of `R_k` whose coefficients all vanish is zero. -/
lemma eq_zero_of_truncCoeff_eq_zero (F : Type*) [Field F] (k : ℕ) {a : Rk F k}
    (h : ∀ i : Fin k, truncCoeff F k a i = 0) : a = 0 := by
  apply truncCoeff_injective F k
  intro i
  rw [h i]
  exact (truncCoeff_zero F k i).symm

/-- The coefficient functional applied to a linear combination of basis vectors. -/
lemma truncCoeff_sum_basis (F : Type*) [Field F] (k : ℕ) (c : Fin k → F) (i : Fin k) :
    truncCoeff F k (∑ j : Fin k, c j • truncBasis F k j) i = c i := by
  /- Each term contributes only at its own basis index. -/
  rw [truncCoeff_finset_sum]
  rw [Finset.sum_eq_single i]
  · rw [truncCoeff_smul, truncCoeff_basis]
    rw [if_pos (rfl : i = i), mul_one]
  · intro j _ hji
    rw [truncCoeff_smul, truncCoeff_basis]
    have hne : ¬ (i = j) := fun hij => hji hij.symm
    rw [if_neg hne, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Every element of `R_k` is the sum of its basis coefficients. -/
lemma eq_sum_truncCoeff (F : Type*) [Field F] (k : ℕ) (a : Rk F k) :
    a = ∑ i : Fin k, truncCoeff F k a i • truncBasis F k i :=
  (trunc_sum_repr F k a).symm

/-- The `t`-adic valuation of an element of `R_k`, with `truncVal 0 = k`. -/
noncomputable def truncVal (F : Type*) [Field F] (k : ℕ) (a : Rk F k) : ℕ := by
  classical
  exact if h : ∃ i : Fin k, truncCoeff F k a i ≠ 0 then
    ((Finset.univ.filter (fun i : Fin k => truncCoeff F k a i ≠ 0)).min' (by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) : ℕ)
  else k

/-- If `a` has a nonzero coefficient, its valuation is below `k`. -/
lemma truncVal_lt_of_exists (F : Type*) [Field F] (k : ℕ) {a : Rk F k}
    (h : ∃ i : Fin k, truncCoeff F k a i ≠ 0) : truncVal F k a < k := by
  classical
  unfold truncVal
  rw [dif_pos h]
  /- The minimum of the nonempty filtered set is one of its indices. -/
  let m : Fin k := (Finset.univ.filter (fun i : Fin k => truncCoeff F k a i ≠ 0)).min' (by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  have hm : m ∈ Finset.univ.filter (fun i : Fin k => truncCoeff F k a i ≠ 0) :=
    Finset.min'_mem _ _
  exact m.isLt

/-- For a nonzero coefficient at `i`, the valuation is at most `i`. -/
lemma truncVal_le_of_coeff_ne_zero (F : Type*) [Field F] (k : ℕ) {a : Rk F k} {i : Fin k}
    (hi : truncCoeff F k a i ≠ 0) : truncVal F k a ≤ (i : ℕ) := by
  classical
  have h : ∃ j : Fin k, truncCoeff F k a j ≠ 0 := ⟨i, hi⟩
  unfold truncVal
  rw [dif_pos h]
  /- Minimality of the minimum. -/
  exact Finset.min'_le
    (Finset.univ.filter (fun j : Fin k => truncCoeff F k a j ≠ 0)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- The coefficient at the valuation is nonzero when the valuation is below `k`. -/
lemma truncCoeff_val_ne_zero (F : Type*) [Field F] (k : ℕ) {a : Rk F k}
    (h : truncVal F k a < k) :
    truncCoeff F k a ⟨truncVal F k a, h⟩ ≠ 0 := by
  classical
  by_cases hex : ∃ i : Fin k, truncCoeff F k a i ≠ 0
  · /- Unfold the definition and use that the minimum lies in the filter. -/
    let m := (Finset.univ.filter (fun i : Fin k => truncCoeff F k a i ≠ 0)).min' (by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    have hval : truncVal F k a = (m : ℕ) := by
      unfold truncVal
      rw [dif_pos hex]
    have hm_lt : (m : ℕ) < k := by
      rw [← hval]
      exact h
    have hm_mem : m ∈ Finset.univ.filter (fun i : Fin k => truncCoeff F k a i ≠ 0) :=
      Finset.min'_mem _ _
    have hm_ne : truncCoeff F k a m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    /- Re-express the index using proof irrelevance. -/
    have hidx : (⟨truncVal F k a, h⟩ : Fin k) = m := by
      ext
      exact hval
    rw [hidx]
    exact hm_ne
  · /- In this case the valuation is `k`, contradicting the hypothesis. -/
    have hval : truncVal F k a = k := by
      unfold truncVal
      rw [dif_neg hex]
    rw [hval] at h
    exact absurd h (Nat.lt_irrefl k)

/-- All coefficients below the valuation vanish. -/
lemma truncCoeff_eq_zero_of_lt_val (F : Type*) [Field F] (k : ℕ) {a : Rk F k} {i : Fin k}
    (hi : (i : ℕ) < truncVal F k a) : truncCoeff F k a i = 0 := by
  by_contra hne
  /- A nonzero coefficient would bound the valuation by `i`. -/
  have hle := truncVal_le_of_coeff_ne_zero F k hne
  exact Nat.not_le_of_lt hi hle

/-- An element vanishes exactly when its valuation equals `k`. -/
lemma truncVal_eq_k_iff (F : Type*) [Field F] (k : ℕ) (a : Rk F k) :
    truncVal F k a = k ↔ a = 0 := by
  classical
  constructor
  · intro hval
    apply eq_zero_of_truncCoeff_eq_zero F k
    intro i
    by_contra hne
    /- Any nonzero coefficient would force the valuation below `k`. -/
    have hle := truncVal_le_of_coeff_ne_zero F k hne
    rw [hval] at hle
    exact Nat.not_lt_of_ge hle i.isLt
  · intro ha
    subst ha
    /- `0` has no nonzero coefficient. -/
    have hno : ¬ ∃ i : Fin k, truncCoeff F k (0 : Rk F k) i ≠ 0 := by
      rintro ⟨i, hi⟩
      rw [truncCoeff_zero] at hi
      exact hi rfl
    unfold truncVal
    rw [dif_neg hno]

/-- Nonzero elements have valuation below `k`. -/
lemma truncVal_lt_k_iff (F : Type*) [Field F] (k : ℕ) (a : Rk F k) :
    truncVal F k a < k ↔ a ≠ 0 := by
  classical
  constructor
  · intro h ha
    subst ha
    /- `truncVal 0 = k` contradicts `< k`. -/
    have hk := (truncVal_eq_k_iff F k (0 : Rk F k)).2 rfl
    rw [hk] at h
    exact Nat.lt_irrefl k h
  · intro ha
    /- A nonzero element has a nonzero coefficient. -/
    have hex : ∃ i : Fin k, truncCoeff F k a i ≠ 0 := by
      by_contra hnone
      apply ha
      apply eq_zero_of_truncCoeff_eq_zero F k
      intro i
      exact Decidable.byContradiction (fun hi => hnone ⟨i, hi⟩)
    exact truncVal_lt_of_exists F k hex

/-- Every valuation is at most `k`. -/
lemma truncVal_le_k (F : Type*) [Field F] (k : ℕ) (a : Rk F k) :
    truncVal F k a ≤ k := by
  classical
  by_cases h : ∃ i : Fin k, truncCoeff F k a i ≠ 0
  · exact Nat.le_of_lt (truncVal_lt_of_exists F k h)
  · unfold truncVal
    rw [dif_neg h]

end MunnSmith
end Zpd

namespace Zpd
namespace MunnSmith

variable {F : Type*} [Field F]

/-- The standard coefficient is the coefficient of the unique polynomial representative. -/
lemma truncCoeff_eq_modByMonic_coeff (F : Type*) [Field F] (k : ℕ) (a : Rk F k)
    (i : Fin k) :
    truncCoeff F k a i =
      (AdjoinRoot.modByMonicHom (g := (Polynomial.X : Polynomial F) ^ k)
        (Polynomial.monic_X_pow (R := F) k) a).coeff (i : ℕ) := by
  /- Reindexing the power basis only changes the index representation. -/
  rw [truncCoeff, truncBasis, Module.Basis.repr_reindex_apply]
  exact AdjoinRoot.powerBasisAux'_repr_apply_to_fun
    (Polynomial.monic_X_pow (R := F) k) a
    ((finCongr (Polynomial.natDegree_X_pow (R := F) k)).symm i)

/-- Reducing a polynomial modulo `X^k` preserves coefficients below `k`. -/
lemma coeff_modByMonic_X_pow_of_lt (F : Type*) [Field F] (k : ℕ) (p : Polynomial F)
    {n : ℕ} (hn : n < k) :
    (p %ₘ (Polynomial.X : Polynomial F) ^ k).coeff n = p.coeff n := by
  /- Write the remainder as `p - X^k * quotient`; the subtracted term has no low coefficients. -/
  rw [Polynomial.modByMonic_eq_sub_mul_div]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
  rw [if_neg (Nat.not_le.mpr hn), sub_zero]

/-- Coefficients of the class of a polynomial below degree `k`. -/
lemma truncCoeff_mk_eq_coeff (F : Type*) [Field F] (k : ℕ) (p : Polynomial F)
    (i : Fin k) :
    truncCoeff F k (AdjoinRoot.mk ((Polynomial.X : Polynomial F) ^ k) p) i =
      p.coeff (i : ℕ) := by
  rw [truncCoeff_eq_modByMonic_coeff]
  rw [AdjoinRoot.modByMonicHom_mk]
  exact coeff_modByMonic_X_pow_of_lt F k p i.isLt

/-- The coefficient formula for a product: convolution over `range (n+1)`. -/
lemma truncCoeff_mul (F : Type*) [Field F] (k : ℕ) (a b : Rk F k) (n : Fin k) :
    truncCoeff F k (a * b) n =
      ∑ j ∈ Finset.range ((n : ℕ) + 1),
        if hj : j < k then
          truncCoeff F k a ⟨j, hj⟩ *
            truncCoeff F k b ⟨(n : ℕ) - j, lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩
        else 0 := by
  /- Reduce to polynomial representatives and apply `Polynomial.coeff_mul`. -/
  induction a using AdjoinRoot.induction_on with
  | _ p =>
    induction b using AdjoinRoot.induction_on with
    | _ q =>
      have hmul : AdjoinRoot.mk ((Polynomial.X : Polynomial F) ^ k) p *
          AdjoinRoot.mk ((Polynomial.X : Polynomial F) ^ k) q =
          AdjoinRoot.mk ((Polynomial.X : Polynomial F) ^ k) (p * q) := by
        rw [map_mul]
      rw [hmul, truncCoeff_mk_eq_coeff, Polynomial.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      /- Match each range term with the two truncated coefficients. -/
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < (n : ℕ) + 1 := Finset.mem_range.mp hj
      have hjle : j ≤ (n : ℕ) := Nat.lt_succ_iff.mp hjlt
      have hjk : j < k := lt_of_le_of_lt hjle n.isLt
      rw [dif_pos hjk, truncCoeff_mk_eq_coeff, truncCoeff_mk_eq_coeff]

/-- The constant coefficient is multiplicative. -/
lemma truncCoeff_mul_zero (F : Type*) [Field F] (k : ℕ) {hk : 0 < k} (a b : Rk F k) :
    truncCoeff F k (a * b) ⟨0, hk⟩ =
      truncCoeff F k a ⟨0, hk⟩ * truncCoeff F k b ⟨0, hk⟩ := by
  /- The convolution over `range 1` has only the `j = 0` term. -/
  rw [truncCoeff_mul]
  rw [Finset.range_one, Finset.sum_singleton]
  have h0 : (0 : ℕ) < k := hk
  rw [dif_pos h0]
  congr 1 <;> apply Fin.ext <;> rfl

/-- `t` is the basis vector of index `0` when `0 < k`. -/
lemma truncBasis_zero (F : Type*) [Field F] (k : ℕ) (hk : 0 < k) :
    truncBasis F k ⟨0, hk⟩ = 1 := by
  rw [truncBasis_apply, pow_zero]

/-- Coefficients of a scalar multiple of `1`. -/
lemma truncCoeff_smul_one (F : Type*) [Field F] (k : ℕ) (hk : 0 < k) (c : F)
    (i : Fin k) :
    truncCoeff F k (c • (1 : Rk F k)) i = if i = ⟨0, hk⟩ then c else 0 := by
  /- Replace `1` by the `0`-th basis vector and use linearity. -/
  rw [← truncBasis_zero F k hk]
  rw [truncCoeff_smul, truncCoeff_basis]
  by_cases hi : i = ⟨0, hk⟩
  · rw [if_pos hi, if_pos hi, mul_one]
  · rw [if_neg hi, if_neg hi, mul_zero]

/-- Coefficients are subtractive. -/
lemma truncCoeff_sub (F : Type*) [Field F] (k : ℕ) (a b : Rk F k) (i : Fin k) :
    truncCoeff F k (a - b) i = truncCoeff F k a i - truncCoeff F k b i := by
  simp only [truncCoeff, map_sub, Finsupp.sub_apply]

/-- Coefficients are negated. -/
lemma truncCoeff_neg (F : Type*) [Field F] (k : ℕ) (a : Rk F k) (i : Fin k) :
    truncCoeff F k (-a) i = -truncCoeff F k a i := by
  simp only [truncCoeff, map_neg, Finsupp.neg_apply]

/-- Multiplication of a basis element by `t^m` in terms of basis elements. -/
lemma truncT_pow_mul_truncBasis (F : Type*) [Field F] (k m : ℕ) (j : Fin k) :
    truncT F k ^ m * truncBasis F k j =
      if h : m + (j : ℕ) < k then truncBasis F k ⟨m + (j : ℕ), h⟩ else 0 := by
  /- Compare powers of `t`. -/
  simp only [truncBasis_apply]
  by_cases h : m + (j : ℕ) < k
  · rw [dif_pos h, ← pow_add]
  · rw [dif_neg h, ← pow_add]
    exact truncT_pow_eq_zero F (Nat.le_of_not_lt h)

/-- Coefficient of `t^m * t^j`. -/
lemma truncCoeff_truncT_pow_mul_truncBasis (F : Type*) [Field F] (k m : ℕ)
    (j i : Fin k) :
    truncCoeff F k (truncT F k ^ m * truncBasis F k j) i =
      if h : m + (j : ℕ) < k then
        (if i = ⟨m + (j : ℕ), h⟩ then (1 : F) else 0)
      else 0 := by
  by_cases h : m + (j : ℕ) < k
  · simp only [truncT_pow_mul_truncBasis, dif_pos h, truncCoeff_basis]
  · simp only [truncT_pow_mul_truncBasis, dif_neg h, truncCoeff_zero]

/-- Expanding a product by `t^m`. -/
lemma truncT_pow_mul_eq_sum (F : Type*) [Field F] (k m : ℕ) (y : Rk F k) :
    truncT F k ^ m * y =
      ∑ j : Fin k,
        truncCoeff F k y j • (truncT F k ^ m * truncBasis F k j) := by
  /- Expand `y` in the basis and distribute multiplication. -/
  conv_lhs => rw [eq_sum_truncCoeff F k y]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def, Algebra.smul_def]
  ring

/-- The coefficient of `t^m * y` shifts coefficients by `m`. -/
lemma truncCoeff_truncT_pow_mul (F : Type*) [Field F] (k m : ℕ) (y : Rk F k)
    (i : Fin k) :
    truncCoeff F k (truncT F k ^ m * y) i =
      if hm : m ≤ (i : ℕ) then
        truncCoeff F k y ⟨(i : ℕ) - m, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      else 0 := by
  /- Use the basis expansion of `y` and select the unique contributing term. -/
  rw [truncT_pow_mul_eq_sum]
  rw [truncCoeff_finset_sum]
  by_cases hm : m ≤ (i : ℕ)
  · rw [dif_pos hm]
    let j0 : Fin k := ⟨(i : ℕ) - m, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    rw [Finset.sum_eq_single j0]
    · rw [truncCoeff_smul, truncCoeff_truncT_pow_mul_truncBasis]
      have hsum : m + (j0 : ℕ) = (i : ℕ) := Nat.add_sub_of_le hm
      have hlt : m + (j0 : ℕ) < k := by rw [hsum]; exact i.isLt
      rw [dif_pos hlt]
      have hidx : (⟨m + (j0 : ℕ), hlt⟩ : Fin k) = i := Fin.ext hsum
      rw [if_pos hidx.symm, mul_one]
    · intro j _ hj
      rw [truncCoeff_smul, truncCoeff_truncT_pow_mul_truncBasis]
      by_cases hlt : m + (j : ℕ) < k
      · rw [dif_pos hlt]
        by_cases hij : i = ⟨m + (j : ℕ), hlt⟩
        · exfalso
          apply hj
          apply Fin.ext
          have hsum : m + (j : ℕ) = (i : ℕ) :=
            (congrArg Fin.val hij).symm
          exact Nat.add_left_cancel (hsum.trans (Nat.add_sub_of_le hm).symm)
        · rw [if_neg hij, mul_zero]
      · rw [dif_neg hlt, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ j0) hmem
  · rw [dif_neg hm]
    apply Finset.sum_eq_zero
    intro j _
    rw [truncCoeff_smul, truncCoeff_truncT_pow_mul_truncBasis]
    by_cases hlt : m + (j : ℕ) < k
    · rw [dif_pos hlt]
      by_cases hij : i = ⟨m + (j : ℕ), hlt⟩
      · exfalso
        apply hm
        have hsum : (i : ℕ) = m + (j : ℕ) := congrArg Fin.val hij
        rw [hsum]
        exact Nat.le_add_right m (j : ℕ)
      · rw [if_neg hij, mul_zero]
    · rw [dif_neg hlt, mul_zero]

/-- If all coefficients below `r` vanish then `truncVal ≥ r`. -/
lemma le_truncVal_of_coeff_eq_zero_below (F : Type*) [Field F] (k : ℕ) {a : Rk F k}
    {r : ℕ} (hr : r ≤ k)
    (h : ∀ i : Fin k, (i : ℕ) < r → truncCoeff F k a i = 0) :
    r ≤ truncVal F k a := by
  classical
  by_contra hnot
  /- If the valuation were below `r`, its nonzero coefficient would contradict `h`. -/
  have hlt : truncVal F k a < r := Nat.lt_of_not_le hnot
  have hvk : truncVal F k a < k := lt_of_lt_of_le hlt hr
  have hne := truncCoeff_val_ne_zero F k hvk
  exact hne (h ⟨truncVal F k a, hvk⟩ hlt)

/-- A coefficient characterization of the valuation. -/
lemma truncVal_eq_of_coeff (F : Type*) [Field F] (k : ℕ) {a : Rk F k} {r : ℕ}
    (hr : r < k) (hne : truncCoeff F k a ⟨r, hr⟩ ≠ 0)
    (hzero : ∀ i : Fin k, (i : ℕ) < r → truncCoeff F k a i = 0) :
    truncVal F k a = r := by
  /- Upper and lower bounds from the nonzero coefficient and vanishing below. -/
  apply le_antisymm
  · exact truncVal_le_of_coeff_ne_zero F k hne
  · exact le_truncVal_of_coeff_eq_zero_below F k (Nat.le_of_lt hr) hzero

/-- Valuation of the monomial `t^m`. -/
lemma truncVal_truncT_pow (F : Type*) [Field F] (k m : ℕ) :
    truncVal F k (truncT F k ^ m) = min k m := by
  by_cases hlt : m < k
  · /- For `m < k`, the `m`-th coefficient of `t^m` is `1`. -/
    have hne : truncCoeff F k (truncT F k ^ m) ⟨m, hlt⟩ ≠ 0 := by
      rw [truncCoeff_pow (F := F) (k := k) (hn := hlt)]
      simp only [if_true]
      exact one_ne_zero
    have hzero : ∀ i : Fin k, (i : ℕ) < m →
        truncCoeff F k (truncT F k ^ m) i = 0 := by
      intro i hi
      rw [truncCoeff_pow (F := F) (k := k) (hn := hlt)]
      have hne_idx : ¬ (i = ⟨m, hlt⟩) := by
        intro heq
        have hi' : (⟨m, hlt⟩ : Fin k).val < m := by
          rw [← heq]
          exact hi
        have hi'' : m < m := by
          simpa only [Fin.val_mk] using hi'
        exact Nat.lt_irrefl m hi''
      rw [if_neg hne_idx]
    rw [truncVal_eq_of_coeff F k hlt hne hzero]
    exact (min_eq_right (Nat.le_of_lt hlt)).symm
  · /- For `m ≥ k`, `t^m = 0` and both sides are `k`. -/
    have hmk : k ≤ m := Nat.le_of_not_lt hlt
    rw [truncT_pow_eq_zero F hmk]
    rw [(truncVal_eq_k_iff F k (0 : Rk F k)).2 rfl]
    exact (min_eq_left hmk).symm

/-- The coefficient of a product vanishes below the sum of valuations. -/
lemma truncCoeff_mul_eq_zero_of_lt_val_add (F : Type*) [Field F] (k : ℕ)
    {a b : Rk F k} {r : ℕ} (hrk : r < k)
    (hrmn : r < truncVal F k a + truncVal F k b) :
    truncCoeff F k (a * b) ⟨r, hrk⟩ = 0 := by
  /- Each convolution term has one factor whose valuation is too large. -/
  rw [truncCoeff_mul]
  apply Finset.sum_eq_zero
  intro j hj
  have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjk : j < k := lt_of_le_of_lt hjle hrk
  rw [dif_pos hjk]
  by_cases hjm : j < truncVal F k a
  · /- The first factor has a vanishing coefficient. -/
    rw [truncCoeff_eq_zero_of_lt_val (F := F) (k := k) (a := a)
      (i := ⟨j, hjk⟩) hjm, zero_mul]
  · /- Then `j ≥ val a`, so the complementary second index is below `val b`. -/
    have hja : truncVal F k a ≤ j := Nat.le_of_not_lt hjm
    have hbj : (r - j) < truncVal F k b := by
      rw [Nat.sub_lt_iff_lt_add hjle]
      have hlt : r < truncVal F k b + j := by
        have hbase : r < truncVal F k b + truncVal F k a := by
          rw [Nat.add_comm]
          exact hrmn
        exact lt_of_lt_of_le hbase (Nat.add_le_add_left hja (truncVal F k b))
      exact hlt
    rw [truncCoeff_eq_zero_of_lt_val (F := F) (k := k) (a := b)
      (i := ⟨r - j, lt_of_le_of_lt (Nat.sub_le _ _) hrk⟩) hbj, mul_zero]

/-- Valuation is additive until truncation at `k`. -/
lemma truncVal_mul (F : Type*) [Field F] (k : ℕ) (a b : Rk F k) :
    truncVal F k (a * b) = min k (truncVal F k a + truncVal F k b) := by
  by_cases ha : a = 0
  · /- If `a = 0`, both sides equal `k`. -/
    rw [ha, zero_mul, (truncVal_eq_k_iff F k (0 : Rk F k)).2 rfl]
    exact (min_eq_left (Nat.le_add_right k (truncVal F k b))).symm
  · by_cases hb : b = 0
    · /- If `b = 0`, both sides equal `k`. -/
      rw [hb, mul_zero, (truncVal_eq_k_iff F k (0 : Rk F k)).2 rfl]
      exact (min_eq_left (Nat.le_add_left k (truncVal F k a))).symm
    · /- Both factors are nonzero; use the first nonzero coefficient of each. -/
      let m := truncVal F k a
      let n := truncVal F k b
      have hm_lt : m < k := truncVal_lt_k_iff F k a |>.2 ha
      have hn_lt : n < k := truncVal_lt_k_iff F k b |>.2 hb
      have ha_ne : truncCoeff F k a ⟨m, hm_lt⟩ ≠ 0 :=
        truncCoeff_val_ne_zero F k hm_lt
      have hb_ne : truncCoeff F k b ⟨n, hn_lt⟩ ≠ 0 :=
        truncCoeff_val_ne_zero F k hn_lt
      by_cases hmn : m + n < k
      · /- The product has valuation exactly `m + n`. -/
        rw [show truncVal F k a + truncVal F k b = m + n from rfl]
        rw [show truncVal F k (a * b) = m + n from ?_]
        · exact (min_eq_right (Nat.le_of_lt hmn)).symm
        apply truncVal_eq_of_coeff F k hmn
        · /- The term `j = m` is the unique nonzero convolution term. -/
          rw [truncCoeff_mul]
          rw [Finset.sum_eq_single m]
          · rw [dif_pos hm_lt]
            have hbidx : (⟨(m + n) - m, lt_of_le_of_lt (Nat.sub_le _ _) hmn⟩ : Fin k) =
                ⟨n, hn_lt⟩ := by
              apply Fin.ext
              exact Nat.add_sub_cancel_left m n
            rw [hbidx]
            exact mul_ne_zero ha_ne hb_ne
          · intro j hj hjm
            have hmem := Finset.mem_range.mp hj
            have hjle : j ≤ m + n := Nat.lt_succ_iff.mp hmem
            have hjk : j < k := lt_of_le_of_lt hjle hmn
            rw [dif_pos hjk]
            rcases lt_or_gt_of_ne hjm with hlt | hgt
            · rw [truncCoeff_eq_zero_of_lt_val (F := F) (k := k) (a := a)
                (i := ⟨j, hjk⟩) hlt, zero_mul]
            · have hbj : ((m + n) - j) < n := by
                rw [Nat.sub_lt_iff_lt_add hjle]
                have hlt_add : m + n < n + j := by
                  have h1 : m + n < j + n := Nat.add_lt_add_right hgt n
                  rwa [Nat.add_comm n j]
                exact hlt_add
              rw [truncCoeff_eq_zero_of_lt_val (F := F) (k := k) (a := b)
                (i := ⟨(m + n) - j, lt_of_le_of_lt (Nat.sub_le _ _) hmn⟩) hbj, mul_zero]
          · intro hmnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right m n))) hmnot
        · /- All lower coefficients vanish by the convolution estimate. -/
          intro i hi
          exact truncCoeff_mul_eq_zero_of_lt_val_add F k i.isLt (by
            rw [show truncVal F k a = m from rfl, show truncVal F k b = n from rfl]
            exact hi)
      · /- When `m + n ≥ k`, the product is zero. -/
        have heqk : truncVal F k (a * b) = k := by
          rw [(truncVal_eq_k_iff F k (a * b))]
          apply eq_zero_of_truncCoeff_eq_zero F k
          intro i
          exact truncCoeff_mul_eq_zero_of_lt_val_add F k i.isLt (by
            have hle : k ≤ m + n := Nat.le_of_not_lt hmn
            exact lt_of_lt_of_le i.isLt hle)
        rw [heqk, show truncVal F k a + truncVal F k b = m + n from rfl]
        exact (min_eq_left (Nat.le_of_not_lt hmn)).symm


/-- The truncated division by `t^m`: keep coefficients at degrees `≥ m` and shift down. -/
noncomputable def truncQuotPow (F : Type*) [Field F] (k : ℕ) (x : Rk F k) (m : ℕ) :
    Rk F k :=
  ∑ j : Fin k,
    (if h : m + (j : ℕ) < k then truncCoeff F k x ⟨m + (j : ℕ), h⟩ else 0) •
      truncBasis F k j

/-- Coefficients of the shifted element. -/
lemma truncCoeff_truncQuotPow (F : Type*) [Field F] (k : ℕ) (x : Rk F k) (m : ℕ)
    (j : Fin k) :
    truncCoeff F k (truncQuotPow F k x m) j =
      if h : m + (j : ℕ) < k then truncCoeff F k x ⟨m + (j : ℕ), h⟩ else 0 := by
  rw [truncQuotPow, truncCoeff_sum_basis]

/-- Dividing by `t^m` recovers an element whose coefficients below `m` vanish. -/
lemma truncT_pow_mul_truncQuotPow_eq (F : Type*) [Field F] (k : ℕ) (x : Rk F k) (m : ℕ)
    (hx : ∀ i : Fin k, (i : ℕ) < m → truncCoeff F k x i = 0) :
    truncT F k ^ m * truncQuotPow F k x m = x := by
  apply truncCoeff_injective F k
  intro i
  rw [truncCoeff_truncT_pow_mul]
  by_cases hmi : m ≤ (i : ℕ)
  · /- When `i ≥ m`, the coefficient at `i` comes from the shifted coefficient at `i - m`. -/
    rw [dif_pos hmi]
    let j : Fin k := ⟨(i : ℕ) - m, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    have hlt : m + (j : ℕ) < k := by
      have hs : m + (j : ℕ) = (i : ℕ) := Nat.add_sub_of_le hmi
      rw [hs]
      exact i.isLt
    rw [truncCoeff_truncQuotPow]
    rw [dif_pos hlt]
    have hidx : (⟨m + ((i : ℕ) - m), hlt⟩ : Fin k) = i :=
      Fin.ext (Nat.add_sub_of_le hmi)
    rw [hidx]
  · /- When `i < m`, both sides vanish. -/
    rw [dif_neg hmi]
    exact (hx i (Nat.lt_of_not_le hmi)).symm

/-- The coefficient of `1` at degree zero is `1`. -/
lemma truncCoeff_one (F : Type*) [Field F] (k : ℕ) (hk : 0 < k) :
    truncCoeff F k (1 : Rk F k) ⟨0, hk⟩ = 1 := by
  rw [← truncBasis_zero F k hk, truncCoeff_basis]
  rw [if_pos rfl]

/-- Scalar multiples of `1` by a nonzero field element are units. -/
lemma isUnit_smul_one (F : Type*) [Field F] (k : ℕ) (c : F) (hc : c ≠ 0) :
    IsUnit (c • (1 : Rk F k)) := by
  /- The inverse is `c⁻¹` viewed in the algebra. -/
  let u : (Rk F k)ˣ :=
    { val := algebraMap F (Rk F k) c
      inv := algebraMap F (Rk F k) c⁻¹
      val_inv := by
        rw [← map_mul, mul_inv_cancel₀ hc, map_one]
      inv_val := by
        rw [← map_mul, inv_mul_cancel₀ hc, map_one] }
  refine ⟨u, ?_⟩
  rw [Algebra.smul_def, mul_one]

/-- `1 + z` is a unit whenever `z^k = 0`. -/
lemma isUnit_one_add_of_pow_eq_zero (F : Type*) [Field F] (k : ℕ) {z : Rk F k}
    (hz : z ^ k = 0) : IsUnit (1 + z) := by
  /- Use the finite geometric series inverse `∑ (-z)^i`. -/
  let S : Rk F k := ∑ i ∈ Finset.range k, (-z) ^ i
  have hpow : (-z) ^ k = 0 := by
    rw [neg_pow]
    simp only [hz, mul_zero]
  have hgeom : S * ((-z) - 1) = -1 := by
    rw [show S * ((-z) - 1) = (-z) ^ k - 1 from geom_sum_mul (-z) k]
    rw [hpow]
    exact zero_sub 1
  have hright : S * (1 + z) = 1 := by
    have hneg : (1 + z) = -((-z) - 1) := by ring
    calc
      S * (1 + z) = S * (-((-z) - 1)) := by rw [hneg]
      _ = -(S * ((-z) - 1)) := by rw [mul_neg]
      _ = -(-1) := by rw [hgeom]
      _ = 1 := neg_neg 1
  have hleft : (1 + z) * S = 1 := by
    rw [mul_comm]
    exact hright
  refine ⟨⟨1 + z, S, ?_, ?_⟩, rfl⟩
  · exact hleft
  · exact hright

/-- Constant coefficient nonzero is sufficient for being a unit. -/
lemma isUnit_of_coeff_zero_ne_zero (F : Type*) [Field F] (k : ℕ) {hk : 0 < k}
    {a : Rk F k} (h0 : truncCoeff F k a ⟨0, hk⟩ ≠ 0) : IsUnit a := by
  /- Write `a = c + t*y` and use the geometric series for `1 + z`. -/
  let c : F := truncCoeff F k a ⟨0, hk⟩
  have hc : c ≠ 0 := h0
  let n : Rk F k := a - c • (1 : Rk F k)
  have hn0 : truncCoeff F k n ⟨0, hk⟩ = 0 := by
    change truncCoeff F k (a - c • (1 : Rk F k)) ⟨0, hk⟩ = 0
    rw [truncCoeff_sub, truncCoeff_smul_one F k hk]
    have hidx : (⟨0, hk⟩ : Fin k) = ⟨0, hk⟩ := rfl
    rw [if_pos hidx]
    exact sub_self c
  have hval_n : ∀ i : Fin k, (i : ℕ) < 1 → truncCoeff F k n i = 0 := by
    intro i hi
    have hi0 : (i : ℕ) = 0 := Nat.lt_one_iff.mp hi
    have hfin : i = ⟨0, hk⟩ := Fin.ext hi0
    rw [hfin]
    exact hn0
  let y : Rk F k := truncQuotPow F k n 1
  have hn_eq : n = truncT F k * y := by
    have h := truncT_pow_mul_truncQuotPow_eq F k n 1 hval_n
    rw [pow_one] at h
    exact h.symm
  let w : Rk F k := c⁻¹ • y
  let z : Rk F k := truncT F k * w
  /- Check `c • z = t * y`. -/
  have hcz : c • z = truncT F k * y := by
    have hz : z = c⁻¹ • (truncT F k * y) := by
      change truncT F k * (c⁻¹ • y) = c⁻¹ • (truncT F k * y)
      rw [Algebra.smul_def, Algebra.smul_def]
      ring
    rw [hz, smul_smul, mul_inv_cancel₀ hc, one_smul]
  /- Algebraically `a = c • (1 + z)`. -/
  have hbase : c • (1 : Rk F k) + n = a := by
    change c • (1 : Rk F k) + (a - c • (1 : Rk F k)) = a
    exact add_sub_cancel (c • (1 : Rk F k)) a
  have ha_eq : a = c • (1 + z) := by
    rw [smul_add, hcz]
    rw [← hn_eq]
    exact hbase.symm
  /- `z` is nilpotent because it is divisible by `t`. -/
  have hzpow : z ^ k = 0 := by
    change (truncT F k * w) ^ k = 0
    rw [mul_pow, truncT_pow_k F k, zero_mul]
  have h1 : IsUnit (1 + z) := isUnit_one_add_of_pow_eq_zero F k hzpow
  have hcunit : IsUnit (c • (1 : Rk F k)) := isUnit_smul_one F k c hc
  have hprod : a = (c • (1 : Rk F k)) * (1 + z) := by
    rw [ha_eq, smul_mul_assoc, one_mul]
  rw [hprod]
  exact IsUnit.mul hcunit h1

/-- A unit has nonzero constant coefficient. -/
lemma coeff_zero_ne_zero_of_isUnit (F : Type*) [Field F] (k : ℕ) {hk : 0 < k}
    {a : Rk F k} (hu : IsUnit a) : truncCoeff F k a ⟨0, hk⟩ ≠ 0 := by
  obtain ⟨u, rfl⟩ := hu
  intro hzero
  /- In `u * u⁻¹ = 1`, the constant coefficient gives `0 * ? = 1`. -/
  have hmul := truncCoeff_mul_zero F k (hk := hk) (a := (u : Rk F k)) (b := ((u⁻¹ : (Rk F k)ˣ) : Rk F k))
  rw [Units.mul_inv, truncCoeff_one F k hk] at hmul
  rw [hzero, zero_mul] at hmul
  exact zero_ne_one hmul.symm

/-- The valuation of a nonzero constant-coefficient element is zero. -/
lemma truncVal_eq_zero_iff_coeff_zero_ne (F : Type*) [Field F] (k : ℕ) {hk : 0 < k}
    (a : Rk F k) :
    truncVal F k a = 0 ↔ truncCoeff F k a ⟨0, hk⟩ ≠ 0 := by
  constructor
  · intro hval
    /- The nonzero coefficient at the valuation is at index zero. -/
    have hvk : truncVal F k a < k := by rw [hval]; exact hk
    have hne := truncCoeff_val_ne_zero F k hvk
    have hidx : (⟨truncVal F k a, hvk⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext hval
    rwa [hidx] at hne
  · intro h0
    /- A nonzero constant coefficient forces valuation zero. -/
    apply truncVal_eq_of_coeff F k hk h0
    intro i hi
    exact (Nat.not_lt_zero (i : ℕ) hi).elim

/-- Units have valuation zero. -/
lemma truncVal_eq_zero_of_isUnit (F : Type*) [Field F] (k : ℕ) {hk : 0 < k}
    {a : Rk F k} (hu : IsUnit a) : truncVal F k a = 0 :=
  (truncVal_eq_zero_iff_coeff_zero_ne F k (hk := hk) a).2 (coeff_zero_ne_zero_of_isUnit F k (hk := hk) hu)

/-- Valuation zero implies being a unit. -/
lemma isUnit_of_truncVal_eq_zero (F : Type*) [Field F] (k : ℕ) {hk : 0 < k}
    {a : Rk F k} (ha : truncVal F k a = 0) : IsUnit a :=
  isUnit_of_coeff_zero_ne_zero F k (hk := hk) ((truncVal_eq_zero_iff_coeff_zero_ne F k (hk := hk) a).1 ha)

/-- Divisibility by `t^m` is exactly `truncVal ≥ m` for `m ≤ k`. -/
lemma truncVal_le_iff_dvd_tPow (F : Type*) [Field F] (k m : ℕ) {hm : m ≤ k}
    (a : Rk F k) :
    m ≤ truncVal F k a ↔ ∃ c : Rk F k, a = truncT F k ^ m * c := by
  constructor
  · intro hma
    /- Use the shifted quotient when `a` has no coefficients below `m`. -/
    refine ⟨truncQuotPow F k a m, ?_⟩
    exact (truncT_pow_mul_truncQuotPow_eq F k a m (fun i hi =>
      truncCoeff_eq_zero_of_lt_val F k (lt_of_lt_of_le hi hma))).symm
  · rintro ⟨c, rfl⟩
    /- The valuation of a product is at least `m`. -/
    have hvalpow : truncVal F k (truncT F k ^ m) = m := by
      rw [truncVal_truncT_pow, min_eq_right hm]
    rw [truncVal_mul, hvalpow]
    exact le_min hm (Nat.le_add_right m (truncVal F k c))

/-! ## Elementary row and column clearing matrices on `Fin (n+1)` -/

/-- The matrix that subtracts `c i` times row `0` from row `i+1`. -/
noncomputable def rowClearMat (R : Type*) [CommRing R] {n : ℕ} (c : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    if h : i = 0 then (if j = 0 then 1 else 0)
    else if h2 : j = 0 then - c (Fin.pred i h)
    else if i = j then 1 else 0

/-- The matrix that subtracts `d j` times column `0` from column `j+1`. -/
noncomputable def colClearMat (R : Type*) [CommRing R] {n : ℕ} (d : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    if h : j = 0 then (if i = 0 then 1 else 0)
    else if h2 : i = 0 then - d (Fin.pred j h)
    else if i = j then 1 else 0

/-- Entry `(0,0)` of `rowClearMat`. -/
lemma rowClearMat_zero_zero (R : Type*) [CommRing R] {n : ℕ} (c : Fin n → R) :
    rowClearMat R c 0 0 = 1 := by
  rw [rowClearMat, Matrix.of_apply]
  simp only [dite_true, ite_true]

/-- Entry `(0,j+1)` of `rowClearMat`. -/
lemma rowClearMat_zero_succ (R : Type*) [CommRing R] {n : ℕ} (c : Fin n → R)
    (j : Fin n) : rowClearMat R c 0 j.succ = 0 := by
  rw [rowClearMat, Matrix.of_apply]
  rw [dif_pos rfl, if_neg (Fin.succ_ne_zero j)]

/-- Entry `(i+1,0)` of `rowClearMat`. -/
lemma rowClearMat_succ_zero (R : Type*) [CommRing R] {n : ℕ} (c : Fin n → R)
    (i : Fin n) : rowClearMat R c i.succ 0 = - c i := by
  rw [rowClearMat, Matrix.of_apply]
  rw [dif_neg (Fin.succ_ne_zero i)]
  rw [dif_pos rfl, Fin.pred_succ]

/-- Entry `(i+1,j+1)` of `rowClearMat`. -/
lemma rowClearMat_succ_succ (R : Type*) [CommRing R] {n : ℕ} (c : Fin n → R)
    (i j : Fin n) : rowClearMat R c i.succ j.succ = if i = j then 1 else 0 := by
  rw [rowClearMat, Matrix.of_apply]
  rw [dif_neg (Fin.succ_ne_zero i), dif_neg (Fin.succ_ne_zero j)]
  simp only [Fin.succ_inj]

/-- Entry `(0,0)` of `colClearMat`. -/
lemma colClearMat_zero_zero (R : Type*) [CommRing R] {n : ℕ} (d : Fin n → R) :
    colClearMat R d 0 0 = 1 := by
  rw [colClearMat, Matrix.of_apply]
  simp only [dite_true, ite_true]

/-- Entry `(0,j+1)` of `colClearMat`. -/
lemma colClearMat_zero_succ (R : Type*) [CommRing R] {n : ℕ} (d : Fin n → R)
    (j : Fin n) : colClearMat R d 0 j.succ = - d j := by
  rw [colClearMat, Matrix.of_apply]
  rw [dif_neg (Fin.succ_ne_zero j), dif_pos rfl, Fin.pred_succ]

/-- Entry `(i+1,0)` of `colClearMat`. -/
lemma colClearMat_succ_zero (R : Type*) [CommRing R] {n : ℕ} (d : Fin n → R)
    (i : Fin n) : colClearMat R d i.succ 0 = 0 := by
  rw [colClearMat, Matrix.of_apply]
  rw [dif_pos rfl, if_neg (Fin.succ_ne_zero i)]

/-- Entry `(i+1,j+1)` of `colClearMat`. -/
lemma colClearMat_succ_succ (R : Type*) [CommRing R] {n : ℕ} (d : Fin n → R)
    (i j : Fin n) : colClearMat R d i.succ j.succ = if i = j then 1 else 0 := by
  rw [colClearMat, Matrix.of_apply]
  rw [dif_neg (Fin.succ_ne_zero j), dif_neg (Fin.succ_ne_zero i)]
  simp only [Fin.succ_inj]

/-- Left multiplication by `rowClearMat` leaves row `0` unchanged. -/
lemma rowClearMat_mul_zero (R : Type*) [CommRing R] {n m : ℕ} (c : Fin n → R)
    (M : Matrix (Fin (n + 1)) (Fin m) R) (j : Fin m) :
    (rowClearMat R c * M) 0 j = M 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [rowClearMat_zero_zero, rowClearMat_zero_succ, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero]

/-- Left multiplication by `rowClearMat` subtracts `c i` times row `0` from row `i+1`. -/
lemma rowClearMat_mul_succ (R : Type*) [CommRing R] {n m : ℕ} (c : Fin n → R)
    (M : Matrix (Fin (n + 1)) (Fin m) R) (i : Fin n) (j : Fin m) :
    (rowClearMat R c * M) i.succ j = M i.succ j - c i * M 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  rw [rowClearMat_succ_zero]
  rw [Finset.sum_eq_single i]
  · rw [rowClearMat_succ_succ]
    rw [if_pos rfl, one_mul]
    ring
  · intro k _ hki
    rw [rowClearMat_succ_succ]
    rw [if_neg (fun h => hki h.symm)]
    rw [zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Right multiplication by `colClearMat` leaves column `0` unchanged. -/
lemma mul_colClearMat_zero (R : Type*) [CommRing R] {n m : ℕ} (d : Fin n → R)
    (M : Matrix (Fin m) (Fin (n + 1)) R) (i : Fin m) :
    (M * colClearMat R d) i 0 = M i 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [colClearMat_zero_zero, colClearMat_succ_zero, mul_one, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- Right multiplication by `colClearMat` subtracts `d j` times column `0` from column `j+1`. -/
lemma mul_colClearMat_succ (R : Type*) [CommRing R] {n m : ℕ} (d : Fin n → R)
    (M : Matrix (Fin m) (Fin (n + 1)) R) (i : Fin m) (j : Fin n) :
    (M * colClearMat R d) i j.succ = M i j.succ - d j * M i 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  rw [colClearMat_zero_succ]
  rw [Finset.sum_eq_single j]
  · rw [colClearMat_succ_succ]
    rw [if_pos rfl, mul_one]
    rw [mul_comm (M i 0) (-d j)]
    rw [show -d j * M i 0 + M i j.succ = M i j.succ - d j * M i 0 from by ring]
  · intro k _ hkj
    rw [colClearMat_succ_succ]
    rw [if_neg hkj]
    rw [mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ j) hi

/-- `rowClearMat c` is invertible with inverse `rowClearMat (-c)`. -/
lemma rowClearMat_mul_neg (R : Type*) [CommRing R] {n : ℕ} (c : Fin n → R) :
    rowClearMat R c * rowClearMat R (-c) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  cases i using Fin.cases with
  | zero =>
    rw [rowClearMat_mul_zero]
    cases j using Fin.cases with
    | zero => rw [rowClearMat_zero_zero, if_pos rfl]
    | succ j => rw [rowClearMat_zero_succ, if_neg (Fin.succ_ne_zero j).symm]
  | succ i =>
    rw [rowClearMat_mul_succ]
    cases j using Fin.cases with
    | zero =>
      rw [rowClearMat_succ_zero, rowClearMat_zero_zero, if_neg (Fin.succ_ne_zero i)]
      simp only [Pi.neg_apply, neg_neg]
      rw [mul_one, sub_self]
    | succ j =>
      rw [rowClearMat_succ_succ, rowClearMat_zero_succ]
      simp only [Pi.neg_apply, neg_neg, mul_zero, sub_zero, Fin.succ_inj]

/-- `colClearMat d` is invertible with inverse `colClearMat (-d)`. -/
lemma colClearMat_mul_neg (R : Type*) [CommRing R] {n : ℕ} (d : Fin n → R) :
    colClearMat R d * colClearMat R (-d) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  cases j using Fin.cases with
  | zero =>
    rw [mul_colClearMat_zero]
    cases i using Fin.cases with
    | zero => rw [colClearMat_zero_zero, if_pos rfl]
    | succ i => rw [colClearMat_succ_zero, if_neg (Fin.succ_ne_zero i)]
  | succ j =>
    rw [mul_colClearMat_succ]
    cases i using Fin.cases with
    | zero =>
      rw [colClearMat_zero_succ, colClearMat_zero_zero, if_neg (Fin.succ_ne_zero j).symm]
      simp only [Pi.neg_apply, neg_neg]
      rw [mul_one, sub_self]
    | succ i =>
      rw [colClearMat_succ_succ, colClearMat_succ_zero]
      simp only [Pi.neg_apply, neg_neg, mul_zero, sub_zero, Fin.succ_inj]

/-- `rowClearMat c` as an element of `GL (Fin (n+1)) R`. -/
noncomputable def rowClearGL (R : Type*) [CommRing R] {n : ℕ} (c : Fin n → R) :
    GL (Fin (n + 1)) R where
  val := rowClearMat R c
  inv := rowClearMat R (-c)
  val_inv := rowClearMat_mul_neg R c
  inv_val := by
    have h := rowClearMat_mul_neg R (-c)
    have hc : -(-c) = c := by funext i; exact neg_neg (c i)
    rwa [hc] at h

/-- `colClearMat d` as an element of `GL (Fin (n+1)) R`. -/
noncomputable def colClearGL (R : Type*) [CommRing R] {n : ℕ} (d : Fin n → R) :
    GL (Fin (n + 1)) R where
  val := colClearMat R d
  inv := colClearMat R (-d)
  val_inv := colClearMat_mul_neg R d
  inv_val := by
    have h := colClearMat_mul_neg R (-d)
    have hd : -(-d) = d := by funext i; exact neg_neg (d i)
    rwa [hd] at h

/-! ## Lifting matrices on `Fin n` to block matrices on `Fin (n+1)` -/

/-- Embed a matrix on `Fin n` into the lower-right block of a matrix on `Fin (n+1)`. -/
noncomputable def liftMat (R : Type*) [CommRing R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    if h : i = 0 then (if j = 0 then 1 else 0)
    else if h2 : j = 0 then 0
    else g (Fin.pred i h) (Fin.pred j h2)

/-- Entry `(0,0)` of `liftMat`. -/
lemma liftMat_zero_zero (R : Type*) [CommRing R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R) :
    liftMat R g 0 0 = 1 := by
  rw [liftMat, Matrix.of_apply]
  simp only [dite_true, ite_true]

/-- Entry `(0,j+1)` of `liftMat`. -/
lemma liftMat_zero_succ (R : Type*) [CommRing R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R)
    (j : Fin n) : liftMat R g 0 j.succ = 0 := by
  rw [liftMat, Matrix.of_apply]
  rw [dif_pos rfl, if_neg (Fin.succ_ne_zero j)]

/-- Entry `(i+1,0)` of `liftMat`. -/
lemma liftMat_succ_zero (R : Type*) [CommRing R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R)
    (i : Fin n) : liftMat R g i.succ 0 = 0 := by
  rw [liftMat, Matrix.of_apply]
  rw [dif_neg (Fin.succ_ne_zero i), dif_pos rfl]

/-- Entry `(i+1,j+1)` of `liftMat`. -/
lemma liftMat_succ_succ (R : Type*) [CommRing R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) : liftMat R g i.succ j.succ = g i j := by
  rw [liftMat, Matrix.of_apply]
  rw [dif_neg (Fin.succ_ne_zero i), dif_neg (Fin.succ_ne_zero j), Fin.pred_succ, Fin.pred_succ]

/-- Left multiplication by `liftMat g` leaves row `0` unchanged. -/
lemma liftMat_mul_zero (R : Type*) [CommRing R] {n m : ℕ} (g : Matrix (Fin n) (Fin n) R)
    (M : Matrix (Fin (n + 1)) (Fin m) R) (j : Fin m) :
    (liftMat R g * M) 0 j = M 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [liftMat_zero_zero, liftMat_zero_succ, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero]

/-- Left multiplication by `liftMat g` applies `g` to the lower rows. -/
lemma liftMat_mul_succ (R : Type*) [CommRing R] {n m : ℕ} (g : Matrix (Fin n) (Fin n) R)
    (M : Matrix (Fin (n + 1)) (Fin m) R) (i : Fin n) (j : Fin m) :
    (liftMat R g * M) i.succ j = ∑ k : Fin n, g i k * M k.succ j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  rw [liftMat_succ_zero]
  rw [zero_mul, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [liftMat_succ_succ]

/-- Right multiplication by `liftMat g` leaves column `0` unchanged. -/
lemma mul_liftMat_zero (R : Type*) [CommRing R] {n m : ℕ} (g : Matrix (Fin n) (Fin n) R)
    (M : Matrix (Fin m) (Fin (n + 1)) R) (i : Fin m) :
    (M * liftMat R g) i 0 = M i 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [liftMat_zero_zero, liftMat_succ_zero, mul_one, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- Right multiplication by `liftMat g` applies `g` to the lower columns. -/
lemma mul_liftMat_succ (R : Type*) [CommRing R] {n m : ℕ} (g : Matrix (Fin n) (Fin n) R)
    (M : Matrix (Fin m) (Fin (n + 1)) R) (i : Fin m) (j : Fin n) :
    (M * liftMat R g) i j.succ = ∑ k : Fin n, M i k.succ * g k j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  rw [liftMat_zero_succ]
  rw [mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [liftMat_succ_succ]

/-- `liftMat` is multiplicative. -/
lemma liftMat_mul_liftMat (R : Type*) [CommRing R] {n : ℕ}
    (g h : Matrix (Fin n) (Fin n) R) :
    liftMat R g * liftMat R h = liftMat R (g * h) := by
  ext i j
  cases i using Fin.cases with
  | zero =>
    rw [liftMat_mul_zero]
    cases j using Fin.cases with
    | zero => rw [liftMat_zero_zero, liftMat_zero_zero]
    | succ j => rw [liftMat_zero_succ, liftMat_zero_succ]
  | succ i =>
    rw [liftMat_mul_succ]
    cases j using Fin.cases with
    | zero =>
      rw [liftMat_succ_zero]
      apply Finset.sum_eq_zero
      intro k _
      rw [liftMat_succ_zero, mul_zero]
    | succ j =>
      rw [liftMat_succ_succ]
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [liftMat_succ_succ]

/-- `liftMat` of the identity is the identity. -/
lemma liftMat_one (R : Type*) [CommRing R] {n : ℕ} :
    liftMat R (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rw [liftMat_zero_zero, if_pos rfl]
    | succ j => rw [liftMat_zero_succ, if_neg (Fin.succ_ne_zero j).symm]
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [liftMat_succ_zero, if_neg (Fin.succ_ne_zero i)]
    | succ j =>
      rw [liftMat_succ_succ, Matrix.one_apply]
      simp only [Fin.succ_inj]

/-- Lift an element of `GL (Fin n) R` to `GL (Fin (n+1)) R` by the identity on the first coordinate. -/
noncomputable def liftGL (R : Type*) [CommRing R] {n : ℕ} (g : GL (Fin n) R) :
    GL (Fin (n + 1)) R where
  val := liftMat R (g : Matrix (Fin n) (Fin n) R)
  inv := liftMat R ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
  val_inv := by
    rw [liftMat_mul_liftMat]
    have h : ((g : Matrix (Fin n) (Fin n) R) * ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) = 1 :=
      Units.mul_inv g
    rw [h, liftMat_one]
  inv_val := by
    rw [liftMat_mul_liftMat]
    have h : (((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R)) = 1 :=
      Units.inv_mul g
    rw [h, liftMat_one]

/-- The matrix underlying `liftGL` is `liftMat`. -/
@[simp]
lemma liftGL_val (R : Type*) [CommRing R] {n : ℕ} (g : GL (Fin n) R) :
    ((liftGL R g : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      liftMat R (g : Matrix (Fin n) (Fin n) R) := rfl

/-- A block matrix with first row and column cleared is diagonalized by lifted units. -/
lemma liftGL_block_diag (R : Type*) [CommRing R] {n : ℕ}
    (U V : GL (Fin n) R) (p : R) (B : Matrix (Fin n) (Fin n) R) (d : Fin n → R)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hC00 : C 0 0 = p)
    (hC0 : ∀ j : Fin n, C 0 j.succ = 0)
    (hCi : ∀ i : Fin n, C i.succ 0 = 0)
    (hCB : ∀ i j : Fin n, C i.succ j.succ = B i j)
    (hdiag : (U : Matrix (Fin n) (Fin n) R) * B *
      (V : Matrix (Fin n) (Fin n) R) = Matrix.diagonal d) :
    (liftGL R U : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * C *
        (liftGL R V : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      Matrix.diagonal (Fin.cases p d) := by
  ext i j
  simp only [liftGL_val]
  /- Compute the left product row by row using the block structure. -/
  have hleft0 : ∀ j : Fin (n + 1),
      (liftMat R (U : Matrix (Fin n) (Fin n) R) * C) 0 j = C 0 j :=
    fun j => liftMat_mul_zero R (U : Matrix (Fin n) (Fin n) R) C j
  have hleftSucc : ∀ (i : Fin n) (j : Fin (n + 1)),
      (liftMat R (U : Matrix (Fin n) (Fin n) R) * C) i.succ j =
        ∑ k : Fin n, (U : Matrix (Fin n) (Fin n) R) i k * C k.succ j :=
    fun i j => liftMat_mul_succ R (U : Matrix (Fin n) (Fin n) R) C i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      /- `(0,0)` entry: only the `0`-th column contributes. -/
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      rw [hleft0 0, hC00, liftMat_zero_zero, mul_one]
      have hzero : ∀ k : Fin n,
          (liftMat R (U : Matrix (Fin n) (Fin n) R) * C) 0 k.succ *
            liftMat R (V : Matrix (Fin n) (Fin n) R) k.succ 0 = 0 := by
        intro k
        rw [hleft0 k.succ, hC0 k, zero_mul]
      rw [Finset.sum_eq_zero (fun k _ => hzero k), add_zero]
      rw [Matrix.diagonal_apply, if_pos rfl, Fin.cases_zero]
    | succ j =>
      /- `(0,j+1)` entry vanishes. -/
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      rw [hleft0 0, hC00, liftMat_zero_succ, mul_zero, zero_add]
      have hzero : ∀ k : Fin n,
          (liftMat R (U : Matrix (Fin n) (Fin n) R) * C) 0 k.succ *
            liftMat R (V : Matrix (Fin n) (Fin n) R) k.succ j.succ = 0 := by
        intro k
        rw [hleft0 k.succ, hC0 k, zero_mul]
      rw [Finset.sum_eq_zero (fun k _ => hzero k)]
      rw [Matrix.diagonal_apply, if_neg (Fin.succ_ne_zero j).symm]
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      /- `(i+1,0)` entry vanishes. -/
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have hzero0 : (liftMat R (U : Matrix (Fin n) (Fin n) R) * C) i.succ 0 = 0 := by
        rw [hleftSucc i 0]
        exact Finset.sum_eq_zero (fun k _ => by rw [hCi k, mul_zero])
      rw [hzero0, zero_mul, zero_add]
      have hzero : ∀ k : Fin n,
          (liftMat R (U : Matrix (Fin n) (Fin n) R) * C) i.succ k.succ *
            liftMat R (V : Matrix (Fin n) (Fin n) R) k.succ 0 = 0 := by
        intro k
        rw [liftMat_succ_zero, mul_zero]
      rw [Finset.sum_eq_zero (fun k _ => hzero k)]
      rw [Matrix.diagonal_apply, if_neg (Fin.succ_ne_zero i)]
    | succ j =>
      /- `(i+1,j+1)` entry is the corresponding entry of `U * B * V`. -/
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have hzero0 : (liftMat R (U : Matrix (Fin n) (Fin n) R) * C) i.succ 0 = 0 := by
        rw [hleftSucc i 0]
        exact Finset.sum_eq_zero (fun k _ => by rw [hCi k, mul_zero])
      rw [hzero0, zero_mul, zero_add]
      have hterm : ∀ k : Fin n,
          (liftMat R (U : Matrix (Fin n) (Fin n) R) * C) i.succ k.succ *
              liftMat R (V : Matrix (Fin n) (Fin n) R) k.succ j.succ =
            ((U : Matrix (Fin n) (Fin n) R) * B) i k *
              (V : Matrix (Fin n) (Fin n) R) k j := by
        intro k
        rw [hleftSucc i k.succ, liftMat_succ_succ]
        have hsumB : (∑ m : Fin n,
            (U : Matrix (Fin n) (Fin n) R) i m * C m.succ k.succ) =
            ((U : Matrix (Fin n) (Fin n) R) * B) i k := by
          rw [Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro m _
          rw [hCB m k]
        rw [hsumB]
      rw [Finset.sum_congr rfl (fun k _ => hterm k)]
      rw [← Matrix.mul_apply, hdiag]
      rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
      simp only [Fin.succ_inj, Fin.cases_succ]

/-! ## Left-right equivalence and elementary matrix actions -/

/-- Left-right equivalence of square matrices by invertible matrices. -/
def SmithRel (R : Type*) [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ U V : GL (Fin n) R,
    (U : Matrix (Fin n) (Fin n) R) * A * (V : Matrix (Fin n) (Fin n) R) = B

/-- Left-right equivalence is reflexive. -/
lemma SmithRel.refl (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : SmithRel R A A := by
  refine ⟨1, 1, ?_⟩
  simp only [Units.val_one, Matrix.one_mul, Matrix.mul_one]

/-- Left-right equivalence is transitive. -/
lemma SmithRel.trans (R : Type*) [CommRing R] {n : ℕ}
    {A B C : Matrix (Fin n) (Fin n) R}
    (hAB : SmithRel R A B) (hBC : SmithRel R B C) : SmithRel R A C := by
  rcases hAB with ⟨U, V, hUV⟩
  rcases hBC with ⟨U', V', hUV'⟩
  refine ⟨U' * U, V * V', ?_⟩
  rw [Units.val_mul, Units.val_mul]
  calc
    (↑U' : Matrix (Fin n) (Fin n) R) * (↑U : Matrix (Fin n) (Fin n) R) * A *
        ((↑V : Matrix (Fin n) (Fin n) R) * (↑V' : Matrix (Fin n) (Fin n) R))
        = (↑U' : Matrix (Fin n) (Fin n) R) *
            ((↑U : Matrix (Fin n) (Fin n) R) * A * (↑V : Matrix (Fin n) (Fin n) R)) *
            (↑V' : Matrix (Fin n) (Fin n) R) := by
          simp only [Matrix.mul_assoc]
    _ = (↑U' : Matrix (Fin n) (Fin n) R) * B * (↑V' : Matrix (Fin n) (Fin n) R) := by rw [hUV]
    _ = C := hUV'

/-- Left multiplication by a unit matrix preserves left-right equivalence. -/
lemma SmithRel.left_mul (R : Type*) [CommRing R] {n : ℕ}
    (W : GL (Fin n) R) {A B : Matrix (Fin n) (Fin n) R}
    (h : SmithRel R A B) : SmithRel R A ((W : Matrix (Fin n) (Fin n) R) * B) := by
  rcases h with ⟨U, V, hUV⟩
  refine ⟨W * U, V, ?_⟩
  rw [Units.val_mul]
  calc
    (↑W : Matrix (Fin n) (Fin n) R) * (↑U : Matrix (Fin n) (Fin n) R) * A *
        (↑V : Matrix (Fin n) (Fin n) R)
        = (↑W : Matrix (Fin n) (Fin n) R) *
            ((↑U : Matrix (Fin n) (Fin n) R) * A * (↑V : Matrix (Fin n) (Fin n) R)) := by
          simp only [Matrix.mul_assoc]
    _ = (↑W : Matrix (Fin n) (Fin n) R) * B := by rw [hUV]

/-- Right multiplication by a unit matrix preserves left-right equivalence. -/
lemma SmithRel.right_mul (R : Type*) [CommRing R] {n : ℕ}
    (W : GL (Fin n) R) {A B : Matrix (Fin n) (Fin n) R}
    (h : SmithRel R A B) : SmithRel R A (B * (W : Matrix (Fin n) (Fin n) R)) := by
  rcases h with ⟨U, V, hUV⟩
  refine ⟨U, V * W, ?_⟩
  rw [Units.val_mul]
  calc
    (↑U : Matrix (Fin n) (Fin n) R) * A *
        ((↑V : Matrix (Fin n) (Fin n) R) * (↑W : Matrix (Fin n) (Fin n) R))
        = (↑U : Matrix (Fin n) (Fin n) R) * A * (↑V : Matrix (Fin n) (Fin n) R) *
            (↑W : Matrix (Fin n) (Fin n) R) := by
          simp only [Matrix.mul_assoc]
    _ = B * (↑W : Matrix (Fin n) (Fin n) R) := by rw [hUV]

/-- Underlying matrix of `GeneralLinearGroup.swap`. -/
lemma glSwap_val (R : Type*) [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) :
    ((Matrix.GeneralLinearGroup.swap R i j : GL n R) : Matrix n n R) =
      Matrix.swap R i j := rfl

/-- Underlying matrix of `GeneralLinearGroup.rowScale`. -/
lemma glRowScale_val (R : Type*) [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (i : n) (c : Rˣ) :
    ((Matrix.GeneralLinearGroup.rowScale (R := R) i c : GL n R) : Matrix n n R) =
      Matrix.rowScale i (c : R) := rfl

/-- Left multiplying by a swap permutes rows via `Equiv.swap`. -/
lemma swap_mul_entry {R : Type*} [CommRing R] {n m : Type*} [Fintype n] [DecidableEq n]
    (i j : n) (P : Matrix n m R) (a : n) (b : m) :
    (Matrix.swap R i j * P) a b = P (Equiv.swap i j a) b := by
  rw [Matrix.swap, PEquiv.toMatrix_toPEquiv_mul]
  rfl

/-- Right multiplying by a swap permutes columns via `Equiv.swap`. -/
lemma mul_swap_entry {R : Type*} [CommRing R] {n m : Type*} [Fintype n] [DecidableEq n]
    (i j : n) (P : Matrix m n R) (a : m) (b : n) :
    (P * Matrix.swap R i j) a b = P a (Equiv.swap i j b) := by
  rw [Matrix.swap, PEquiv.mul_toMatrix_toPEquiv]
  rw [Equiv.symm_swap]
  rfl

/-- Left multiplying by a row scale scales the chosen row. -/
lemma rowScale_mul_entry_same {R : Type*} [CommRing R] {n m : Type*}
    [Fintype n] [DecidableEq n] (i : n) (c : Rˣ) (M : Matrix n m R) (j : m) :
    (((Matrix.GeneralLinearGroup.rowScale (R := R) i c : GL n R) : Matrix n n R) * M) i j =
      (c : R) * M i j := by
  rw [glRowScale_val, Matrix.rowScale_mul, Matrix.updateRow_apply, if_pos rfl]
  rfl

/-- Left multiplying by a row scale leaves other rows unchanged. -/
lemma rowScale_mul_entry_ne {R : Type*} [CommRing R] {n m : Type*}
    [Fintype n] [DecidableEq n] (i a : n) (ha : a ≠ i) (c : Rˣ)
    (M : Matrix n m R) (j : m) :
    (((Matrix.GeneralLinearGroup.rowScale (R := R) i c : GL n R) : Matrix n n R) * M) a j =
      M a j := by
  rw [glRowScale_val, Matrix.rowScale_mul, Matrix.updateRow_apply, if_neg ha]

/-- If a unit has valuation zero, multiplication by it preserves valuation. -/
lemma truncVal_mul_of_val_zero (F : Type*) [Field F] (k : ℕ) {u x : Rk F k}
    (hu : truncVal F k u = 0) : truncVal F k (u * x) = truncVal F k x := by
  rw [truncVal_mul, hu, zero_add]
  exact min_eq_right (truncVal_le_k F k x)

/-- A nonzero element with valuation `m < k` is `t^m` times a unit. -/
lemma exists_unit_mul_eq_of_truncVal (F : Type*) [Field F] (k : ℕ) {p : Rk F k} {m : ℕ}
    (hval : truncVal F k p = m) (hmk : m < k) :
    ∃ u : (Rk F k)ˣ, p = truncT F k ^ m * (u : Rk F k) := by
  /- Divide by `t^m` and use that the resulting constant term is nonzero. -/
  let q : Rk F k := truncQuotPow F k p m
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le m) hmk
  have hq : truncCoeff F k q ⟨0, hk⟩ ≠ 0 := by
    rw [show q = truncQuotPow F k p m from rfl, truncCoeff_truncQuotPow]
    have hlt : m + 0 < k := by simpa only [Nat.add_zero] using hmk
    rw [dif_pos hlt]
    have hne0 := truncCoeff_val_ne_zero F k (by rw [hval]; exact hmk)
    have hneidx : (⟨truncVal F k p, by rw [hval]; exact hmk⟩ : Fin k) = ⟨m, hmk⟩ :=
      Fin.ext hval
    rw [hneidx] at hne0
    have hidx : (⟨m + 0, hlt⟩ : Fin k) = ⟨m, hmk⟩ := Fin.ext (Nat.add_zero m)
    rw [hidx]
    exact hne0
  have hunit : IsUnit q := isUnit_of_coeff_zero_ne_zero F k hq
  refine ⟨hunit.unit, ?_⟩
  rw [hunit.unit_spec]
  have hp_eq : truncT F k ^ m * q = p := by
    apply truncT_pow_mul_truncQuotPow_eq
    intro i hi
    exact truncCoeff_eq_zero_of_lt_val F k (by rw [hval]; exact hi)
  exact hp_eq.symm

/-- The matrix underlying `rowClearGL` is `rowClearMat`. -/
@[simp]
lemma rowClearGL_val (R : Type*) [CommRing R] {n : ℕ} (c : Fin n → R) :
    ((rowClearGL R c : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      rowClearMat R c := rfl

/-- The matrix underlying `colClearGL` is `colClearMat`. -/
@[simp]
lemma colClearGL_val (R : Type*) [CommRing R] {n : ℕ} (d : Fin n → R) :
    ((colClearGL R d : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      colClearMat R d := rfl

/-- If every target entry has valuation at least `m`, a scaled pivot and clearing produce
a block matrix satisfying the induction hypotheses. -/
theorem smith_exists_of_lower (F : Type*) [Field F] (k : ℕ) :
    ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) (Rk F k)) (m0 : ℕ),
      m0 ≤ k →
      (∀ i j : Fin n, m0 ≤ truncVal F k (P i j)) →
      ∃ (a : Fin n → ℕ) (U V : GL (Fin n) (Rk F k)),
        (∀ i : Fin n, m0 ≤ a i) ∧
        (∀ i : Fin n, a i ≤ k) ∧
        (∀ i j : Fin n, i < j → a i ≤ a j) ∧
        (U : Matrix (Fin n) (Fin n) (Rk F k)) * P *
            (V : Matrix (Fin n) (Fin n) (Rk F k)) =
          Matrix.diagonal (fun i => truncT F k ^ a i) := by
  intro n
  induction n with
  | zero =>
    intro P m0 hm0 hP
    /- The `0 × 0` matrix is already diagonal. -/
    refine ⟨fun i => Fin.elim0 i, 1, 1, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i j hij
      exact Fin.elim0 i
    · ext i j
      exact Fin.elim0 i
  | succ n ih =>
    intro P m0 hm0 hP
    classical
    by_cases hPzero : P = 0
    · /- The zero matrix has all exponents equal to `k`. -/
      refine ⟨fun _ => k, 1, 1, ?_, ?_, ?_, ?_⟩
      · intro i
        exact hm0
      · intro i
        exact le_rfl
      · intro i j hij
        exact le_rfl
      · rw [hPzero]
        ext i j
        rw [Units.val_one, Matrix.one_mul, Matrix.mul_one, Matrix.zero_apply,
          Matrix.diagonal_apply]
        by_cases hij : i = j
        · rw [if_pos hij, truncT_pow_k F k]
        · rw [if_neg hij]
    · /- Find an entry of minimal valuation. -/
      let vals : Finset ℕ :=
        (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).image
          (fun p => truncVal F k (P p.1 p.2))
      have hvals_nonempty : vals.Nonempty := by
        refine ⟨truncVal F k (P 0 0), Finset.mem_image.mpr ?_⟩
        exact ⟨(0, 0), Finset.mem_univ _, rfl⟩
      let m : ℕ := vals.min' hvals_nonempty
      have hm_mem : m ∈ vals := Finset.min'_mem vals hvals_nonempty
      obtain ⟨⟨i0, j0⟩, _, hpair⟩ := Finset.mem_image.mp hm_mem
      have hm_val : truncVal F k (P i0 j0) = m := hpair
      /- Some entry is nonzero because `P ≠ 0`, so `m < k`. -/
      have hex_nonzero : ∃ i j : Fin (n + 1), P i j ≠ 0 := by
        by_contra hnone
        apply hPzero
        ext i j
        by_contra hne
        exact hnone ⟨i, j, hne⟩
      obtain ⟨iz, jz, hz⟩ := hex_nonzero
      have hzlt : truncVal F k (P iz jz) < k := (truncVal_lt_k_iff F k _).2 hz
      have hm_le_z : m ≤ truncVal F k (P iz jz) :=
        Finset.min'_le vals _ (Finset.mem_image.mpr ⟨(iz, jz), Finset.mem_univ _, rfl⟩)
      have hm_lt_k : m < k := lt_of_le_of_lt hm_le_z hzlt
      have hm_le_k : m ≤ k := Nat.le_of_lt hm_lt_k
      have hm0_le_m : m0 ≤ m := by
        rw [← hm_val]
        exact hP i0 j0
      have hall_ge : ∀ i j : Fin (n + 1), m ≤ truncVal F k (P i j) := by
        intro i j
        exact Finset.min'_le vals _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
      /- Move the minimal entry to `(0,0)` by swapping rows and columns. -/
      let U0 : GL (Fin (n + 1)) (Rk F k) := Matrix.GeneralLinearGroup.swap (Rk F k) 0 i0
      let V0 : GL (Fin (n + 1)) (Rk F k) := Matrix.GeneralLinearGroup.swap (Rk F k) 0 j0
      let P1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Rk F k) :=
        (U0 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Rk F k)) * P *
          (V0 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Rk F k))
      have hrel1 : SmithRel (Rk F k) P P1 := ⟨U0, V0, rfl⟩
      have hP1_00 : P1 0 0 = P i0 j0 := by
        change (Matrix.swap (Rk F k) 0 i0 * P * Matrix.swap (Rk F k) 0 j0) 0 0 =
          P i0 j0
        rw [mul_swap_entry, Equiv.swap_apply_left, swap_mul_entry, Equiv.swap_apply_left]
      have hP1_00_val : truncVal F k (P1 0 0) = m := by
        rw [hP1_00, hm_val]
      have hP1_vals : ∀ a b : Fin (n + 1), m ≤ truncVal F k (P1 a b) := by
        intro a b
        change m ≤ truncVal F k
          ((Matrix.swap (Rk F k) 0 i0 * P * Matrix.swap (Rk F k) 0 j0) a b)
        rw [mul_swap_entry, swap_mul_entry]
        exact hall_ge _ _
      /- Decompose the pivot as `t^m` times a unit and scale row `0`. -/
      obtain ⟨uUnit, hpivot_eq⟩ :=
        exists_unit_mul_eq_of_truncVal F k hP1_00_val hm_lt_k
      let U1 : GL (Fin (n + 1)) (Rk F k) :=
        Matrix.GeneralLinearGroup.rowScale (R := Rk F k) 0 uUnit⁻¹
      let P2 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Rk F k) :=
        (U1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Rk F k)) * P1
      have hrel2 : SmithRel (Rk F k) P P2 := SmithRel.left_mul (Rk F k) U1 hrel1
      have hU1_val : (U1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Rk F k)) =
          Matrix.rowScale 0 ((uUnit⁻¹ : (Rk F k)ˣ) : Rk F k) := glRowScale_val _ _ _
      have hP2_00 : P2 0 0 = truncT F k ^ m := by
        change (((Matrix.GeneralLinearGroup.rowScale (R := Rk F k) 0 uUnit⁻¹ :
            GL (Fin (n + 1)) (Rk F k)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (Rk F k)) *
            P1) 0 0 = truncT F k ^ m
        rw [rowScale_mul_entry_same _ _ _ _, hpivot_eq, ← mul_assoc]
        have hinv : ((uUnit⁻¹ : (Rk F k)ˣ) : Rk F k) * (uUnit : Rk F k) = 1 :=
          Units.inv_mul uUnit
        calc
          ((uUnit⁻¹ : (Rk F k)ˣ) : Rk F k) * truncT F k ^ m * (uUnit : Rk F k)
              = truncT F k ^ m *
                  (((uUnit⁻¹ : (Rk F k)ˣ) : Rk F k) * (uUnit : Rk F k)) := by ring
          _ = truncT F k ^ m * 1 := by rw [hinv]
          _ = truncT F k ^ m := mul_one _
      have huUnit_val : truncVal F k (uUnit : Rk F k) = 0 := by
        apply truncVal_eq_zero_of_isUnit F k (hk := Nat.lt_of_le_of_lt (Nat.zero_le m) hm_lt_k)
        exact ⟨uUnit, rfl⟩
      have huInv_val : truncVal F k ((uUnit⁻¹ : (Rk F k)ˣ) : Rk F k) = 0 := by
        apply truncVal_eq_zero_of_isUnit F k (hk := Nat.lt_of_le_of_lt (Nat.zero_le m) hm_lt_k)
        exact ⟨uUnit⁻¹, rfl⟩
      have hP2_vals : ∀ a b : Fin (n + 1), m ≤ truncVal F k (P2 a b) := by
        intro a b
        change m ≤ truncVal F k
          ((((Matrix.GeneralLinearGroup.rowScale (R := Rk F k) 0 uUnit⁻¹ :
            GL (Fin (n + 1)) (Rk F k)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (Rk F k)) *
            P1) a b)
        by_cases ha : a = 0
        · subst ha
          rw [rowScale_mul_entry_same _ _ _ _]
          rw [truncVal_mul_of_val_zero F k huInv_val]
          exact hP1_vals 0 b
        · rw [rowScale_mul_entry_ne _ _ ha _ _ _]
          exact hP1_vals a b
      /- Clearing coefficients for the first column and the first row. -/
      let c : Fin n → Rk F k := fun i => truncQuotPow F k (P2 i.succ 0) m
      let d : Fin n → Rk F k := fun j => truncQuotPow F k (P2 0 j.succ) m
      have hc_eq : ∀ i : Fin n, P2 i.succ 0 = truncT F k ^ m * c i := by
        intro i
        have hle : m ≤ truncVal F k (P2 i.succ 0) := hP2_vals i.succ 0
        have hz : ∀ l : Fin k, (l : ℕ) < m → truncCoeff F k (P2 i.succ 0) l = 0 :=
          fun l hl => truncCoeff_eq_zero_of_lt_val F k (lt_of_lt_of_le hl hle)
        exact (truncT_pow_mul_truncQuotPow_eq F k (P2 i.succ 0) m hz).symm
      have hd_eq : ∀ j : Fin n, P2 0 j.succ = truncT F k ^ m * d j := by
        intro j
        have hle : m ≤ truncVal F k (P2 0 j.succ) := hP2_vals 0 j.succ
        have hz : ∀ l : Fin k, (l : ℕ) < m → truncCoeff F k (P2 0 j.succ) l = 0 :=
          fun l hl => truncCoeff_eq_zero_of_lt_val F k (lt_of_lt_of_le hl hle)
        exact (truncT_pow_mul_truncQuotPow_eq F k (P2 0 j.succ) m hz).symm
      let Uc : GL (Fin (n + 1)) (Rk F k) := rowClearGL (Rk F k) c
      let Vc : GL (Fin (n + 1)) (Rk F k) := colClearGL (Rk F k) d
      let C : Matrix (Fin (n + 1)) (Fin (n + 1)) (Rk F k) :=
        (Uc : Matrix (Fin (n + 1)) (Fin (n + 1)) (Rk F k)) * P2 *
          (Vc : Matrix (Fin (n + 1)) (Fin (n + 1)) (Rk F k))
      have hrelC : SmithRel (Rk F k) P C := by
        have h1 := SmithRel.left_mul (Rk F k) Uc hrel2
        have h2 := SmithRel.right_mul (Rk F k) Vc h1
        exact h2
      /- Entry computations for the cleared matrix `C`. -/
      have hC00 : C 0 0 = truncT F k ^ m := by
        change ((rowClearMat (Rk F k) c * P2) * colClearMat (Rk F k) d) 0 0 = _
        rw [mul_colClearMat_zero, rowClearMat_mul_zero, hP2_00]
      have hC0 : ∀ j : Fin n, C 0 j.succ = 0 := by
        intro j
        change ((rowClearMat (Rk F k) c * P2) * colClearMat (Rk F k) d) 0 j.succ = 0
        rw [mul_colClearMat_succ, rowClearMat_mul_zero, rowClearMat_mul_zero,
          hd_eq j, hP2_00]
        rw [show truncT F k ^ m * d j - d j * truncT F k ^ m = 0 from by ring]
      have hCi : ∀ i : Fin n, C i.succ 0 = 0 := by
        intro i
        change ((rowClearMat (Rk F k) c * P2) * colClearMat (Rk F k) d) i.succ 0 = 0
        rw [mul_colClearMat_zero, rowClearMat_mul_succ, hP2_00, hc_eq i]
        rw [show truncT F k ^ m * c i - c i * truncT F k ^ m = 0 from by ring]
      /- The lower-right block `B`. -/
      let B : Matrix (Fin n) (Fin n) (Rk F k) :=
        Matrix.of fun i j => P2 i.succ j.succ - c i * P2 0 j.succ
      have hCB : ∀ i j : Fin n, C i.succ j.succ = B i j := by
        intro i j
        change ((rowClearMat (Rk F k) c * P2) * colClearMat (Rk F k) d) i.succ j.succ = B i j
        rw [mul_colClearMat_succ, rowClearMat_mul_succ, rowClearMat_mul_succ, hP2_00,
          hc_eq i]
        rw [show truncT F k ^ m * c i - c i * truncT F k ^ m = 0 from by ring, mul_zero, sub_zero]
        rfl
      have hB_vals : ∀ i j : Fin n, m ≤ truncVal F k (B i j) := by
        intro i j
        let q1 : Rk F k := truncQuotPow F k (P2 i.succ j.succ) m
        have hle1 : m ≤ truncVal F k (P2 i.succ j.succ) := hP2_vals i.succ j.succ
        have hz1 : ∀ l : Fin k, (l : ℕ) < m →
            truncCoeff F k (P2 i.succ j.succ) l = 0 :=
          fun l hl => truncCoeff_eq_zero_of_lt_val F k (lt_of_lt_of_le hl hle1)
        have hq1 : P2 i.succ j.succ = truncT F k ^ m * q1 :=
          (truncT_pow_mul_truncQuotPow_eq F k (P2 i.succ j.succ) m hz1).symm
        have hBeq : B i j = truncT F k ^ m * (q1 - c i * d j) := by
          change P2 i.succ j.succ - c i * P2 0 j.succ = _
          rw [hq1, hd_eq j]
          ring
        exact (truncVal_le_iff_dvd_tPow F k m (hm := hm_le_k) (B i j)).2
          ⟨q1 - c i * d j, hBeq⟩
      /- Apply the induction hypothesis to the lower-right block. -/
      obtain ⟨a', U', V', hlow', hle', hsorted', hdiag'⟩ :=
        ih B m hm_le_k hB_vals
      let a : Fin (n + 1) → ℕ := Fin.cases m a'
      /- Assemble the lifted diagonal form. -/
      have hlifty : (liftGL (Rk F k) U' : Matrix (Fin (n + 1)) (Fin (n + 1)) (Rk F k)) *
            C * (liftGL (Rk F k) V' : Matrix (Fin (n + 1)) (Fin (n + 1)) (Rk F k)) =
          Matrix.diagonal (fun i => truncT F k ^ a i) := by
        have hblock := liftGL_block_diag (Rk F k) U' V' (truncT F k ^ m) B
          (fun i => truncT F k ^ a' i) C hC00 hC0 hCi hCB hdiag'
        convert hblock using 2
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => rfl
      have hrelFinal : SmithRel (Rk F k) P (Matrix.diagonal (fun i => truncT F k ^ a i)) := by
        have hCfinal : SmithRel (Rk F k) C (Matrix.diagonal (fun i => truncT F k ^ a i)) :=
          ⟨liftGL (Rk F k) U', liftGL (Rk F k) V', hlifty⟩
        exact SmithRel.trans (Rk F k) hrelC hCfinal
      obtain ⟨U, V, hUV⟩ := hrelFinal
      refine ⟨a, U, V, ?_, ?_, ?_, hUV⟩
      · /- The lower bound is preserved. -/
        intro i
        cases i using Fin.cases with
        | zero => exact hm0_le_m
        | succ i => exact le_trans hm0_le_m (hlow' i)
      · /- Every exponent is at most `k`. -/
        intro i
        cases i using Fin.cases with
        | zero => exact hm_le_k
        | succ i => exact hle' i
      · /- The exponents are nondecreasing. -/
        intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl (0 : Fin (n + 1)))
          | succ j => exact hlow' j
        | succ i =>
          cases j using Fin.cases with
          | zero =>
            have hlt0 : i.succ < (0 : Fin (n + 1)) := hij
            exact (Nat.not_lt_zero i.succ.val hlt0).elim
          | succ j =>
            have hij' : i < j := Fin.succ_lt_succ_iff.mp hij
            exact hsorted' i j hij'

/-! ## Rank of `t^r • P` over `F` and the uniqueness invariant -/

/-- Multiplication by a fixed element of `R_k`, viewed as an `F`-linear map. -/
noncomputable def mulLin (F : Type*) [Field F] (k : ℕ) (a : Rk F k) :
    Rk F k →ₗ[F] Rk F k :=
  LinearMap.mul F (Rk F k) a

/-- On pure products, `mulLin` is multiplication in `R_k`. -/
@[simp]
lemma mulLin_apply (F : Type*) [Field F] (k : ℕ) (a x : Rk F k) :
    mulLin F k a x = a * x := rfl

/-- The finrank of a product of submodules is the sum of the finranks. -/
lemma finrank_submodule_pi (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    {M : ι → Type*} [(i : ι) → AddCommGroup (M i)]
    [(i : ι) → Module F (M i)] [∀ i, Module.Finite F (M i)]
    (p : (i : ι) → Submodule F (M i)) :
    Module.finrank F (Submodule.pi Set.univ p) = ∑ i, Module.finrank F (p i) := by
  /- Identify `Submodule.pi` with the product of the submodules. -/
  let e : ↥(Submodule.pi Set.univ p) ≃ₗ[F] ((i : ι) → ↥(p i)) :=
    { toFun := fun x i => ⟨x.1 i, (Submodule.mem_pi.mp x.2) i (Set.mem_univ i)⟩
      invFun := fun x =>
        ⟨fun i => (x i).1, by
          rw [Submodule.mem_pi]
          intro i _
          exact (x i).2⟩
      left_inv := by
        intro x
        rfl
      right_inv := by
        intro x
        rfl
      map_add' := by
        intro x y
        ext i
        rfl
      map_smul' := by
        intro c x
        ext i
        rfl }
  haveI : ∀ i, Module.Finite F (p i) := fun i => inferInstance
  haveI : ∀ i, Module.Free F (p i) := fun i => Module.Free.of_basis (Module.finBasis F (p i))
  rw [e.finrank_eq]
  exact Module.finrank_pi_fintype F

/-- Membership in the span of a subset of the standard basis is exactly vanishing of
coefficients outside the subset. -/
lemma mem_span_truncBasis_image_iff (F : Type*) [Field F] (k : ℕ)
    (S : Finset (Fin k)) (x : Rk F k) :
    x ∈ Submodule.span F ((truncBasis F k) '' (S : Set (Fin k))) ↔
      ∀ i : Fin k, i ∉ S → truncCoeff F k x i = 0 := by
  constructor
  · /- The coefficient condition defines a submodule containing the spanning set. -/
    let T : Submodule F (Rk F k) :=
      { carrier := {y | ∀ i : Fin k, i ∉ S → truncCoeff F k y i = 0}
        zero_mem' := by
          intro i _
          exact truncCoeff_zero F k i
        add_mem' := by
          intro x y hx hy i hi
          rw [truncCoeff_add, hx i hi, hy i hi, add_zero]
        smul_mem' := by
          intro c x hx i hi
          rw [truncCoeff_smul, hx i hi, mul_zero] }
    intro hx
    have hle : Submodule.span F ((truncBasis F k) '' (S : Set (Fin k))) ≤ T := by
      rw [Submodule.span_le]
      rintro y ⟨j, hj, rfl⟩ i hi
      rw [truncCoeff_basis]
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      rw [if_neg hne]
    exact hle hx
  · /- Drop the terms outside `S` from the basis expansion. -/
    intro hcoeff
    rw [eq_sum_truncCoeff F k x]
    have hsum := Finset.sum_subset (s₁ := S) (s₂ := Finset.univ)
      (f := fun i => truncCoeff F k x i • truncBasis F k i)
      (Finset.subset_univ S) (fun i _ hi => by rw [hcoeff i hi, zero_smul])
    rw [← hsum]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- A subset of the standard basis spans a subspace of dimension equal to its size. -/
lemma finrank_span_truncBasis_image (F : Type*) [Field F] (k : ℕ)
    (S : Finset (Fin k)) :
    Module.finrank F (Submodule.span F ((truncBasis F k) '' (S : Set (Fin k)))) = S.card := by
  /- The basis vectors indexed by `S` are linearly independent. -/
  let v : S → Rk F k := fun i => truncBasis F k i.val
  have hli : LinearIndependent F v :=
    (truncBasis F k).linearIndependent.comp Subtype.val Subtype.val_injective
  have hspan : Submodule.span F (Set.range v) =
      Submodule.span F ((truncBasis F k) '' (S : Set (Fin k))) := by
    congr 1
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [← hspan, finrank_span_eq_card hli]
  exact Fintype.card_coe S

/-- The range of multiplication by `t^c` on `R_k` has dimension `k - min k c`. -/
lemma finrank_range_mulLin_tPow (F : Type*) [Field F] (k c : ℕ) :
    Module.finrank F (LinearMap.range (mulLin F k (truncT F k ^ c))) = k - min k c := by
  classical
  /- The range is the span of the basis monomials `t^c, ..., t^(k-1)`. -/
  let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => c ≤ (i : ℕ))
  have hrange : LinearMap.range (mulLin F k (truncT F k ^ c)) =
      Submodule.span F ((truncBasis F k) '' (S : Set (Fin k))) := by
    apply Submodule.ext
    intro x
    rw [LinearMap.mem_range]
    rw [mem_span_truncBasis_image_iff]
    by_cases hck : c < k
    · /- For `c < k`, divisibility by `t^c` is valuation at least `c`. -/
      constructor
      · rintro ⟨y, hy⟩ i hi
        have hval : c ≤ truncVal F k x := by
          rw [← hy]
          exact (truncVal_le_iff_dvd_tPow F k c (hm := Nat.le_of_lt hck) _).2 ⟨y, rfl⟩
        have hi' : (i : ℕ) < c := by
          by_contra hnot
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.le_of_not_lt hnot⟩)
        exact truncCoeff_eq_zero_of_lt_val F k (lt_of_lt_of_le hi' hval)
      · intro hcoeff
        have hzero_below : ∀ i : Fin k, (i : ℕ) < c → truncCoeff F k x i = 0 := by
          intro i hi
          exact hcoeff i (by
            intro hmem
            exact absurd (Finset.mem_filter.mp hmem).2 (Nat.not_le_of_gt hi))
        have hval : c ≤ truncVal F k x :=
          le_truncVal_of_coeff_eq_zero_below F k (Nat.le_of_lt hck) hzero_below
        obtain ⟨y, hy⟩ :=
          (truncVal_le_iff_dvd_tPow F k c (hm := Nat.le_of_lt hck) x).1 hval
        exact ⟨y, by rw [mulLin_apply]; exact hy.symm⟩
    · /- For `c ≥ k`, both sides are the zero subspace. -/
      have hck' : k ≤ c := Nat.le_of_not_lt hck
      have hS : S = ∅ := by
        rw [show S = Finset.univ.filter (fun i : Fin k => c ≤ (i : ℕ)) from rfl]
        rw [Finset.filter_eq_empty_iff]
        intro i _ hle
        exact Nat.not_le_of_gt i.isLt (le_trans hck' hle)
      constructor
      · rintro ⟨y, hy⟩ i hi
        have hz : truncT F k ^ c = 0 := truncT_pow_eq_zero F hck'
        have hx0 : x = 0 := by
          rw [← hy, mulLin_apply, hz, zero_mul]
        rw [hx0]
        exact truncCoeff_zero F k i
      · intro hcoeff
        have hz : truncT F k ^ c = 0 := truncT_pow_eq_zero F hck'
        have hx0 : x = 0 := by
          apply eq_zero_of_truncCoeff_eq_zero F k
          intro i
          have hi : i ∉ S := by
            rw [hS]
            exact Finset.notMem_empty i
          exact hcoeff i hi
        refine ⟨0, ?_⟩
        rw [mulLin_apply, hz, zero_mul, hx0]
  rw [hrange, finrank_span_truncBasis_image]
  /- Count the complement `{i : Fin k | i < c}`. -/
  have hcompl : Sᶜ = Finset.univ.filter (fun i : Fin k => (i : ℕ) < c) := by
    ext i
    simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_le
  have hcard : S.card = k - min k c := by
    have hsum := Finset.card_add_card_compl S
    have hc' : Sᶜ.card = min k c := by
      rw [hcompl]
      exact Fin.card_filter_val_lt
    rw [hc'] at hsum
    rw [Fintype.card_fin] at hsum
    exact Nat.eq_sub_of_add_eq hsum
  exact hcard

/-- The rank over `F` of a diagonal matrix is the sum of the ranks of its diagonal entries. -/
lemma finrank_range_diagonal (F : Type*) [Field F] (k : ℕ) {n : ℕ}
    (d : Fin n → Rk F k) :
    Module.finrank F (LinearMap.range
        ((Matrix.mulVecLin (Matrix.diagonal d)).restrictScalars F)) =
      ∑ i, Module.finrank F (LinearMap.range (mulLin F k (d i))) := by
  classical
  /- Identify the range with the product of the coordinate ranges. -/
  have hrange : LinearMap.range
      ((Matrix.mulVecLin (Matrix.diagonal d)).restrictScalars F) =
      Submodule.pi Set.univ
        (fun i => LinearMap.range (mulLin F k (d i))) := by
    apply Submodule.ext
    intro y
    constructor
    · rintro ⟨x, hx⟩ i _
      refine ⟨x i, ?_⟩
      have hxi := congrFun hx i
      change (Matrix.diagonal d).mulVec x i = y i at hxi
      rw [Matrix.mulVec_diagonal] at hxi
      exact hxi
    · intro hy
      choose x hx using fun i => hy i (Set.mem_univ i)
      refine ⟨fun i => x i, ?_⟩
      ext i
      change (Matrix.diagonal d).mulVec (fun i => x i) i = y i
      rw [Matrix.mulVec_diagonal]
      exact hx i
  haveI : Module.Finite F (Rk F k) := Module.Finite.of_basis (truncBasis F k)
  rw [hrange]
  exact finrank_submodule_pi F _

/-- The `F`-rank of the map `x ↦ (t^r • M) x` on row vectors over `R_k`. -/
noncomputable def smithRank (F : Type*) [Field F] (k : ℕ) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Rk F k)) (r : ℕ) : ℕ :=
  Module.finrank F (LinearMap.range
    ((Matrix.mulVecLin ((truncT F k ^ r) • M)).restrictScalars F))

/-- An invertible matrix over `R_k` acts as an `F`-linear equivalence on row vectors. -/
noncomputable def glMatLinEquiv (F : Type*) [Field F] (k : ℕ) {n : ℕ}
    (U : GL (Fin n) (Rk F k)) :
    (Fin n → Rk F k) ≃ₗ[F] (Fin n → Rk F k) where
  toLinearMap := (Matrix.mulVecLin (U : Matrix (Fin n) (Fin n) (Rk F k))).restrictScalars F
  invFun := (Matrix.mulVecLin
    ((U⁻¹ : GL (Fin n) (Rk F k)) : Matrix (Fin n) (Fin n) (Rk F k))).restrictScalars F
  left_inv := by
    intro x
    change (Matrix.mulVecLin ((U⁻¹ : GL (Fin n) (Rk F k)) :
        Matrix (Fin n) (Fin n) (Rk F k)))
      ((Matrix.mulVecLin (U : Matrix (Fin n) (Fin n) (Rk F k))) x) = x
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul]
    have hmul : (((U⁻¹ : GL (Fin n) (Rk F k)) : Matrix (Fin n) (Fin n) (Rk F k)) *
        (U : Matrix (Fin n) (Fin n) (Rk F k))) = 1 :=
      Units.inv_mul U
    rw [hmul, Matrix.mulVecLin_one, LinearMap.id_apply]
  right_inv := by
    intro x
    change (Matrix.mulVecLin (U : Matrix (Fin n) (Fin n) (Rk F k)))
      ((Matrix.mulVecLin ((U⁻¹ : GL (Fin n) (Rk F k)) :
        Matrix (Fin n) (Fin n) (Rk F k))) x) = x
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul]
    have hmul : ((U : Matrix (Fin n) (Fin n) (Rk F k)) *
        ((U⁻¹ : GL (Fin n) (Rk F k)) : Matrix (Fin n) (Fin n) (Rk F k))) = 1 :=
      Units.mul_inv U
    rw [hmul, Matrix.mulVecLin_one, LinearMap.id_apply]

/-- The restricted `mulVecLin` of a product on the right factors as a composition. -/
lemma mulVecLin_restrictScalars_mul_right (F : Type*) [Field F] (k : ℕ) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Rk F k)) (V : GL (Fin n) (Rk F k)) :
    ((Matrix.mulVecLin (M * (V : Matrix (Fin n) (Fin n) (Rk F k)))).restrictScalars F) =
      ((Matrix.mulVecLin M).restrictScalars F).comp
        ((Matrix.mulVecLin (V : Matrix (Fin n) (Fin n) (Rk F k))).restrictScalars F) := by
  apply LinearMap.ext
  intro x
  change (Matrix.mulVecLin (M * (V : Matrix (Fin n) (Fin n) (Rk F k)))) x =
    (Matrix.mulVecLin M)
      ((Matrix.mulVecLin (V : Matrix (Fin n) (Fin n) (Rk F k))) x)
  rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul]

/-- The restricted `mulVecLin` of a product on the left factors as a composition. -/
lemma mulVecLin_restrictScalars_mul_left (F : Type*) [Field F] (k : ℕ) {n : ℕ}
    (U : GL (Fin n) (Rk F k)) (M : Matrix (Fin n) (Fin n) (Rk F k)) :
    ((Matrix.mulVecLin ((U : Matrix (Fin n) (Fin n) (Rk F k)) * M)).restrictScalars F) =
      ((Matrix.mulVecLin (U : Matrix (Fin n) (Fin n) (Rk F k))).restrictScalars F).comp
        ((Matrix.mulVecLin M).restrictScalars F) := by
  apply LinearMap.ext
  intro x
  change (Matrix.mulVecLin ((U : Matrix (Fin n) (Fin n) (Rk F k)) * M)) x =
    (Matrix.mulVecLin (U : Matrix (Fin n) (Fin n) (Rk F k)))
      ((Matrix.mulVecLin M) x)
  rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul]

/-- Right multiplication by an invertible matrix preserves `smithRank`. -/
lemma smithRank_mul_right (F : Type*) [Field F] (k : ℕ) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Rk F k)) (V : GL (Fin n) (Rk F k)) (r : ℕ) :
    smithRank F k (M * (V : Matrix (Fin n) (Fin n) (Rk F k))) r = smithRank F k M r := by
  unfold smithRank
  /- Pull the scalar `t^r` through the right factor. -/
  have hscaled : (truncT F k ^ r) • (M * (V : Matrix (Fin n) (Fin n) (Rk F k))) =
      ((truncT F k ^ r) • M) * (V : Matrix (Fin n) (Fin n) (Rk F k)) := by
    rw [Matrix.smul_mul]
  rw [hscaled, mulVecLin_restrictScalars_mul_right]
  /- A surjective linear map does not change the range under precomposition. -/
  have hsurj : Function.Surjective
      ((Matrix.mulVecLin (V : Matrix (Fin n) (Fin n) (Rk F k))).restrictScalars F) :=
    (glMatLinEquiv F k V).surjective
  have hrange : LinearMap.range
      (((Matrix.mulVecLin ((truncT F k ^ r) • M)).restrictScalars F).comp
        ((Matrix.mulVecLin (V : Matrix (Fin n) (Fin n) (Rk F k))).restrictScalars F)) =
      LinearMap.range ((Matrix.mulVecLin ((truncT F k ^ r) • M)).restrictScalars F) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      exact ⟨((Matrix.mulVecLin (V : Matrix (Fin n) (Fin n) (Rk F k))).restrictScalars F) x, rfl⟩
    · rintro y ⟨z, rfl⟩
      obtain ⟨x, hx⟩ := hsurj z
      exact ⟨x, by rw [LinearMap.comp_apply, hx]⟩
  rw [hrange]

/-- Left multiplication by an invertible matrix preserves `smithRank`. -/
lemma smithRank_mul_left (F : Type*) [Field F] (k : ℕ) {n : ℕ}
    (U : GL (Fin n) (Rk F k)) (M : Matrix (Fin n) (Fin n) (Rk F k)) (r : ℕ) :
    smithRank F k ((U : Matrix (Fin n) (Fin n) (Rk F k)) * M) r = smithRank F k M r := by
  unfold smithRank
  /- Pull the scalar `t^r` through the left factor. -/
  have hscaled : (truncT F k ^ r) • ((U : Matrix (Fin n) (Fin n) (Rk F k)) * M) =
      (U : Matrix (Fin n) (Fin n) (Rk F k)) * ((truncT F k ^ r) • M) := by
    rw [Matrix.mul_smul]
  rw [hscaled, mulVecLin_restrictScalars_mul_left]
  /- The left factor is an `F`-linear equivalence, so it preserves finrank of subspaces. -/
  have hrange : LinearMap.range
      (((Matrix.mulVecLin (U : Matrix (Fin n) (Fin n) (Rk F k))).restrictScalars F).comp
        ((Matrix.mulVecLin ((truncT F k ^ r) • M)).restrictScalars F)) =
      Submodule.map (glMatLinEquiv F k U).toLinearMap
        (LinearMap.range ((Matrix.mulVecLin ((truncT F k ^ r) • M)).restrictScalars F)) := by
    rw [LinearMap.range_comp]
    rfl
  rw [hrange]
  exact LinearEquiv.finrank_map_eq (glMatLinEquiv F k U) _

/-- `smithRank` is invariant under left-right equivalence. -/
lemma smithRank_of_SmithRel (F : Type*) [Field F] (k : ℕ) {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (Rk F k)} (h : SmithRel (Rk F k) A B) (r : ℕ) :
    smithRank F k A r = smithRank F k B r := by
  rcases h with ⟨U, V, hUV⟩
  rw [← hUV]
  -- Rewrite `smithRank ((U*A)*V)` using right and left invariance.
  rw [smithRank_mul_right F k ((U : Matrix (Fin n) (Fin n) (Rk F k)) * A) V r,
    smithRank_mul_left F k U A r]

/-- Rank formula for a diagonal matrix with entries `t^(a i)`. -/
lemma smithRank_diagonal (F : Type*) [Field F] (k : ℕ) {n : ℕ}
    (a : Fin n → ℕ) (r : ℕ) :
    smithRank F k (Matrix.diagonal (fun i => truncT F k ^ a i)) r =
      ∑ i, (k - min k (r + a i)) := by
  unfold smithRank
  /- Scalar multiplication by `t^r` turns `t^(a i)` into `t^(r + a i)`. -/
  have hscaled : (truncT F k ^ r) •
      Matrix.diagonal (fun i : Fin n => truncT F k ^ a i) =
      Matrix.diagonal (fun i : Fin n => truncT F k ^ (r + a i)) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij, smul_eq_mul, ← pow_add]
    · rw [if_neg hij, if_neg hij, smul_zero]
  rw [hscaled, finrank_range_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  exact finrank_range_mulLin_tPow F k (r + a i)

/-- Left-right equivalence is symmetric. -/
lemma SmithRel.symm (R : Type*) [CommRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (h : SmithRel R A B) : SmithRel R B A := by
  rcases h with ⟨U, V, hUV⟩
  refine ⟨U⁻¹, V⁻¹, ?_⟩
  rw [← hUV]
  calc
    (↑(U⁻¹) : Matrix (Fin n) (Fin n) R) *
        ((↑U : Matrix (Fin n) (Fin n) R) * A * (↑V : Matrix (Fin n) (Fin n) R)) *
        (↑(V⁻¹) : Matrix (Fin n) (Fin n) R)
        = ((↑(U⁻¹) : Matrix (Fin n) (Fin n) R) * (↑U : Matrix (Fin n) (Fin n) R)) *
            A * ((↑V : Matrix (Fin n) (Fin n) R) *
              (↑(V⁻¹) : Matrix (Fin n) (Fin n) R)) := by
          simp only [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin n) (Fin n) R) * A * 1 := by
          rw [Units.inv_mul U, Units.mul_inv V]
    _ = A := by simp only [Matrix.one_mul, Matrix.mul_one]

/-- The sum of the diagonal rank terms for exponents `a`. -/
def rankSum (k : ℕ) {n : ℕ} (a : Fin n → ℕ) (r : ℕ) : ℕ :=
  ∑ i : Fin n, (k - min k (r + a i))

/-- The number of exponents below a threshold. -/
def countLt {n : ℕ} (a : Fin n → ℕ) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => a i < t)).card

/-- A single step relation for `rankSum`, valid for `r ≤ k`. -/
lemma rankSum_step (k : ℕ) {n : ℕ} (a : Fin n → ℕ) {r : ℕ} (hr : r ≤ k) :
    rankSum k a r = rankSum k a (r + 1) + countLt a (k - r) := by
  classical
  unfold rankSum countLt
  /- Compare each summand. -/
  have hterm : ∀ i : Fin n,
      k - min k (r + a i) =
        (k - min k (r + 1 + a i)) + (if r + a i < k then (1 : ℕ) else 0) := by
    intro i
    by_cases h : r + a i < k
    · have hx1 : r + 1 + a i = (r + a i) + 1 := by ring
      have hxle : (r + a i) + 1 ≤ k := Nat.succ_le_of_lt h
      have hmin1 : min k (r + a i) = r + a i := min_eq_right (Nat.le_of_lt h)
      have hmin2 : min k (r + 1 + a i) = r + 1 + a i := by
        rw [hx1]
        exact min_eq_right hxle
      rw [if_pos h, hmin1, hmin2, hx1]
      /- `k - x = (k - (x+1)) + 1` for `x + 1 ≤ k`. -/
      apply Nat.sub_eq_of_eq_add
      calc
        k = (k - ((r + a i) + 1)) + ((r + a i) + 1) :=
          (Nat.sub_add_cancel hxle).symm
        _ = ((k - ((r + a i) + 1)) + 1) + (r + a i) := by ring
    · have hk : k ≤ r + a i := Nat.le_of_not_lt h
      have hx1 : r + 1 + a i = (r + a i) + 1 := by ring
      have hmin1 : min k (r + a i) = k := min_eq_left hk
      have hmin2 : min k (r + 1 + a i) = k := by
        rw [hx1]
        exact min_eq_left (le_trans hk (Nat.le_succ _))
      rw [if_neg h, hmin1, hmin2]
      simp only [Nat.sub_self, add_zero]
  calc
    ∑ i : Fin n, (k - min k (r + a i))
        = ∑ i : Fin n,
            ((k - min k (r + 1 + a i)) +
              (if r + a i < k then (1 : ℕ) else 0)) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
    _ = (∑ i : Fin n, (k - min k (r + 1 + a i))) +
          (∑ i : Fin n, (if r + a i < k then (1 : ℕ) else 0)) :=
          Finset.sum_add_distrib
    _ = (∑ i : Fin n, (k - min k (r + 1 + a i))) +
          (Finset.univ.filter (fun i : Fin n => a i < k - r)).card := by
        congr 1
        /- Convert the indicator sum to the cardinality of the filter. -/
        have hsum_if : (∑ i : Fin n, (if r + a i < k then (1 : ℕ) else 0)) =
            ∑ i : Fin n, (if a i < k - r then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : a i < k - r
          · have hi' : r + a i < k := by
              have hsum := (Nat.lt_sub_iff_add_lt (a := a i) (b := r) (c := k)).1 hi
              rwa [Nat.add_comm r (a i)]
            rw [if_pos hi, if_pos hi']
          · have hi' : ¬ r + a i < k := by
              intro hlt
              apply hi
              have hsum : a i + r < k := by rwa [Nat.add_comm r (a i)] at hlt
              exact (Nat.lt_sub_iff_add_lt (a := a i) (b := r) (c := k)).2 hsum
            rw [if_neg hi, if_neg hi']
        rw [hsum_if, Finset.card_filter]

/-- Equality of all `rankSum`s determines all threshold counts. -/
lemma countLt_eq_of_rankSum_eq (k : ℕ) {n : ℕ} {a b : Fin n → ℕ}
    (ha : ∀ i, a i ≤ k) (hb : ∀ i, b i ≤ k)
    (h : ∀ r, rankSum k a r = rankSum k b r) :
    ∀ t, countLt a t = countLt b t := by
  classical
  intro t
  by_cases htk : t ≤ k
  · /- Evaluate the step relation at `r = k - t`. -/
    let r : ℕ := k - t
    have hr : r ≤ k := Nat.sub_le k t
    have hrt : k - r = t := by
      change k - (k - t) = t
      apply Nat.sub_eq_of_eq_add
      rw [Nat.add_comm]
      exact (Nat.sub_add_cancel htk).symm
    have hstepA := rankSum_step k a hr
    have hstepB := rankSum_step k b hr
    rw [hrt] at hstepA hstepB
    have h1 := h r
    have h2 := h (r + 1)
    rw [hstepA, hstepB, h2] at h1
    exact Nat.add_left_cancel h1
  · /- Above `k`, both filters are the whole index set. -/
    have htk' : k < t := Nat.lt_of_not_le htk
    have hA : Finset.univ.filter (fun i : Fin n => a i < t) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro i _
      exact lt_of_le_of_lt (ha i) htk'
    have hB : Finset.univ.filter (fun i : Fin n => b i < t) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro i _
      exact lt_of_le_of_lt (hb i) htk'
    unfold countLt
    rw [hA, hB]

/-- For a nondecreasing sequence, membership at an index is detected by the threshold count. -/
lemma lt_iff_countLt_ge_of_sorted {n : ℕ} {a : Fin n → ℕ}
    (hs : ∀ i j : Fin n, i < j → a i ≤ a j) (i : Fin n) (t : ℕ) :
    a i < t ↔ (i : ℕ) + 1 ≤ countLt a t := by
  classical
  constructor
  · /- All indices `≤ i` lie below `t`. -/
    intro hi
    let T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => (j : ℕ) ≤ (i : ℕ))
    have hsub : T ⊆ Finset.univ.filter (fun j : Fin n => a j < t) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      have hjle : (j : ℕ) ≤ (i : ℕ) := hj.2
      by_cases hji : j = i
      · rw [hji]
        exact hi
      · have hji' : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
        have hlt : j < i := Fin.lt_def.mpr (lt_of_le_of_ne hjle hji')
        exact lt_of_le_of_lt (hs j i hlt) hi
    have hcardT : T.card = (i : ℕ) + 1 := by
      have hTeq : T = Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ) + 1) := by
        ext j
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.lt_succ_iff.symm
      rw [hTeq, Fin.card_filter_val_lt,
        min_eq_right (Nat.succ_le_of_lt i.isLt)]
    have hle := Finset.card_le_card hsub
    unfold countLt
    rw [← hcardT]
    exact hle
  · /- Contrapositive: if `t ≤ a i`, at most `i` indices lie below `t`. -/
    intro hcount
    by_contra hnot
    have hti : t ≤ a i := Nat.le_of_not_lt hnot
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => a j < t)
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ)) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hge
      have hjge : (i : ℕ) ≤ (j : ℕ) := Nat.le_of_not_lt hge
      by_cases hji : j = i
      · rw [hji] at hj
        exact Nat.not_lt_of_ge hti hj.2
      · have hji' : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
        have hlt : i < j := Fin.lt_def.mpr (lt_of_le_of_ne hjge hji')
        have hle : a i ≤ a j := hs i j hlt
        exact Nat.not_lt_of_ge (le_trans hti hle) hj.2
    have hcard : (Finset.univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ))).card = (i : ℕ) := by
      rw [Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt i.isLt)]
    have hle := Finset.card_le_card hsub
    have hS : S.card = countLt a t := rfl
    rw [hS, hcard] at hle
    exact Nat.not_le_of_lt (Nat.lt_succ_self (i : ℕ)) (le_trans hcount hle)

/-- A nondecreasing sequence is determined by its threshold counts. -/
lemma eq_of_sorted_of_countLt_eq {n : ℕ} {a b : Fin n → ℕ}
    (hsa : ∀ i j : Fin n, i < j → a i ≤ a j)
    (hsb : ∀ i j : Fin n, i < j → b i ≤ b j)
    (h : ∀ t, countLt a t = countLt b t) : a = b := by
  funext i
  apply le_antisymm
  · /- Compare threshold `b i + 1` to get `a i ≤ b i`. -/
    have hcnt : (i : ℕ) + 1 ≤ countLt a (b i + 1) := by
      rw [h (b i + 1)]
      exact (lt_iff_countLt_ge_of_sorted hsb i (b i + 1)).1 (Nat.lt_succ_self (b i))
    exact Nat.lt_succ_iff.mp ((lt_iff_countLt_ge_of_sorted hsa i (b i + 1)).2 hcnt)
  · /- Symmetric argument with threshold `a i + 1` to get `b i ≤ a i`. -/
    have hcnt : (i : ℕ) + 1 ≤ countLt b (a i + 1) := by
      rw [← h (a i + 1)]
      exact (lt_iff_countLt_ge_of_sorted hsa i (a i + 1)).1 (Nat.lt_succ_self (a i))
    exact Nat.lt_succ_iff.mp ((lt_iff_countLt_ge_of_sorted hsb i (a i + 1)).2 hcnt)

/-- Proposition `prop:smith`: Smith normal form over `R_k = F[t]/(t^k)`,
existence and uniqueness of the sorted exponent tuple. -/
theorem paper_prop_smith (F : Type*) [Field F] (k : ℕ) (_hk : 1 ≤ k) (n : ℕ)
    (P : Matrix (Fin n) (Fin n) (Rk F k)) :
    (∃ (a : Fin n → ℕ) (U V : GL (Fin n) (Rk F k)),
      (∀ i : Fin n, a i ≤ k) ∧
      (∀ i j : Fin n, i < j → a i ≤ a j) ∧
      (U : Matrix (Fin n) (Fin n) (Rk F k)) * P *
          (V : Matrix (Fin n) (Fin n) (Rk F k)) =
        Matrix.diagonal (fun i => truncT F k ^ a i)) ∧
    (∀ (a b : Fin n → ℕ) (U V U' V' : GL (Fin n) (Rk F k)),
      (∀ i : Fin n, a i ≤ k) →
      (∀ i : Fin n, b i ≤ k) →
      (∀ i j : Fin n, i < j → a i ≤ a j) →
      (∀ i j : Fin n, i < j → b i ≤ b j) →
      (U : Matrix (Fin n) (Fin n) (Rk F k)) * P *
          (V : Matrix (Fin n) (Fin n) (Rk F k)) =
        Matrix.diagonal (fun i => truncT F k ^ a i) →
      (U' : Matrix (Fin n) (Fin n) (Rk F k)) * P *
          (V' : Matrix (Fin n) (Fin n) (Rk F k)) =
        Matrix.diagonal (fun i => truncT F k ^ b i) →
      ∀ i : Fin n, a i = b i) := by
  constructor
  · /- Existence from the constructive induction. -/
    obtain ⟨a, U, V, _, hle, hsorted, hUV⟩ :=
      smith_exists_of_lower F k n P 0 (Nat.zero_le k) (fun i j => Nat.zero_le _)
    exact ⟨a, U, V, hle, hsorted, hUV⟩
  · /- Uniqueness from the rank invariants `smithRank`. -/
    intro a b U V U' V' ha hb hsa hsb hUV hUV'
    let R := Rk F k
    have hA : SmithRel R P (Matrix.diagonal (fun i => truncT F k ^ a i)) := ⟨U, V, hUV⟩
    have hB : SmithRel R P (Matrix.diagonal (fun i => truncT F k ^ b i)) := ⟨U', V', hUV'⟩
    have hAB : SmithRel R (Matrix.diagonal (fun i => truncT F k ^ a i))
        (Matrix.diagonal (fun i => truncT F k ^ b i)) :=
      SmithRel.trans R (SmithRel.symm R hA) hB
    have hrank : ∀ r, rankSum k a r = rankSum k b r := by
      intro r
      have h1 := smithRank_of_SmithRel F k hAB r
      rwa [smithRank_diagonal F k a r, smithRank_diagonal F k b r] at h1
    have hcount := countLt_eq_of_rankSum_eq k ha hb hrank
    have hab : a = b := eq_of_sorted_of_countLt_eq hsa hsb hcount
    intro i
    exact congrFun hab i

end MunnSmith
end Zpd
