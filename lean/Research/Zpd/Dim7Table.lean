import Research.Zpd.Dim7Alg

/-!
# Finite table evaluation for `Alg7` models

Elementary lemmas turning products of standard basis vectors into structure
constants `A.n r c l`, and membership tests in the annihilators into finite
table checks.
-/

open scoped TensorProduct
open Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Zpd.Dim7

variable {K : Type*} [Field K]

/-- Left multiplication by a basis vector expressed through structure constants. -/
lemma mul_bvec_bvec_apply (A : Alg7 K) (r c l : Fin 7) :
    A.mul (bvec r) (bvec c) l = (A.n r c l : K) := by
  rw [Alg7.mul_apply]
  simp only [bvec, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Alg7.c]
  simp only [one_mul]

/-- `x * y` as a linear combination of `x * e_j`. -/
lemma mul_eq_sum_bvec_right (A : Alg7 K) (x y : V7 K) :
    A.mul x y = ∑ j : Fin 7, y j • A.mul x (bvec j) := by
  conv_lhs => rw [eq_sum_bvec y]
  change (A.mulBilin x) (∑ j : Fin 7, y j • bvec j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  rfl

/-- `x * y` as a linear combination of `e_i * y`. -/
lemma mul_eq_sum_bvec_left (A : Alg7 K) (x y : V7 K) :
    A.mul x y = ∑ i : Fin 7, x i • A.mul (bvec i) y := by
  conv_lhs => rw [eq_sum_bvec x]
  change (A.mulBilin (∑ i : Fin 7, x i • bvec i)) y = _
  rw [map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Alg7.mul]

/-- Membership in `Ann_l(A)` is tested on basis vectors on the right. -/
lemma mem_AnnL_iff_bvec (A : Alg7 K) (x : V7 K) :
    x ∈ AnnL A ↔ ∀ j : Fin 7, A.mul x (bvec j) = 0 := by
  constructor
  · intro hx j
    exact (mem_AnnL.mp hx) (bvec j)
  · intro h
    rw [mem_AnnL]
    intro y
    rw [mul_eq_sum_bvec_right]
    apply Finset.sum_eq_zero
    intro j _
    rw [h j, smul_zero]

/-- Membership in `Ann_r(A)` is tested on basis vectors on the left. -/
lemma mem_AnnR_iff_bvec (A : Alg7 K) (x : V7 K) :
    x ∈ AnnR A ↔ ∀ i : Fin 7, A.mul (bvec i) x = 0 := by
  constructor
  · intro hx i
    exact (mem_AnnR.mp hx) (bvec i)
  · intro h
    rw [mem_AnnR]
    intro y
    rw [mul_eq_sum_bvec_left]
    apply Finset.sum_eq_zero
    intro i _
    rw [h i, smul_zero]

/-- A basis vector whose row of structure constants vanishes lies in `Ann_l`. -/
lemma bvec_mem_AnnL_of_row_zero (A : Alg7 K) (r : Fin 7)
    (h : ∀ j l : Fin 7, A.n r j l = 0) : bvec r ∈ AnnL A := by
  rw [mem_AnnL_iff_bvec]
  intro j
  ext l
  rw [mul_bvec_bvec_apply, h j l]
  simp only [Nat.cast_zero, Pi.zero_apply]

/-- A basis vector whose column of structure constants vanishes lies in `Ann_r`. -/
lemma bvec_mem_AnnR_of_col_zero (A : Alg7 K) (r : Fin 7)
    (h : ∀ i l : Fin 7, A.n i r l = 0) : bvec r ∈ AnnR A := by
  rw [mem_AnnR_iff_bvec]
  intro i
  ext l
  rw [mul_bvec_bvec_apply, h i l]
  simp only [Nat.cast_zero, Pi.zero_apply]

/-! ## Linear equivalences induced by permutations of the standard basis -/

/-- The linear equivalence `K⁷ ≃ K⁷` sending `bvec j` to `bvec (f j)`, with inverse
given by `g`. -/
noncomputable def permLinEquiv (f g : Fin 7 → Fin 7)
    (hfg : ∀ i, g (f i) = i) (hgf : ∀ i, f (g i) = i) :
    V7 K ≃ₗ[K] V7 K where
  toFun x := fun i => x (g i)
  invFun y := fun i => y (f i)
  left_inv x := by
    funext i
    simp only
    rw [hfg i]
  right_inv y := by
    funext i
    simp only
    rw [hgf i]
  map_add' x y := by funext i; rfl
  map_smul' c x := by funext i; rfl

lemma permLinEquiv_apply (f g : Fin 7 → Fin 7)
    (hfg : ∀ i, g (f i) = i) (hgf : ∀ i, f (g i) = i) (x : V7 K) (i : Fin 7) :
    permLinEquiv (K := K) f g hfg hgf x i = x (g i) := rfl

lemma permLinEquiv_bvec (f g : Fin 7 → Fin 7)
    (hfg : ∀ i, g (f i) = i) (hgf : ∀ i, f (g i) = i) (j : Fin 7) :
    permLinEquiv (K := K) f g hfg hgf (bvec j) = bvec (f j) := by
  ext i
  rw [permLinEquiv_apply]
  simp only [bvec, Pi.single_apply]
  have hiff : (g i = j) ↔ (i = f j) := by
    constructor
    · intro h
      rw [← hgf i, h]
    · intro h
      rw [h, hfg j]
  by_cases hi : i = f j
  · have hg : g i = j := hiff.mpr hi
    rw [if_pos hg, if_pos hi]
  · have hg : g i ≠ j := fun h => hi (hiff.mp h)
    rw [if_neg hg, if_neg hi]

end Zpd.Dim7
