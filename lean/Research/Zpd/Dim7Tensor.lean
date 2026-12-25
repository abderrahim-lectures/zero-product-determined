import Research.Zpd.Dim7Invariants

/-!
# Tensor square of `K⁷` and `7 × 7` matrices

The paper identifies `A ⊗_K A` with `M₇(K)` in chosen bases, and tensor rank
with matrix rank.  This module fixes the canonical identification
`matTensorEquiv : (Fin 7 → K) ⊗[K] (Fin 7 → K) ≃ₗ[K] Matrix (Fin 7) (Fin 7) K`
sending `a ⊗ b` to the outer product `fun i j => a i * b j`, proves that
`TensorProduct.congr e e` induces `M ↦ E * M * Eᵀ`, and deduces that matrix
rank is preserved under algebra isomorphisms.
-/

open scoped TensorProduct
open Matrix

namespace Zpd.Dim7

variable {K : Type*} [Field K]

/-- `7 × 7` matrices over `K`. -/
abbrev Mat7 (K : Type*) := Matrix (Fin 7) (Fin 7) K

/-- Expansion of a vector in the standard basis. -/
lemma eq_sum_bvec (x : V7 K) : x = ∑ i : Fin 7, x i • bvec i := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, bvec, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, smul_eq_mul, ↓reduceIte, mul_one]
  · intro i _ hij
    have hji : j ≠ i := Ne.symm hij
    simp [hji]
  · intro hj
    simp at hj

/-- The canonical linear equivalence `K⁷ ⊗ K⁷ ≃ M₇(K)` sending `a ⊗ b` to
the outer product matrix `(i,j) ↦ a i * b j`. -/
noncomputable def matTensorEquiv :
    (V7 K ⊗[K] V7 K) ≃ₗ[K] Mat7 K :=
  (TensorProduct.piScalarRight K K (V7 K) (Fin 7)).trans
    ((Matrix.ofLinearEquiv (R := K) (m := Fin 7) (n := Fin 7) (α := K)).trans
      (Matrix.transposeLinearEquiv (Fin 7) (Fin 7) K K))

/-- `matTensorEquiv` sends a pure tensor to the outer product matrix. -/
@[simp]
lemma matTensorEquiv_tmul (a b : V7 K) :
    matTensorEquiv (K := K) (a ⊗ₜ[K] b) =
      Matrix.of (fun i j : Fin 7 => a i * b j) := by
  ext i j
  change ((TensorProduct.piScalarRight K K (V7 K) (Fin 7)).trans
      ((Matrix.ofLinearEquiv (R := K) (m := Fin 7) (n := Fin 7) (α := K)).trans
        (Matrix.transposeLinearEquiv (Fin 7) (Fin 7) K K))) (a ⊗ₜ[K] b) i j = a i * b j
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  change (Matrix.of (fun k : Fin 7 => (b k) • a))ᵀ i j = a i * b j
  rw [Matrix.transpose_apply]
  simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The inverse image of a matrix unit is a pure tensor of basis vectors. -/
lemma matTensorEquiv_symm_single (i j : Fin 7) (a : K) :
    (matTensorEquiv (K := K)).symm (Matrix.single i j a) =
      a • (bvec i ⊗ₜ[K] bvec j) := by
  apply (matTensorEquiv (K := K)).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, matTensorEquiv_tmul]
  ext p q
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, bvec, Pi.single_apply,
    Matrix.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hp : p = i
  · subst hp
    by_cases hq : q = j
    · subst hq
      simp only [and_self, ↓reduceIte]
    · have hq' : j ≠ q := fun h => hq h.symm
      simp [hq, hq']
  · have hp' : i ≠ p := fun h => hp h.symm
    by_cases hq : q = j
    · subst hq
      simp [hp, hp']
    · have hq' : j ≠ q := fun h => hq h.symm
      simp [hp, hp', hq, hq']

/-- Every matrix is the sum of its matrix units. -/
lemma mat_eq_sum_single (M : Mat7 K) :
    M = ∑ i : Fin 7, ∑ j : Fin 7, M i j • Matrix.single i j (1 : K) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ext p q
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  by_cases hp : p = i <;> by_cases hq : q = j <;> simp [hp, hq]

/-- The matrix of a linear equivalence `e : K⁷ ≃ K⁷` in the standard basis:
column `i` is `e (bvec i)`. -/
noncomputable def linearEquivMatrix (e : V7 K ≃ₗ[K] V7 K) : Mat7 K :=
  Matrix.of (fun p i : Fin 7 => e (bvec i) p)

/-- Coordinates of `e a` in the standard basis via the matrix of `e`. -/
lemma e_apply_eq_sum (e : V7 K ≃ₗ[K] V7 K) (a : V7 K) (p : Fin 7) :
    e a p = ∑ i : Fin 7, linearEquivMatrix e p i * a i := by
  conv_lhs => rw [eq_sum_bvec a]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    linearEquivMatrix, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The matrix of `e` is invertible: its determinant is nonzero. -/
lemma linearEquivMatrix_det_ne_zero (e : V7 K ≃ₗ[K] V7 K) :
    (linearEquivMatrix e).det ≠ 0 := by
  let F : Mat7 K := Matrix.of (fun i q : Fin 7 =>
    ((e.symm (bvec q) : V7 K) i))
  have hEF : linearEquivMatrix e * F = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.one_apply, linearEquivMatrix, F, Matrix.of_apply]
    have h := e_apply_eq_sum e (e.symm (bvec q)) p
    rw [e.apply_symm_apply] at h
    calc ∑ i : Fin 7, e (bvec i) p * e.symm (bvec q) i
        = bvec q p := h.symm
      _ = if p = q then (1 : K) else 0 := by
          simp [bvec, Pi.single_apply]
  have hdet := congrArg Matrix.det hEF
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  intro hzero
  rw [hzero, zero_mul] at hdet
  exact zero_ne_one hdet

/-- Conjugating by `e` on both tensor factors corresponds on matrices to
`M ↦ E * M * Eᵀ`, where `E` is the matrix of `e`. -/
lemma matTensorEquiv_congr (e : V7 K ≃ₗ[K] V7 K) (z : V7 K ⊗[K] V7 K) :
    matTensorEquiv (K := K) (TensorProduct.congr e e z) =
      linearEquivMatrix e * matTensorEquiv z * (linearEquivMatrix e)ᵀ := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
      rw [TensorProduct.congr_tmul, matTensorEquiv_tmul, matTensorEquiv_tmul]
      ext p q
      simp only [Matrix.of_apply]
      have hL : e a p * e b q =
          ∑ i : Fin 7, ∑ j : Fin 7,
            linearEquivMatrix e p i * a i * (linearEquivMatrix e q j * b j) := by
        rw [e_apply_eq_sum e a p, e_apply_eq_sum e b q, Finset.sum_mul_sum]
      have hR : (linearEquivMatrix e * Matrix.of (fun i j : Fin 7 => a i * b j) *
          (linearEquivMatrix e)ᵀ) p q =
          ∑ i : Fin 7, ∑ j : Fin 7,
            linearEquivMatrix e p i * a i * (linearEquivMatrix e q j * b j) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
        calc ∑ x : Fin 7,
              (∑ i : Fin 7, linearEquivMatrix e p i * (a i * b x)) *
                linearEquivMatrix e q x
            = ∑ x : Fin 7, ∑ i : Fin 7,
                (linearEquivMatrix e p i * (a i * b x)) * linearEquivMatrix e q x := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.sum_mul]
          _ = ∑ i : Fin 7, ∑ x : Fin 7,
                (linearEquivMatrix e p i * (a i * b x)) * linearEquivMatrix e q x := by
              rw [Finset.sum_comm]
          _ = ∑ i : Fin 7, ∑ j : Fin 7,
                linearEquivMatrix e p i * a i * (linearEquivMatrix e q j * b j) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              ring
      rw [hL, hR]
  | add x y hx hy =>
      simp only [map_add, hx, hy, Matrix.mul_add, Matrix.add_mul]

/-- Matrix rank is preserved by an algebra isomorphism transported through
`matTensorEquiv`. -/
lemma matTensorEquiv_congr_rank (e : V7 K ≃ₗ[K] V7 K) (M : Mat7 K) :
    Matrix.rank (matTensorEquiv (K := K)
        (TensorProduct.congr e e ((matTensorEquiv (K := K)).symm M))) =
      Matrix.rank M := by
  rw [matTensorEquiv_congr, LinearEquiv.apply_symm_apply]
  have hE : (linearEquivMatrix e).det ≠ 0 := linearEquivMatrix_det_ne_zero e
  have hEt : ((linearEquivMatrix e)ᵀ).det ≠ 0 := by
    simpa [Matrix.det_transpose] using hE
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero (linearEquivMatrix e)ᵀ
    (linearEquivMatrix e * M) hEt]
  exact Matrix.rank_mul_eq_right_of_det_ne_zero (linearEquivMatrix e) M hE


/-- Two-sided conjugation by linear equivalences `e` (first factor) and `f`
(second factor) corresponds on matrices to `M ↦ E * M * Fᵀ`. -/
lemma matTensorEquiv_congr2 (e f : V7 K ≃ₗ[K] V7 K) (z : V7 K ⊗[K] V7 K) :
    matTensorEquiv (K := K) (TensorProduct.congr e f z) =
      linearEquivMatrix e * matTensorEquiv z * (linearEquivMatrix f)ᵀ := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
      rw [TensorProduct.congr_tmul, matTensorEquiv_tmul, matTensorEquiv_tmul]
      ext p q
      simp only [Matrix.of_apply]
      have hL : e a p * f b q =
          ∑ i : Fin 7, ∑ j : Fin 7,
            linearEquivMatrix e p i * a i * (linearEquivMatrix f q j * b j) := by
        rw [e_apply_eq_sum e a p, e_apply_eq_sum f b q, Finset.sum_mul_sum]
      have hR : (linearEquivMatrix e * Matrix.of (fun i j : Fin 7 => a i * b j) *
          (linearEquivMatrix f)ᵀ) p q =
          ∑ i : Fin 7, ∑ j : Fin 7,
            linearEquivMatrix e p i * a i * (linearEquivMatrix f q j * b j) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
        calc ∑ x : Fin 7,
              (∑ i : Fin 7, linearEquivMatrix e p i * (a i * b x)) *
                linearEquivMatrix f q x
            = ∑ x : Fin 7, ∑ i : Fin 7,
                (linearEquivMatrix e p i * (a i * b x)) * linearEquivMatrix f q x := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.sum_mul]
          _ = ∑ i : Fin 7, ∑ x : Fin 7,
                (linearEquivMatrix e p i * (a i * b x)) * linearEquivMatrix f q x := by
              rw [Finset.sum_comm]
          _ = ∑ i : Fin 7, ∑ j : Fin 7,
                linearEquivMatrix e p i * a i * (linearEquivMatrix f q j * b j) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              ring
      rw [hL, hR]
  | add x y hx hy =>
      simp only [map_add, hx, hy, Matrix.mul_add, Matrix.add_mul]

/-- Matrix rank is preserved under the mixed-basis tensor equivalence induced
by two linear equivalences. -/
lemma matTensorEquiv_congr2_rank (e f : V7 K ≃ₗ[K] V7 K) (M : Mat7 K) :
    Matrix.rank (matTensorEquiv (K := K)
        (TensorProduct.congr e f ((matTensorEquiv (K := K)).symm M))) =
      Matrix.rank M := by
  rw [matTensorEquiv_congr2, LinearEquiv.apply_symm_apply]
  have hE : (linearEquivMatrix e).det ≠ 0 := linearEquivMatrix_det_ne_zero e
  have hF : (linearEquivMatrix f).det ≠ 0 := linearEquivMatrix_det_ne_zero f
  have hFt : ((linearEquivMatrix f)ᵀ).det ≠ 0 := by
    simpa [Matrix.det_transpose] using hF
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero (linearEquivMatrix f)ᵀ
    (linearEquivMatrix e * M) hFt]
  exact Matrix.rank_mul_eq_right_of_det_ne_zero (linearEquivMatrix e) M hE

end Zpd.Dim7
