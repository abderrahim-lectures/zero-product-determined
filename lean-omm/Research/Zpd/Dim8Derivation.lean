import Research.Zpd.Foundation

/-!
# A non-2-zpd matrix model from a nonzero derivation

For a field extension `D/F` with an `F`-linear derivation `d : D → D` and a
linear functional `λ : D → F` nonzero somewhere on `im d`, the algebra
`M₂(D)` is not two-sided zero-product determined over `F`.  The separating
bilinear functional is `(X,Y) ↦ λ(Tr(d(X) Y))`.

This covers the purely inseparable quadratic model `Q_D = M₂(D)` once the
usual derivation `∂(a+bα) = b` is supplied.
-/

open Matrix LinearMap

set_option linter.unusedSectionVars false

namespace Zpd.Models

variable {F D : Type*} [Field F] [Field D] [Algebra F D]

/-- Entrywise derivation on `M₂(D)` induced by `d : D →ₗ[F] D`. -/
noncomputable def matDeriv (d : D →ₗ[F] D) :
    Matrix (Fin 2) (Fin 2) D →ₗ[F] Matrix (Fin 2) (Fin 2) D where
  toFun X := Matrix.of fun i j => d (X i j)
  map_add' := by
    intro X Y
    ext i j
    simp [Matrix.add_apply]
  map_smul' := by
    intro c X
    ext i j
    simp [Matrix.smul_apply]

@[simp] lemma matDeriv_apply (d : D →ₗ[F] D) (X : Matrix (Fin 2) (Fin 2) D)
    (i j : Fin 2) : matDeriv d X i j = d (X i j) := rfl

lemma matDeriv_mul (d : D →ₗ[F] D)
    (hd : ∀ x y : D, d (x * y) = d x * y + x * d y)
    (X Y : Matrix (Fin 2) (Fin 2) D) :
    matDeriv d (X * Y) = matDeriv d X * Y + X * matDeriv d Y := by
  ext i j
  simp only [matDeriv_apply, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two,
    map_add, hd]
  ring

/-- `d(1)=0` for any derivation over a field. -/
lemma deriv_one_eq_zero (d : D →ₗ[F] D)
    (hd : ∀ x y : D, d (x * y) = d x * y + x * d y) : d 1 = 0 := by
  have h := hd 1 1
  simp only [one_mul, mul_one] at h
  -- d 1 = d 1 + d 1 implies d 1 = 0
  exact (add_left_cancel (a := d 1) (by simpa [two_mul] using h.symm)).symm

/-- Rank-one matrix identity for `2 × 2` matrices over any field:
if `det A = 0`, then `A Y A = Tr(A Y) • A`. -/
lemma det_zero_mul_self (A Y : Matrix (Fin 2) (Fin 2) D) (hdet : A.det = 0) :
    A * Y * A = (Matrix.trace (A * Y)) • A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] at hdet ⊢
  · linear_combination -Y 1 1 * hdet
  · linear_combination Y 0 1 * hdet
  · linear_combination Y 1 0 * hdet
  · linear_combination -Y 0 0 * hdet

/-- Cyclicity of the `2 × 2` matrix trace. -/
lemma trace_mul_comm_fin2 (A B : Matrix (Fin 2) (Fin 2) D) :
    Matrix.trace (A * B) = Matrix.trace (B * A) := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- If `Y X = 0`, then `Tr(d(X) Y) = 0` for the entrywise derivation. -/
lemma trace_matDeriv_mul_eq_zero
    (d : D →ₗ[F] D)
    (hd : ∀ x y : D, d (x * y) = d x * y + x * d y)
    {X Y : Matrix (Fin 2) (Fin 2) D}
    (hXY : X * Y = 0) (hYX : Y * X = 0) :
    Matrix.trace (matDeriv d X * Y) = 0 := by
  by_cases hY0 : Y = 0
  · simp [hY0]
  by_cases hdet : Y.det = 0
  · have hdmul := matDeriv_mul d hd Y X
    have hdiff : matDeriv d (Y * X) = 0 := by rw [hYX]; simp
    have heq : matDeriv d Y * X + Y * matDeriv d X = 0 := by
      simpa [hdmul] using hdiff
    have hmulY : (matDeriv d Y * X + Y * matDeriv d X) * Y = 0 := by
      rw [heq, zero_mul]
    have hYdXY : Y * matDeriv d X * Y = 0 := by
      simpa [Matrix.add_mul, Matrix.mul_assoc, hXY] using hmulY
    have hid := det_zero_mul_self Y (matDeriv d X) hdet
    have hscalar : (Matrix.trace (Y * matDeriv d X)) • Y = 0 := by
      rw [← hid, hYdXY]
    obtain ⟨i, j, hij⟩ : ∃ i j, Y i j ≠ 0 := by
      by_contra h
      push Not at h
      apply hY0
      ext i j
      exact h i j
    have hentry := congr_fun (congr_fun hscalar i) j
    have hmul : Matrix.trace (Y * matDeriv d X) * Y i j = 0 := by
      simpa [Matrix.smul_apply, smul_eq_mul] using hentry
    have htr : Matrix.trace (Y * matDeriv d X) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hij
    rw [trace_mul_comm_fin2]
    exact htr
  · have hdet_ne : Y.det ≠ 0 := hdet
    have hu : IsUnit Y.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hlinv : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y hu
    have hX : X = 0 := by
      have h := congrArg (fun M => Y⁻¹ * M) hYX
      rw [Matrix.mul_zero, ← Matrix.mul_assoc, hlinv, one_mul] at h
      exact h
    simp [hX]

/-- The separating bilinear form `(X,Y) ↦ λ(Tr(d(X) Y))`. -/
noncomputable def derivForm (d : D →ₗ[F] D) (lam : D →ₗ[F] F) :
    Matrix (Fin 2) (Fin 2) D →ₗ[F] Matrix (Fin 2) (Fin 2) D →ₗ[F] F :=
  LinearMap.mk₂ F
    (fun X Y => lam (Matrix.trace (matDeriv d X * Y)))
    (by
      intro X₁ X₂ Y
      simp [map_add, Matrix.add_mul, Matrix.trace_add])
    (by
      intro c X Y
      simp [map_smul])
    (by
      intro X Y₁ Y₂
      simp [map_add, Matrix.mul_add, Matrix.trace_add])
    (by
      intro c X Y
      simp [map_smul])

@[simp]
lemma derivForm_apply (d : D →ₗ[F] D) (lam : D →ₗ[F] F)
    (X Y : Matrix (Fin 2) (Fin 2) D) :
    derivForm d lam X Y = lam (Matrix.trace (matDeriv d X * Y)) := rfl

/-- `derivForm` vanishes on every two-sided zero-product pair. -/
lemma derivForm_eq_zero_of_twoSidedZero
    (d : D →ₗ[F] D)
    (hd : ∀ x y : D, d (x * y) = d x * y + x * d y)
    (lam : D →ₗ[F] F)
    {X Y : Matrix (Fin 2) (Fin 2) D}
    (hXY : X * Y = 0) (hYX : Y * X = 0) :
    derivForm d lam X Y = 0 := by
  rw [derivForm_apply, trace_matDeriv_mul_eq_zero d hd hXY hYX, map_zero]

/-- Existence of a nonzero derivation value prevents `M₂(D)` from being
two-sided zpd over `F`. -/
theorem matrix2_not_twoSidedZPD_of_derivation
    (d : D →ₗ[F] D)
    (hd : ∀ x y : D, d (x * y) = d x * y + x * d y)
    (lam : D →ₗ[F] F) (x : D) (hx : lam (d x) ≠ 0) :
    ¬ IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) := by
  intro h
  let E : Matrix (Fin 2) (Fin 2) D := Matrix.single 0 0 1
  let X : Matrix (Fin 2) (Fin 2) D := Matrix.single 0 0 x
  have hzeroCond : ∀ A B : Matrix (Fin 2) (Fin 2) D,
      A * B = 0 → B * A = 0 → derivForm d lam A B = 0 :=
    fun A B hAB hBA => derivForm_eq_zero_of_twoSidedZero d hd lam hAB hBA
  obtain ⟨τ₁, τ₂, hτ⟩ := h (derivForm d lam) hzeroCond
  have hprod : X * E = E * X := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  have hsame : τ₁ (X * E) + τ₂ (E * X) = τ₁ (E * X) + τ₂ (X * E) := by
    rw [hprod]
  have h1 : derivForm d lam X E = lam (d x) := by
    simp [derivForm_apply, matDeriv, X, E, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.trace, Matrix.single_apply]
  have h2 : derivForm d lam E X = 0 := by
    have hd1 := deriv_one_eq_zero d hd
    simp [derivForm_apply, matDeriv, X, E, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.trace, Matrix.single_apply, hd1]
  have hrep1 := hτ X E
  have hrep2 := hτ E X
  rw [h1] at hrep1
  rw [h2] at hrep2
  have hzero : lam (d x) = 0 := by
    calc lam (d x) = τ₁ (X * E) + τ₂ (E * X) := hrep1
      _ = τ₁ (E * X) + τ₂ (X * E) := hsame
      _ = 0 := hrep2.symm
  exact hx hzero

end Zpd.Models
