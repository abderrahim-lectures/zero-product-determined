import Research.Zpd.MunnBScalarForm

open Research.Zpd

/-!
# Structural reductions: left-right equivalence, hyperbolic amplification,
# invertible sandwich matrices and single-entry matrices (Block B)

This file proves the following items of `papers/zpd-munn-algebras.tex`:

* `prop:lr-equivalence`: `X ↦ V X U` is an `F`-algebra isomorphism
  `M(B, U P V) ≅ M(B, P)`, and zpd/zpb are orbit invariants.
* `thm:amplification-invertible`: `M_n(B) = M(B, I_n)` is zpd/zpb for
  `n ≥ 2`; an invertible sandwich matrix gives the matrix algebra up to
  isomorphism; a sandwich matrix left-right equivalent to `diag(I_r, 0)`
  with `r ≥ 2` is zpd.
* `thm:single-entry`: for `P = p E_{j₀ k₀}`, zpd is equivalent to
  `ker m_p = Z₂(m_p)`, where `m_p(a,b) = a p b`; for a matrix unit
  `P = E_{j₀ k₀}` zpd/zpb of `M(B,P)` is equivalent to zpd/zpb of `B`.
-/

open scoped TensorProduct
open LinearMap
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd
namespace MunnB

section MunnStructural

variable {F : Type*} [Field F]
variable {B : Type*} [Ring B] [Algebra F B]
variable {n : ℕ}

/-! ## `prop:lr-equivalence` -/

/-- Left-right multiplication `X ↦ V X U` by invertible matrices, as a
linear equivalence of `M_n(B)`. -/
def lrLinearEquiv (U V : GL (Fin n) B) : Mat B n ≃ₗ[F] Mat B n where
  toFun X := (V : Mat B n) * X * (U : Mat B n)
  invFun Z := ((V⁻¹ : GL (Fin n) B) : Mat B n) * Z * ((U⁻¹ : GL (Fin n) B) : Mat B n)
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv X := by
    change ((V⁻¹ : GL (Fin n) B) : Mat B n) *
        (((V : GL (Fin n) B) : Mat B n) * X * ((U : GL (Fin n) B) : Mat B n)) *
        ((U⁻¹ : GL (Fin n) B) : Mat B n) = X
    have hV : (((V⁻¹ : GL (Fin n) B) : Mat B n) * (V : Mat B n)) = 1 :=
      Units.inv_mul V
    have hU : ((U : Mat B n) * ((U⁻¹ : GL (Fin n) B) : Mat B n)) = 1 :=
      Units.mul_inv U
    calc ((V⁻¹ : GL (Fin n) B) : Mat B n) *
          (((V : GL (Fin n) B) : Mat B n) * X * ((U : GL (Fin n) B) : Mat B n)) *
          ((U⁻¹ : GL (Fin n) B) : Mat B n)
        = ((((V⁻¹ : GL (Fin n) B) : Mat B n) * (V : Mat B n)) * X) *
            ((U : Mat B n) * ((U⁻¹ : GL (Fin n) B) : Mat B n)) := by
              simp only [Matrix.mul_assoc]
      _ = (1 * X) * 1 := by rw [hV, hU]
      _ = X := by simp only [Matrix.one_mul, Matrix.mul_one]
  right_inv Z := by
    change ((V : GL (Fin n) B) : Mat B n) *
        ((((V⁻¹ : GL (Fin n) B) : Mat B n) * Z * ((U⁻¹ : GL (Fin n) B) : Mat B n))) *
        (U : Mat B n) = Z
    have hV : ((V : Mat B n) * ((V⁻¹ : GL (Fin n) B) : Mat B n)) = 1 :=
      Units.mul_inv V
    have hU : (((U⁻¹ : GL (Fin n) B) : Mat B n) * (U : Mat B n)) = 1 :=
      Units.inv_mul U
    calc ((V : GL (Fin n) B) : Mat B n) *
          ((((V⁻¹ : GL (Fin n) B) : Mat B n) * Z * ((U⁻¹ : GL (Fin n) B) : Mat B n))) *
          (U : Mat B n)
        = (((V : Mat B n) * ((V⁻¹ : GL (Fin n) B) : Mat B n)) * Z) *
            (((U⁻¹ : GL (Fin n) B) : Mat B n) * (U : Mat B n)) := by
              simp only [Matrix.mul_assoc]
      _ = (1 * Z) * 1 := by rw [hV, hU]
      _ = Z := by simp only [Matrix.one_mul, Matrix.mul_one]

/-- Evaluation of `lrLinearEquiv`. -/
@[simp]
lemma lrLinearEquiv_apply (U V : GL (Fin n) B) (X : Mat B n) :
    lrLinearEquiv (F := F) U V X = (V : Mat B n) * X * (U : Mat B n) := rfl

/-- Intertwining identity for `lrLinearEquiv`: `Φ` is multiplicative from
`M(B,U P V)` to `M(B,P)`. -/
lemma lr_munnBilin (U V : GL (Fin n) B) (P : Mat B n) (X Y : Mat B n) :
    munnBilin (F := F) P (lrLinearEquiv (F := F) U V X) (lrLinearEquiv (F := F) U V Y) =
      lrLinearEquiv (F := F) U V (munnBilin (F := F) (((U : Mat B n) * P) * (V : Mat B n)) X Y) := by
  simp only [lrLinearEquiv_apply, munnBilin_apply, Matrix.mul_assoc]

/-- `prop:lr-equivalence`: zero product determination is invariant under
left-right multiplication of the sandwich matrix. -/
theorem lr_equivalence_zpd (U V : GL (Fin n) B) (P : Mat B n) :
    IsZPDBilin (munnBilin (F := F) P) ↔
      IsZPDBilin (munnBilin (F := F) (((U : Mat B n) * P) * (V : Mat B n))) := by
  have h := isZPDBilin_congr_equiv (lrLinearEquiv (F := F) U V) (lrLinearEquiv (F := F) U V)
    (munnBilin (F := F) (((U : Mat B n) * P) * (V : Mat B n)))
    (munnBilin (F := F) P) (lr_munnBilin U V P)
  exact h.symm

/-- `prop:lr-equivalence`: zero-product balancedness is invariant under
left-right multiplication of the sandwich matrix. -/
theorem lr_equivalence_zpb (U V : GL (Fin n) B) (P : Mat B n) :
    IsZPBBilin (munnBilin (F := F) P) ↔
      IsZPBBilin (munnBilin (F := F) (((U : Mat B n) * P) * (V : Mat B n))) := by
  have h := isZPBBilin_congr_equiv (lrLinearEquiv (F := F) U V)
    (munnBilin (F := F) (((U : Mat B n) * P) * (V : Mat B n)))
    (munnBilin (F := F) P) (lr_munnBilin U V P)
  exact h.symm

/-- `M(B,P)` is isomorphic to `M(B,U P V)` through `Φ(X) = V X U`.  This is
the isomorphism statement of `prop:lr-equivalence`. -/
theorem lr_equivalence_iso (U V : GL (Fin n) B) (P : Mat B n) :
    ∃ Φ : Mat B n ≃ₗ[F] Mat B n,
      (∀ X, Φ X = (V : Mat B n) * X * (U : Mat B n)) ∧
      (∀ X Y, Φ (munnBilin (F := F) (((U : Mat B n) * P) * (V : Mat B n)) X Y) =
        munnBilin (F := F) P (Φ X) (Φ Y)) := by
  refine ⟨lrLinearEquiv (F := F) U V, fun X => rfl, ?_⟩
  intro X Y
  exact (lr_munnBilin U V P X Y).symm

/-! ## `thm:amplification-invertible` -/

/-- The reduced sandwich map of the identity matrix is the hyperbolic map
`q_n`. -/
lemma FPBilin_one_eq_qBilin :
    FPBilin (F := F) (B := B) (1 : Mat B n) = qBilin (F := F) (B := B) n := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [FPBilin_apply, qBilin_apply, Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · simp only [ite_true, mul_one]
  · intro k _ hkj
    have hjk : ¬ j = k := fun h => hkj h.symm
    simp only [hjk, ite_false, mul_zero, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- `thm:amplification-invertible` (i): the usual matrix algebra `M_n(B)` is
zero product determined for `n ≥ 2`. -/
theorem matrix_algebra_zpd (hn : 2 ≤ n) :
    IsZPDBilin (munnBilin (F := F) (1 : Mat B n)) := by
  have hFP : IsZPDBilin (FPBilin (F := F) (B := B) (1 : Mat B n)) := by
    rw [FPBilin_one_eq_qBilin]
    exact isZPDBilin_qBilin hn
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hn
  exact (isZPDBilin_munn_iff (F := F) (1 : Mat B n) hnpos).mpr hFP

/-- `thm:amplification-invertible` (i): zero-product balancedness of the
matrix algebra `M_n(B)` for `n ≥ 2`. -/
theorem matrix_algebra_zpb (hn : 2 ≤ n) :
    IsZPBBilin (munnBilin (F := F) (1 : Mat B n)) :=
  zpb_of_zpd (munnBilin_assoc _) (matrix_algebra_zpd hn)

/-- Left multiplication by an invertible matrix, as a linear equivalence of
`M_n(B)`. -/
noncomputable def mulLeftLinearEquiv (P : Mat B n) (hP : IsUnit P) : Mat B n ≃ₗ[F] Mat B n where
  toFun X := P * X
  invFun X := ((hP.unit⁻¹ : GL (Fin n) B) : Mat B n) * X
  map_add' X Y := by simp only [Matrix.mul_add]
  map_smul' c X := by simp only [Matrix.mul_smul, RingHom.id_apply]
  left_inv X := by
    change ((hP.unit⁻¹ : GL (Fin n) B) : Mat B n) * (P * X) = X
    have hmul : (((hP.unit⁻¹ : GL (Fin n) B) : Mat B n) * (hP.unit : Mat B n)) = 1 :=
      Units.inv_mul hP.unit
    have hPinv : (((hP.unit⁻¹ : GL (Fin n) B) : Mat B n) * P) = 1 := by
      rw [hP.unit_spec] at hmul
      exact hmul
    rw [← Matrix.mul_assoc, hPinv, Matrix.one_mul]
  right_inv X := by
    change P * (((hP.unit⁻¹ : GL (Fin n) B) : Mat B n) * X) = X
    have hmul : ((hP.unit : Mat B n) * ((hP.unit⁻¹ : GL (Fin n) B) : Mat B n)) = 1 :=
      Units.mul_inv hP.unit
    have hPinv : (P * ((hP.unit⁻¹ : GL (Fin n) B) : Mat B n)) = 1 := by
      rw [hP.unit_spec] at hmul
      exact hmul
    rw [← Matrix.mul_assoc, hPinv, Matrix.one_mul]

/-- Evaluation of `mulLeftLinearEquiv`. -/
@[simp]
lemma mulLeftLinearEquiv_apply (P : Mat B n) (hP : IsUnit P) (X : Mat B n) :
    mulLeftLinearEquiv (F := F) P hP X = P * X := rfl

/-- `thm:amplification-invertible` (ii): an invertible sandwich matrix gives
zero product determination. -/
theorem invertible_sandwich_zpd (hn : 2 ≤ n) (P : Mat B n) (hP : IsUnit P) :
    IsZPDBilin (munnBilin (F := F) P) := by
  have hrel : ∀ X Y : Mat B n,
      munnBilin (F := F) (1 : Mat B n) (mulLeftLinearEquiv (F := F) P hP X)
          (mulLeftLinearEquiv (F := F) P hP Y) =
        mulLeftLinearEquiv (F := F) P hP (munnBilin (F := F) P X Y) := by
    intro X Y
    simp only [mulLeftLinearEquiv_apply, munnBilin_apply, Matrix.one_mul,
      Matrix.mul_assoc]
  have h := isZPDBilin_congr_equiv (mulLeftLinearEquiv (F := F) P hP)
    (mulLeftLinearEquiv (F := F) P hP) (munnBilin (F := F) P)
    (munnBilin (F := F) (1 : Mat B n)) hrel
  exact h.mpr (matrix_algebra_zpd hn)

/-- `thm:amplification-invertible` (ii): zero-product balancedness for an
invertible sandwich matrix. -/
theorem invertible_sandwich_zpb (hn : 2 ≤ n) (P : Mat B n) (hP : IsUnit P) :
    IsZPBBilin (munnBilin (F := F) P) :=
  zpb_of_zpd (munnBilin_assoc _) (invertible_sandwich_zpd hn P hP)

/-- The diagonal matrix `diag(I_r, 0)` of size `n`, with `r` ones on the
diagonal. -/
def diagI (r n : ℕ) : Mat B n :=
  Matrix.diagonal (fun j : Fin n => if (j : ℕ) < r then (1 : B) else 0)

/-- Projection onto the first `r` coordinates of `B^n`. -/
def firstProj (r : ℕ) (hr : r ≤ n) : (Fin n → B) →ₗ[F] (Fin r → B) where
  toFun x := fun i => x ⟨i.1, lt_of_lt_of_le i.2 hr⟩
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]

/-- Zero extension from the first `r` coordinates to `B^n`. -/
def firstIncl (r : ℕ) (_hr : r ≤ n) : (Fin r → B) →ₗ[F] (Fin n → B) where
  toFun z := fun j => if h : (j : ℕ) < r then z ⟨j.1, h⟩ else 0
  map_add' z w := by
    funext j
    by_cases hj : (j : ℕ) < r <;>
      simp only [Pi.add_apply, hj, dite_true, dite_false, add_zero, zero_add]
  map_smul' c z := by
    funext j
    by_cases hj : (j : ℕ) < r <;>
      simp only [Pi.smul_apply, hj, dite_true, dite_false, smul_zero,
        RingHom.id_apply]

/-- `firstIncl` is a section of `firstProj`. -/
lemma firstProj_firstIncl (r : ℕ) (hr : r ≤ n) (z : Fin r → B) :
    firstProj (F := F) (n := n) r hr (firstIncl (F := F) (n := n) r hr z) = z := by
  funext i
  simp only [firstProj, firstIncl, LinearMap.coe_mk, AddHom.coe_mk]
  have hi : ((⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin n) : ℕ) < r := i.2
  rw [dite_eq_left hi]

/-- The reduced sandwich map of `diag(I_r, 0)` is the hyperbolic form on the
first `r` coordinates. -/
lemma FPBilin_diagI (r : ℕ) (hr : r ≤ n) (x y : Fin n → B) :
    FPBilin (F := F) (diagI (B := B) r n) x y =
      qBilin (F := F) (B := B) r (firstProj (F := F) (n := n) r hr x)
        (firstProj (F := F) (n := n) r hr y) := by
  rw [FPBilin_apply, qBilin_apply]
  -- Evaluate the inner sum over the second index of the diagonal matrix.
  have hinner : ∀ j : Fin n,
      (∑ k : Fin n, x j * diagI (B := B) r n j k * y k) =
        if (j : ℕ) < r then x j * y j else 0 := by
    intro j
    rw [Finset.sum_eq_single j]
    · simp only [diagI, Matrix.diagonal_apply_eq]
      split_ifs <;> simp only [mul_one, mul_zero, zero_mul]
    · intro k _ hkj
      have hjk : j ≠ k := fun h => hkj h.symm
      simp only [diagI, Matrix.diagonal_apply_ne _ hjk, mul_zero, zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  simp only [hinner]
  -- Identify the sum over `Fin n` below `r` with a sum over `Fin r`.
  let incl : Fin r → Fin n := fun i => ⟨i.1, lt_of_lt_of_le i.2 hr⟩
  have hincl_inj : Function.Injective incl := by
    intro a b h
    apply Fin.ext
    exact congrArg (fun z : Fin n => z.val) h
  have hsum : (∑ j : Fin n, if (j : ℕ) < r then x j * y j else 0) =
      ∑ i : Fin r, x (incl i) * y (incl i) := by
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun i _ => incl i)
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact i.2
    · intro i _ j _ h
      exact hincl_inj h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      rfl
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- `thm:amplification-invertible` (iii): a sandwich matrix left-right
equivalent to `diag(I_r, 0)` with `r ≥ 2` is zero product determined. -/
theorem diag_sandwich_zpd (r : ℕ) (hr2 : 2 ≤ r) (hr : r ≤ n)
    (P : Mat B n) (U V : GL (Fin n) B)
    (hP : (U : Mat B n) * P * (V : Mat B n) = diagI (B := B) r n) :
    IsZPDBilin (munnBilin (F := F) P) := by
  -- By left-right invariance it suffices to treat `diag(I_r, 0)`.
  have hnpos : 0 < n := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_two hr2) hr
  have hFP : IsZPDBilin (FPBilin (F := F) (B := B) (diagI (B := B) r n)) := by
    refine (isZPDBilin_comp_of_sections
      (V := Fin n → B) (X := Fin r → B) (C := B)
      (firstProj (F := F) (n := n) r hr) (firstProj (F := F) (n := n) r hr)
      (firstIncl (F := F) (n := n) r hr) (firstIncl (F := F) (n := n) r hr)
      (fun z => firstProj_firstIncl r hr z) (fun z => firstProj_firstIncl r hr z)
      (FPBilin (F := F) (B := B) (diagI (B := B) r n))
      (qBilin (F := F) (B := B) r) (fun x y => FPBilin_diagI r hr x y)).mpr
      (isZPDBilin_qBilin hr2)
  have hM : IsZPDBilin (munnBilin (F := F) (diagI (B := B) r n)) :=
    (isZPDBilin_munn_iff (F := F) (diagI (B := B) r n) hnpos).mpr hFP
  have hM' : IsZPDBilin (munnBilin (F := F) (((U : Mat B n) * P) * (V : Mat B n))) := by
    rwa [hP]
  exact (lr_equivalence_zpd U V P).mpr hM'

end MunnStructural

end MunnB
end Zpd
