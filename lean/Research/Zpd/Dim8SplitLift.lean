import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Matrix.Basis

/-!
# Split Wedderburn--Malcev lifting for quotients `M₂(F) × F^ι`

We prove the split-quotient case of Theorem `thm:wedderburn-malcev` needed for
Proposition `prop:blocks` of `papers/zpd-dim8-nonsplit.tex`.

Let `A` be a unital `F`-algebra, `B = M₂(F) × (ι → F)`, and
`π : A →ₐ[F] B` a surjective algebra homomorphism whose kernel consists of
nilpotent elements. Then `π` admits an `F`-algebra section
`σ : B →ₐ[F] A`.

The proof lifts the complete orthogonal family of block idempotents of `B`
along the nil ideal `ker π` (Mathlib's `CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker`),
then lifts the two elementary matrix units `E₀₁`, `E₁₀` and corrects them using
inverses in the corner rings `e₀Ae₀` and `e₁Ae₁`.
-/

open scoped TensorProduct
open Matrix

set_option linter.unusedSectionVars false

namespace Zpd.Dim8Blocks

universe u v

variable {F : Type u} [Field F]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The split semisimple `F`-algebra `M₂(F) × (ι → F)`. -/
abbrev M2Prod (F : Type u) [Field F] (ι : Type v) :=
  Matrix (Fin 2) (Fin 2) F × (ι → F)

/-! ## Block idempotents of `M₂(F) × (ι → F)` -/

/-- Matrix unit `E_{ij}(1)` in the matrix factor of `M₂(F) × F^ι`. -/
def bE (i j : Fin 2) : M2Prod F ι := (Matrix.single i j (1 : F), 0)

/-- The `a`-th field idempotent in `M₂(F) × F^ι`. -/
def bQ (a : ι) : M2Prod F ι := (0, Pi.single a 1)

@[simp] lemma bE_mul_bE (i j k l : Fin 2) :
    bE (F := F) (ι := ι) i j * bE k l = if j = k then bE i l else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl]
    apply Prod.ext
    · ext m n
      simp only [bE, Prod.fst_mul, Prod.snd_mul, mul_zero, Prod.fst_zero]
      rw [Matrix.single_mul_single_same]
      simp only [mul_one]
    · funext c
      simp only [bE, Prod.snd_mul, mul_zero, Pi.zero_apply]
  · rw [ite_eq_right hjk]
    apply Prod.ext
    · ext m n
      simp only [bE, Prod.fst_mul, Prod.snd_mul, mul_zero, Prod.fst_zero,
        Prod.snd_zero]
      rw [Matrix.single_mul_single_of_ne (1 : F) i j k hjk 1]
    · funext c
      simp only [bE, Prod.snd_mul, mul_zero, Pi.zero_apply, Prod.snd_zero]

@[simp] lemma bQ_mul_bQ (a b : ι) :
    bQ (F := F) a * bQ b = if a = b then bQ a else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    apply Prod.ext
    · simp only [bQ, Prod.fst_mul, zero_mul, Prod.fst_zero]
    · funext c
      simp only [bQ, Prod.snd_mul, Pi.mul_apply, Pi.single_apply]
      by_cases hc : c = a <;> simp only [hc, ite_true, ite_false, one_mul, mul_zero, mul_one]
  · rw [ite_eq_right hab]
    apply Prod.ext
    · simp only [bQ, Prod.fst_mul, zero_mul, Prod.fst_zero, Prod.fst_zero]
    · funext c
      simp only [bQ, Prod.snd_mul, Pi.mul_apply, Pi.single_apply, Pi.zero_apply,
        Prod.snd_zero]
      by_cases hca : c = a
      · subst hca
        have hcb : c ≠ b := hab
        simp only [ite_true, hcb, ite_false, one_mul, mul_zero]
      · simp only [hca, ite_false, zero_mul]

@[simp] lemma bE_mul_bQ (i j : Fin 2) (a : ι) :
    bE (F := F) (ι := ι) i j * bQ a = 0 := by
  apply Prod.ext
  · simp only [bE, bQ, Prod.fst_mul, zero_mul, mul_zero, Prod.fst_zero]
  · funext c
    simp only [bE, bQ, Prod.snd_mul, Pi.mul_apply, Pi.single_apply, Pi.zero_apply,
      zero_mul, mul_zero, Prod.snd_zero]

@[simp] lemma bQ_mul_bE (a : ι) (i j : Fin 2) :
    bQ (F := F) (ι := ι) a * bE i j = 0 := by
  apply Prod.ext
  · simp only [bE, bQ, Prod.fst_mul, zero_mul, mul_zero, Prod.fst_zero]
  · funext c
    simp only [bE, bQ, Prod.snd_mul, Pi.mul_apply, Pi.single_apply, Pi.zero_apply,
      zero_mul, mul_zero, Prod.snd_zero]


/-! ## Ring-theoretic corner helpers -/

/-- A nilpotent idempotent is zero. -/
lemma eq_zero_of_isIdempotentElem_of_isNilpotent {A : Type u} [Ring A] {x : A}
    (hid : IsIdempotentElem x) (hn : IsNilpotent x) : x = 0 := by
  rcases hn with ⟨n, hn⟩
  cases n with
  | zero =>
    have h10 : (1 : A) = 0 := by simpa only [pow_zero] using hn
    calc x = x * 1 := (mul_one x).symm
      _ = x * 0 := by rw [h10]
      _ = 0 := mul_zero x
  | succ n =>
    have hpow : ∀ k : ℕ, x ^ (k + 1) = x := by
      intro k
      induction k with
      | zero => simp only [zero_add, pow_one]
      | succ k ih => rw [pow_succ, ih, hid.eq]
    rw [hpow n] at hn
    exact hn

/-- In the corner ring `eAe` of an idempotent `e`, an element `z = e + j` with
`j` nilpotent and `z` in the corner is a unit.  We extract an explicit inverse
`H` in the corner. -/
lemma exists_corner_inverse_of_add_nilpotent {A : Type u} [Ring A] {e z j : A}
    (he : IsIdempotentElem e)
    (hze : e * z = z) (hez : z * e = z)
    (hej : e * j = j) (hje : j * e = j)
    (hz : z = e + j) (hj : IsNilpotent j) :
    ∃ H : A, e * H = H ∧ H * e = H ∧ z * H = e ∧ H * z = e := by
  let C := he.Corner
  have hmem_e : e ∈ Subsemigroup.corner e :=
    ⟨e, by simp only [mul_assoc, he.eq]⟩
  have hj_corner : j ∈ Subsemigroup.corner e :=
    ⟨j, by change e * j * e = j; rw [hej, hje]⟩
  have hmem_z : z ∈ Subsemigroup.corner e :=
    ⟨z, by change e * z * e = z; rw [hze, hez]⟩
  let eC : C := ⟨e, hmem_e⟩
  let jC : C := ⟨j, hj_corner⟩
  let zC : C := ⟨z, hmem_z⟩
  have hpowC : ∀ m : ℕ, (jC ^ (m + 1)).1 = j ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp only [zero_add, pow_one]; rfl
    | succ m ih =>
      rw [pow_succ (jC) (m + 1), pow_succ j (m + 1)]
      change (jC ^ (m + 1)).1 * j = j ^ (m + 1) * j
      rw [ih]
  have hnil : IsNilpotent jC := by
    rcases hj with ⟨n, hn⟩
    by_cases h0 : n = 0
    · subst n
      have h10 : (1 : A) = 0 := by simpa only [pow_zero] using hn
      have hj0 : j = 0 := by
        calc j = j * 1 := (mul_one j).symm
          _ = j * 0 := by rw [h10]
          _ = 0 := mul_zero j
      refine ⟨1, ?_⟩
      apply Subtype.ext
      rw [pow_one]
      change j = 0
      exact hj0
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hm] at hn
      refine ⟨m + 1, ?_⟩
      apply Subtype.ext
      rw [hpowC m]
      exact hn
  have hzC : zC = (1 : C) + jC := by
    apply Subtype.ext
    change z = e + j
    exact hz
  have hunit : IsUnit zC := by
    rw [hzC]
    exact IsNilpotent.isUnit_one_add hnil
  obtain ⟨u, hu⟩ := hunit.exists_left_inv
  have humem : u.1 ∈ Subsemigroup.corner e := u.2
  have h1 : e * u.1 = u.1 ∧ u.1 * e = u.1 :=
    (Subsemigroup.mem_corner_iff he).mp humem
  have hright : zC * u = 1 := by
    obtain ⟨v, hv⟩ := hunit.exists_right_inv
    have huv : u = v := by
      calc u = u * (zC * v) := by rw [hv, mul_one]
        _ = (u * zC) * v := by rw [mul_assoc]
        _ = v := by rw [hu, one_mul]
    rw [huv]
    exact hv
  refine ⟨u.1, h1.1, h1.2, ?_, ?_⟩
  · have hrz : (zC * u).1 = (1 : C).1 := congrArg Subtype.val hright
    change z * u.1 = e at hrz
    exact hrz
  · have hzr : (u * zC).1 = (1 : C).1 := congrArg Subtype.val hu
    change u.1 * z = e at hzr
    exact hzr


/-- Complete orthogonal family of primitive idempotents of `M₂(F) × F^ι`:
the two diagonal matrix units `E₀₀`, `E₁₁` and the `ι` field idempotents. -/
def blockIdem : Sum (Fin 2) ι → M2Prod F ι
  | Sum.inl i => bE i i
  | Sum.inr a => bQ a

lemma completeOrthogonal_blockIdem :
    CompleteOrthogonalIdempotents (blockIdem (F := F) (ι := ι)) := by
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  constructor
  · intro x y hxy
    rcases x with i | a <;> rcases y with j | b
    · have hij : i ≠ j := fun h => hxy (congrArg Sum.inl h)
      change bE (F := F) (ι := ι) i i * bE j j = 0
      rw [bE_mul_bE, ite_eq_right hij]
    · change bE (F := F) (ι := ι) i i * bQ b = 0
      exact bE_mul_bQ _ _ _
    · change bQ (F := F) (ι := ι) a * bE j j = 0
      exact bQ_mul_bE _ _ _
    · have hab : a ≠ b := fun h => hxy (congrArg Sum.inr h)
      change bQ (F := F) (ι := ι) a * bQ b = 0
      rw [bQ_mul_bQ, ite_eq_right hab]
  · rw [Fintype.sum_sum_type]
    apply Prod.ext
    · simp only [blockIdem, bE, bQ, Prod.fst_add, Prod.fst_sum,
        Finset.sum_const_zero, add_zero, Matrix.sum_single_one, Prod.fst_one]
    · simp only [blockIdem, bE, bQ, Prod.snd_add, Prod.snd_sum,
        Finset.sum_const_zero, zero_add, Finset.univ_sum_single, Prod.snd_one]
      rfl

/-! ## Lifting the matrix units and constructing the section -/

/-- **Split Wedderburn--Malcev (matrix-factor case).**
Let `π : A →ₐ[F] M₂(F) × (ι → F)` be a surjective `F`-algebra homomorphism
whose kernel is a nil ideal.  Then `π` admits an `F`-algebra section. -/
theorem exists_section_of_algHom {A : Type*} [Ring A] [Algebra F A]
    (π : A →ₐ[F] M2Prod F ι)
    (hsurj : Function.Surjective π)
    (hnil : ∀ x ∈ RingHom.ker (π : A →+* M2Prod F ι), IsNilpotent x) :
    ∃ σ : M2Prod F ι →ₐ[F] A, π.comp σ = AlgHom.id F (M2Prod F ι) := by
  classical
  let f : A →+* M2Prod F ι := (π : A →+* M2Prod F ι)
  let e : Sum (Fin 2) ι → M2Prod F ι := blockIdem (F := F) (ι := ι)
  have he : CompleteOrthogonalIdempotents e := completeOrthogonal_blockIdem
  have he' : ∀ i, e i ∈ f.range := by
    intro i
    obtain ⟨a, ha⟩ := hsurj (e i)
    exact ⟨a, by simpa [f] using ha⟩
  obtain ⟨E, hE, hEf⟩ :=
    CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker f hnil he he'
  have hE_eq : ∀ i, f (E i) = e i := fun i => congrFun hEf i
  have hE_mul : ∀ i j, E i * E j = if i = j then E i else 0 :=
    hE.toOrthogonalIdempotents.mul_eq
  have hE_sum : ∑ i, E i = (1 : A) := hE.complete
  have hE_idem : ∀ i, IsIdempotentElem (E i) := fun i => hE.idem i
  -- the two matrix idempotents and the field idempotents
  let P0 : A := E (Sum.inl (0 : Fin 2))
  let P1 : A := E (Sum.inl (1 : Fin 2))
  let Q : ι → A := fun a => E (Sum.inr a)
  have hP0P0 : P0 * P0 = P0 := by
    simpa [P0] using hE_mul (Sum.inl (0 : Fin 2)) (Sum.inl (0 : Fin 2))
  have hP1P1 : P1 * P1 = P1 := by
    simpa [P1] using hE_mul (Sum.inl (1 : Fin 2)) (Sum.inl (1 : Fin 2))
  have hP0P1 : P0 * P1 = 0 := by
    have hne : (Sum.inl (0 : Fin 2) : Sum (Fin 2) ι) ≠ Sum.inl 1 := by
      intro h; exact Fin.zero_ne_one (Sum.inl.inj h)
    simpa [P0, P1, hne] using hE_mul (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))
  have hP1P0 : P1 * P0 = 0 := by
    have hne : (Sum.inl (1 : Fin 2) : Sum (Fin 2) ι) ≠ Sum.inl 0 := by
      intro h; exact Fin.zero_ne_one (Sum.inl.inj h).symm
    simpa [P0, P1, hne] using hE_mul (Sum.inl (1 : Fin 2)) (Sum.inl (0 : Fin 2))
  have hP0Q : ∀ a, P0 * Q a = 0 := by
    intro a
    have hne : (Sum.inl (0 : Fin 2) : Sum (Fin 2) ι) ≠ Sum.inr a := by
      intro h; cases h
    simpa [P0, Q, hne] using hE_mul (Sum.inl (0 : Fin 2)) (Sum.inr a)
  have hQ_P0 : ∀ a, Q a * P0 = 0 := by
    intro a
    have hne : (Sum.inr a : Sum (Fin 2) ι) ≠ Sum.inl 0 := by
      intro h; cases h
    simpa [P0, Q, hne] using hE_mul (Sum.inr a) (Sum.inl (0 : Fin 2))
  have hP1Q : ∀ a, P1 * Q a = 0 := by
    intro a
    have hne : (Sum.inl (1 : Fin 2) : Sum (Fin 2) ι) ≠ Sum.inr a := by
      intro h; cases h
    simpa [P1, Q, hne] using hE_mul (Sum.inl (1 : Fin 2)) (Sum.inr a)
  have hQ_P1 : ∀ a, Q a * P1 = 0 := by
    intro a
    have hne : (Sum.inr a : Sum (Fin 2) ι) ≠ Sum.inl 1 := by
      intro h; cases h
    simpa [P1, Q, hne] using hE_mul (Sum.inr a) (Sum.inl (1 : Fin 2))
  have hQ_mul : ∀ a b, Q a * Q b = if a = b then Q a else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simpa [Q] using hE_mul (Sum.inr a) (Sum.inr a)
    · have hne : (Sum.inr a : Sum (Fin 2) ι) ≠ Sum.inr b := by
        intro h; exact hab (Sum.inr.inj h)
      simpa [Q, hab, hne] using hE_mul (Sum.inr a) (Sum.inr b)
  have hQ_idem : ∀ a, IsIdempotentElem (Q a) := fun a => hE_idem (Sum.inr a)
  -- images under `π`
  have hPi0 : π P0 = bE (F := F) (ι := ι) 0 0 := by
    simpa [P0, e, blockIdem, f] using hE_eq (Sum.inl (0 : Fin 2))
  have hPi1 : π P1 = bE (F := F) (ι := ι) 1 1 := by
    simpa [P1, e, blockIdem, f] using hE_eq (Sum.inl (1 : Fin 2))
  have hPiQ : ∀ a, π (Q a) = bQ (F := F) (ι := ι) a := by
    intro a
    simpa [Q, e, blockIdem, f] using hE_eq (Sum.inr a)
  -- lift E₀₁ and E₁₀
  obtain ⟨a, ha⟩ := hsurj (bE (F := F) (ι := ι) 0 1)
  obtain ⟨b, hb⟩ := hsurj (bE (F := F) (ι := ι) 1 0)
  have hpi_a : π a = bE (F := F) (ι := ι) 0 1 := ha
  have hpi_b : π b = bE (F := F) (ι := ι) 1 0 := hb
  let X0 : A := P0 * a * P1
  let Y0 : A := P1 * b * P0
  have hX0_left : P0 * X0 = X0 := by
    simp only [X0, ← mul_assoc, hP0P0]
  have hX0_right : X0 * P1 = X0 := by
    simp only [X0, mul_assoc, hP1P1]
  have hX0_P0 : X0 * P0 = 0 := by
    simp only [X0, mul_assoc, hP1P0, mul_zero]
  have hP1_X0 : P1 * X0 = 0 := by
    simp only [X0, ← mul_assoc, hP1P0, zero_mul]
  have hY0_left : P1 * Y0 = Y0 := by
    simp only [Y0, ← mul_assoc, hP1P1]
  have hY0_right : Y0 * P0 = Y0 := by
    simp only [Y0, mul_assoc, hP0P0]
  have hY0_P1 : Y0 * P1 = 0 := by
    simp only [Y0, mul_assoc, hP0P1, mul_zero]
  have hP0_Y0 : P0 * Y0 = 0 := by
    simp only [Y0, ← mul_assoc, hP0P1, zero_mul]
  have hpi_X0 : π X0 = bE (F := F) (ι := ι) 0 1 := by
    simp only [X0, map_mul, hPi0, hPi1, hpi_a, bE_mul_bE, ↓reduceIte]
  have hpi_Y0 : π Y0 = bE (F := F) (ι := ι) 1 0 := by
    simp only [Y0, map_mul, hPi0, hPi1, hpi_b, bE_mul_bE, ↓reduceIte]
  have hpi_XY0 : π (X0 * Y0) = bE (F := F) (ι := ι) 0 0 := by
    rw [map_mul, hpi_X0, hpi_Y0]
    simp only [bE_mul_bE, ↓reduceIte]
  -- `X0 * Y0 = P0 + j` with `j` in the kernel
  let j : A := X0 * Y0 - P0
  have hj_ker : j ∈ RingHom.ker f := by
    rw [RingHom.mem_ker]
    change π (X0 * Y0 - P0) = 0
    rw [map_sub, hpi_XY0, hPi0, sub_self]
  have hj_nil : IsNilpotent j := hnil j hj_ker
  have hXY0_left : P0 * (X0 * Y0) = X0 * Y0 := by
    rw [← mul_assoc, hX0_left]
  have hXY0_right : X0 * Y0 * P0 = X0 * Y0 := by
    rw [mul_assoc, hY0_right]
  have hP0_j_left : P0 * j = j := by
    simp only [j, mul_sub, hP0P0, hXY0_left]
  have hP0_j_right : j * P0 = j := by
    simp only [j, sub_mul, hP0P0, hXY0_right]
  have hXY0_eq : X0 * Y0 = P0 + j := by
    show X0 * Y0 = P0 + (X0 * Y0 - P0)
    abel
  obtain ⟨H, hH_left, hH_right, hXY0_H, hH_XY0⟩ :=
    exists_corner_inverse_of_add_nilpotent (isIdempotentElem_iff.mpr hP0P0)
      hXY0_left hXY0_right hP0_j_left hP0_j_right hXY0_eq hj_nil
  -- `π H = bE 0 0`
  have hpi_H : π H = bE (F := F) (ι := ι) 0 0 := by
    have h1 : π H * bE (F := F) (ι := ι) 0 0 = π H := by
      rw [← hPi0, ← map_mul, hH_right]
    have h2 : π H * bE (F := F) (ι := ι) 0 0 = bE 0 0 := by
      have hstep1 : π H * bE 0 0 = π H * π (X0 * Y0) := by rw [hpi_XY0]
      have hstep2 : π H * π (X0 * Y0) = π (H * (X0 * Y0)) :=
        (map_mul π H (X0 * Y0)).symm
      have hstep3 : π (H * (X0 * Y0)) = π P0 := by rw [hH_XY0]
      exact hstep1.trans (hstep2.trans (hstep3.trans hPi0))
    exact h1.symm.trans h2
  -- corrected elementary matrix unit `X = H * X0`
  let X : A := H * X0
  let Y : A := Y0
  have hX_left : P0 * X = X := by
    simp only [X, ← mul_assoc, hH_left]
  have hX_right : X * P1 = X := by
    simp only [X, mul_assoc, hX0_right]
  have hP1_H : P1 * H = 0 := by
    rw [← hH_left, ← mul_assoc, hP1P0, zero_mul]
  have hP1_X : P1 * X = 0 := by
    simp only [X, ← mul_assoc, hP1_H, zero_mul]
  have hX_P0 : X * P0 = 0 := by
    simp only [X, mul_assoc, hX0_P0, mul_zero]
  have hpi_X : π X = bE (F := F) (ι := ι) 0 1 := by
    simp only [X, map_mul, hpi_H, hpi_X0, bE_mul_bE, ↓reduceIte]
  have hXY : X * Y = P0 := by
    simp only [X, Y, mul_assoc, hH_XY0]
  -- show `Y * X = P1`
  let e2 : A := Y * X
  have he2_left : P1 * e2 = e2 := by
    show P1 * (Y0 * X) = Y0 * X
    rw [← mul_assoc, hY0_left]
  have he2_right : e2 * P1 = e2 := by
    show Y0 * X * P1 = Y0 * X
    rw [mul_assoc, hX_right]
  have he2_idem : IsIdempotentElem e2 := by
    rw [IsIdempotentElem]
    show (Y * X) * (Y * X) = Y * X
    rw [mul_assoc, ← mul_assoc X Y X, hXY, hX_left]
  have hpi_e2 : π e2 = bE (F := F) (ι := ι) 1 1 := by
    show π (Y0 * X) = bE 1 1
    rw [map_mul, hpi_Y0, hpi_X, bE_mul_bE]
    simp only [↓reduceIte]
  have hsub_idem : IsIdempotentElem (P1 - e2) := by
    rw [IsIdempotentElem]
    rw [sub_mul, mul_sub, mul_sub, hP1P1, he2_left, he2_right, he2_idem.eq]
    abel
  have hsub_ker : P1 - e2 ∈ RingHom.ker f := by
    rw [RingHom.mem_ker]
    change π (P1 - e2) = 0
    rw [map_sub, hPi1, hpi_e2, sub_self]
  have hsub_nil : IsNilpotent (P1 - e2) := hnil (P1 - e2) hsub_ker
  have he2_eq : e2 = P1 := by
    have h0 := eq_zero_of_isIdempotentElem_of_isNilpotent hsub_idem hsub_nil
    exact (sub_eq_zero.mp h0).symm
  have hYX : Y * X = P1 := he2_eq


  -- the four lifted matrix units
  have hXX : X * X = 0 := by
    calc X * X = (X * P1) * X := by rw [hX_right]
      _ = X * (P1 * X) := by rw [mul_assoc]
      _ = 0 := by rw [hP1_X, mul_zero]
  have hYY : Y * Y = 0 := by
    change Y0 * Y0 = 0
    calc Y0 * Y0 = (Y0 * P0) * Y0 := by rw [hY0_right]
      _ = Y0 * (P0 * Y0) := by rw [mul_assoc]
      _ = 0 := by rw [hP0_Y0, mul_zero]
  let Emat : Fin 2 → Fin 2 → A := fun i j =>
    if i.val = 0 then (if j.val = 0 then P0 else X)
    else (if j.val = 0 then Y else P1)
  have hE00 : Emat 0 0 = P0 := rfl
  have hE01 : Emat 0 1 = X := rfl
  have hE10 : Emat 1 0 = Y := rfl
  have hE11 : Emat 1 1 = P1 := rfl
  have hEmat_mul : ∀ i j k l : Fin 2,
      Emat i j * Emat k l = if j = k then Emat i l else 0 := by
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first
      | (change P0 * P0 = P0; exact hP0P0)
      | (change P0 * X = X; exact hX_left)
      | (change P0 * Y = 0; exact hP0_Y0)
      | (change P0 * P1 = 0; exact hP0P1)
      | (change X * P0 = 0; exact hX_P0)
      | (change X * X = 0; exact hXX)
      | (change X * Y = P0; exact hXY)
      | (change X * P1 = X; exact hX_right)
      | (change Y * P0 = Y; exact hY0_right)
      | (change Y * X = P1; exact hYX)
      | (change Y * Y = 0; exact hYY)
      | (change Y * P1 = 0; exact hY0_P1)
      | (change P1 * P0 = 0; exact hP1P0)
      | (change P1 * X = 0; exact hP1_X)
      | (change P1 * Y = Y; exact hY0_left)
      | (change P1 * P1 = P1; exact hP1P1)
  -- the matrix factor map
  let φMat : Matrix (Fin 2) (Fin 2) F → A := fun M =>
    ∑ i : Fin 2, ∑ j : Fin 2, (M i j) • Emat i j
  have hφMat_add : ∀ M N, φMat (M + N) = φMat M + φMat N := by
    intro M N
    dsimp only [φMat]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  have hφMat_smul : ∀ (c : F) (M : Matrix (Fin 2) (Fin 2) F),
      φMat (c • M) = c • φMat M := by
    intro c M
    dsimp only [φMat]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hφMat_zero : φMat 0 = 0 := by
    dsimp only [φMat]
    simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero]
  have hφMat_one : φMat 1 = P0 + P1 := by
    dsimp only [φMat]
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.one_apply]
    change (1 : F) • P0 + (0 : F) • X + ((0 : F) • Y + (1 : F) • P1) = P0 + P1
    simp only [one_smul, zero_smul, add_zero, zero_add]
  have hφMat_mul : ∀ M N : Matrix (Fin 2) (Fin 2) F,
      φMat (M * N) = φMat M * φMat N := by
    intro M N
    dsimp only [φMat]
    have hL : (∑ i : Fin 2, ∑ j : Fin 2, M i j • Emat i j) *
        (∑ k : Fin 2, ∑ l : Fin 2, N k l • Emat k l) =
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
          (M i j * N k l) • (Emat i j * Emat k l) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [smul_mul_smul_comm]
    rw [hL]
    simp only [hEmat_mul]
    have hreorder : (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        (M i j * N k l) • (if j = k then Emat i l else 0)) =
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, ∑ k : Fin 2,
        (M i j * N k l) • (if j = k then Emat i l else 0) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact Finset.sum_comm
    rw [hreorder]
    have hcol : ∀ i j l : Fin 2,
        (∑ k : Fin 2, (M i j * N k l) • (if j = k then Emat i l else 0)) =
        (M i j * N j l) • Emat i l := by
      intro i j l
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left rfl]
      · intro k _ hkj
        have hjk : j ≠ k := Ne.symm hkj
        rw [ite_eq_right hjk, smul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp only [hcol]
    have hfin : (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
        (M i j * N j l) • Emat i l) =
        ∑ i : Fin 2, ∑ l : Fin 2, (∑ j : Fin 2, M i j * N j l) • Emat i l := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.sum_smul]
    rw [hfin]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [Matrix.mul_apply]


  -- orthogonality between the matrix units and the field idempotents
  have hXQ : ∀ a, X * Q a = 0 := by
    intro a
    rw [← hX_right, mul_assoc, hP1Q a, mul_zero]
  have hYQ : ∀ a, Y * Q a = 0 := by
    intro a
    change Y0 * Q a = 0
    calc Y0 * Q a = (Y0 * P0) * Q a := by rw [hY0_right]
      _ = Y0 * (P0 * Q a) := by rw [mul_assoc]
      _ = 0 := by rw [hP0Q a, mul_zero]
  have hQX : ∀ a, Q a * X = 0 := by
    intro a
    rw [← hX_left, ← mul_assoc, hQ_P0 a, zero_mul]
  have hQY : ∀ a, Q a * Y = 0 := by
    intro a
    change Q a * Y0 = 0
    calc Q a * Y0 = Q a * (P1 * Y0) := by rw [hY0_left]
      _ = (Q a * P1) * Y0 := by rw [mul_assoc]
      _ = 0 := by rw [hQ_P1 a, zero_mul]
  have hEmat_Q : ∀ i j a, Emat i j * Q a = 0 := by
    intro i j a
    fin_cases i <;> fin_cases j <;> simp only [hE00, hE01, hE10, hE11]
    all_goals first | exact hP0Q a | exact hP1Q a | exact hXQ a | exact hYQ a
  have hQ_Emat : ∀ a i j, Q a * Emat i j = 0 := by
    intro a i j
    fin_cases i <;> fin_cases j <;> simp only [hE00, hE01, hE10, hE11]
    all_goals first | exact hQ_P0 a | exact hQ_P1 a | exact hQX a | exact hQY a
  -- the field-factor map
  let ψ : (ι → F) → A := fun c => ∑ a : ι, (c a) • Q a
  have hψ_add : ∀ c d : ι → F, ψ (c + d) = ψ c + ψ d := by
    intro c d
    dsimp only [ψ]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hψ_smul : ∀ (r : F) (c : ι → F), ψ (r • c) = r • ψ c := by
    intro r c
    dsimp only [ψ]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hψ_zero : ψ 0 = 0 := by
    dsimp only [ψ]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  have hψ_one : ψ (1 : ι → F) = ∑ a : ι, Q a := by
    dsimp only [ψ]
    simp only [Pi.one_apply, one_smul]
  have hψ_mul : ∀ c d : ι → F, ψ (c * d) = ψ c * ψ d := by
    intro c d
    dsimp only [ψ]
    have hL : (∑ a : ι, c a • Q a) * (∑ b : ι, d b • Q b) =
        ∑ a : ι, ∑ b : ι, (c a * d b) • (Q a * Q b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [smul_mul_smul_comm]
    rw [hL]
    simp only [hQ_mul]
    have hcol : ∀ a : ι,
        (∑ b : ι, (c a * d b) • (if a = b then Q a else 0)) =
          (c a * d a) • Q a := by
      intro a
      rw [Finset.sum_eq_single a]
      · rw [ite_eq_left rfl]
      · intro b _ hba
        have hab : a ≠ b := Ne.symm hba
        rw [ite_eq_right hab, smul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp only [hcol, Pi.mul_apply]
  -- cross terms vanish
  have hφψ : ∀ (M : Matrix (Fin 2) (Fin 2) F) (c : ι → F),
      φMat M * ψ c = 0 := by
    intro M c
    dsimp only [φMat, ψ]
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [smul_mul_smul_comm, hEmat_Q i j a, smul_zero]
  have hψφ : ∀ (c : ι → F) (M : Matrix (Fin 2) (Fin 2) F),
      ψ c * φMat M = 0 := by
    intro c M
    dsimp only [ψ, φMat]
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [smul_mul_smul_comm, hQ_Emat a i j, smul_zero]
  -- the section as a linear map and then as an algebra homomorphism
  let σLin : M2Prod F ι →ₗ[F] A :=
    { toFun := fun p => φMat p.1 + ψ p.2
      map_add' := by
        intro p q
        change φMat (p.1 + q.1) + ψ (p.2 + q.2) =
          (φMat p.1 + ψ p.2) + (φMat q.1 + ψ q.2)
        rw [hφMat_add, hψ_add]
        abel
      map_smul' := by
        intro r p
        change φMat (r • p.1) + ψ (r • p.2) = r • (φMat p.1 + ψ p.2)
        rw [hφMat_smul, hψ_smul, smul_add] }
  have hσ_one : σLin 1 = 1 := by
    change φMat (1 : Matrix (Fin 2) (Fin 2) F) + ψ (1 : ι → F) = (1 : A)
    rw [hφMat_one, hψ_one]
    have hsum := hE_sum
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two] at hsum
    simpa only [P0, P1, Q] using hsum
  have hσ_mul : ∀ p q : M2Prod F ι, σLin (p * q) = σLin p * σLin q := by
    intro p q
    change φMat (p.1 * q.1) + ψ (p.2 * q.2) =
      (φMat p.1 + ψ p.2) * (φMat q.1 + ψ q.2)
    rw [hφMat_mul, hψ_mul]
    rw [add_mul, mul_add, mul_add, hφψ p.1 q.2, hψφ p.2 q.1]
    simp only [add_zero, zero_add]
  let σ : M2Prod F ι →ₐ[F] A := AlgHom.ofLinearMap σLin hσ_one hσ_mul
  -- the section is a right inverse of `π`
  have hπ_Emat : ∀ i j : Fin 2, π (Emat i j) = bE (F := F) (ι := ι) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [hE00, hE01, hE10, hE11]
    · exact hPi0
    · exact hpi_X
    · exact hpi_Y0
    · exact hPi1
  have hπφ : ∀ M : Matrix (Fin 2) (Fin 2) F,
      π (φMat M) = (M, 0) := by
    intro M
    have hstep : π (φMat M) =
        ∑ i : Fin 2, ∑ j : Fin 2, (M i j) • bE (F := F) (ι := ι) i j := by
      dsimp only [φMat]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_smul, hπ_Emat i j]
    rw [hstep]
    apply Prod.ext
    · change (∑ i : Fin 2, ∑ j : Fin 2,
          (M i j) • (bE (F := F) (ι := ι) i j).1) = M
      have hsingle : ∀ (i j : Fin 2) (c : F),
          c • (bE (F := F) (ι := ι) i j).1 = Matrix.single i j c := by
        intro i j c
        change c • (Matrix.single i j (1 : F)) = Matrix.single i j c
        ext m n
        simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
      simp only [hsingle]
      exact (Matrix.matrix_eq_sum_single M).symm
    · funext a
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, bE,
        Pi.smul_apply, Prod.snd_zero, Pi.zero_apply, smul_zero,
        Finset.sum_const_zero]
  have hπψ : ∀ c : ι → F, π (ψ c) = (0, c) := by
    intro c
    have hstep : π (ψ c) =
        ∑ a : ι, (c a) • bQ (F := F) (ι := ι) a := by
      dsimp only [ψ]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [map_smul, hPiQ a]
    rw [hstep]
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, bQ, Pi.zero_apply,
        smul_zero, Finset.sum_const_zero]
    · funext b
      simp only [Prod.snd_sum, Prod.smul_snd, bQ, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · simp only [ite_true, mul_one]
      · intro a _ hba
        have hne : b ≠ a := Ne.symm hba
        simp only [hne, ite_false, mul_zero]
      · intro h; exact absurd (Finset.mem_univ b) h
  refine ⟨σ, ?_⟩
  apply AlgHom.ext
  intro p
  change π (φMat p.1 + ψ p.2) = p
  rw [map_add, hπφ p.1, hπψ p.2]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_zero, add_zero]
  · simp only [Prod.snd_add, Prod.snd_zero, zero_add]


end Zpd.Dim8Blocks
