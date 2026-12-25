import Research.Zpd.Dim8NonSplit
import Research.Zpd.ZadPath

/-!
# Unconditional mixed-pair lemma for split semisimple algebras

This single-file package combines:
* the separability-idempotent criterion (from the prior candidate module
  `Dim8SimpleSeparable.lean`);
* the proof that finite products of full matrix algebras over the base field
  are two-sided zero product determined (`MatrixZPD` section below);
* the Peirce-decomposition proof of `lem:mixed-pair` from the prior candidate
  module `MixedDraft.lean`;
* the bridge theorem `lem_mixed_pair_split`, which discharges the abstract
  hypothesis `IsTwoSidedZPDAlgebra S` in `lem_mixed_pair_conditional` whenever
  `S` is split semisimple of the form `∏ᵢ M_{nᵢ}(F)` with `nᵢ ≥ 1`.
-/

/-!
# Split matrix and split semisimple algebras are two-sided zero product determined

This module collects the general separability-idempotent criterion of
Bajuk--Brešar (from the earlier `Dim8SimpleSeparable` candidate) and applies it
to full matrix algebras `M_n(F)` over the base field, using the standard
matrix separability idempotent `∑_j E_{jr} ⊗ E_{rj}`.  It then proves that a
finite product of such matrix algebras is two-sided zero product determined.

Everything here is self-contained over the canonical imports
`Research.Zpd.PaperDim8NonSplit` and `Research.Zpd.ZadPath`.
-/

open scoped TensorProduct
open LinearMap Matrix

set_option linter.unusedSectionVars false

namespace Zpd
namespace MixedAux

/-- The identity (2.1) of Bajuk--Brešar for a zpd algebra `A`: if `A` is zpd and
`φ` vanishes on two-sided zero products, then
`φ(xy,zw) + φ(wx,yz) = φ(x,yzw) + φ(wxy,z)`. -/
theorem zpd_twoSided_identity
    {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hA : Zpd.IsZPDAlgebra (K := F) (A := A))
    (φ : A →ₗ[F] A →ₗ[F] F)
    (hφ : ∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0)
    (x y z w : A) :
    φ (x * y) (z * w) + φ (w * x) (y * z) = φ x (y * z * w) + φ (w * x * y) z := by
  -- Step 1: for fixed `z, w` with `z * w = 0`, the map `(x, y) ↦ φ (w x) (y z)`
  -- vanishes on one-sided zero products, hence factors through multiplication.
  have hstep : ∀ z w : A, z * w = 0 → ∀ x y : A,
      φ (w * x) (y * z) = φ (w * x * y) z := by
    intro z w hzw x y
    let ψ : A →ₗ[F] A →ₗ[F] F :=
      LinearMap.mk₂ F (fun x y => φ (w * x) (y * z))
        (by intro x₁ x₂ y; simp only [mul_add, map_add, LinearMap.add_apply])
        (by intro c x y; simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul])
        (by intro x y₁ y₂; simp only [add_mul, map_add])
        (by intro c x y; simp only [smul_mul_assoc, map_smul])
    have hψ0 : ∀ x y : A, x * y = 0 → ψ x y = 0 := by
      intro x y hxy
      change φ (w * x) (y * z) = 0
      apply hφ
      · rw [mul_assoc w x (y * z), ← mul_assoc x y z, hxy, zero_mul, mul_zero]
      · rw [mul_assoc y z (w * x), ← mul_assoc z w x, hzw, zero_mul, mul_zero]
    have hψ : ∀ x y : A, (Zpd.mulBilin (K := F) (A := A) x) y = 0 → ψ x y = 0 := by
      intro x y hxy
      exact hψ0 x y (by simpa [Zpd.mulBilin] using hxy)
    obtain ⟨τ, hτ⟩ := hA ψ hψ
    have hτ' : ∀ x y : A, ψ x y = τ (x * y) := by
      intro x y
      simpa [Zpd.mulBilin] using hτ x y
    have h1 : φ (w * x) (y * z) = τ (x * y) := hτ' x y
    have h2 : φ (w * x * y) z = τ (x * y) := by
      have h := hτ' (x * y) 1
      rw [mul_one] at h
      have hval : ψ (x * y) 1 = φ (w * x * y) z := by
        change φ (w * (x * y)) (1 * z) = φ (w * x * y) z
        rw [one_mul, ← mul_assoc]
      rw [hval] at h
      exact h
    rw [h1, h2]
  -- Step 2: the map `(z, w) ↦ φ (w x) (y z) - φ (w x y) z` vanishes on
  -- one-sided zero products, hence factors through multiplication.
  let H : A →ₗ[F] A →ₗ[F] F :=
    LinearMap.mk₂ F (fun z w => φ (w * x) (y * z) - φ (w * x * y) z)
      (by
        intro z₁ z₂ w
        simp only [mul_add, map_add, LinearMap.add_apply]
        abel)
      (by
        intro c z w
        simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, smul_sub, smul_eq_mul]
        ring)
      (by
        intro z w₁ w₂
        simp only [add_mul, map_add, LinearMap.add_apply]
        abel)
      (by
        intro c z w
        simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, smul_sub, smul_eq_mul]
        ring)
  have hH0 : ∀ z w : A, z * w = 0 → H z w = 0 := by
    intro z w hzw
    change φ (w * x) (y * z) - φ (w * x * y) z = 0
    rw [hstep z w hzw x y, sub_self]
  have hH : ∀ z w : A, (Zpd.mulBilin (K := F) (A := A) z) w = 0 → H z w = 0 := by
    intro z w hzw
    exact hH0 z w (by simpa [Zpd.mulBilin] using hzw)
  obtain ⟨τH, hτH⟩ := hA H hH
  have hτH' : ∀ z w : A, H z w = τH (z * w) := by
    intro z w
    simpa [Zpd.mulBilin] using hτH z w
  have hH1 : H z w = τH (z * w) := hτH' z w
  have hH2 : H (z * w) 1 = τH (z * w) := by
    have h := hτH' (z * w) 1
    rwa [mul_one] at h
  have heq : H z w = H (z * w) 1 := by rw [hH1, ← hH2]
  dsimp only [H] at heq
  simp only [LinearMap.mk₂_apply, one_mul] at heq
  simp only [mul_assoc] at heq ⊢
  have h := sub_eq_sub_iff_add_eq_add.mp heq
  rw [add_comm (φ (w * x) (y * z)) (φ (x * y) (z * w))] at h
  exact h


/-- A general separability criterion: if `A` is zpd and carries a finite
separability idempotent `∑ p_i ⊗ q_i` (with `∑ p_i q_i = 1` and
`∑ x p_i ⊗ q_i = ∑ p_i ⊗ q_i x`), then `A` is 2-zpd. -/
theorem isTwoSidedZPDAlgebra_of_separabilityIdempotent
    {F A ι : Type*} [Field F] [Ring A] [Algebra F A] [Fintype ι]
    (hA : Zpd.IsZPDAlgebra (K := F) (A := A))
    (p q : ι → A)
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : A,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x)) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  intro φ hφ
  -- The linear functional on the tensor square induced by `φ`.
  let Φ : A ⊗[F] A →ₗ[F] F := TensorProduct.lift φ
  have hΦ : ∀ a b : A, Φ (a ⊗ₜ[F] b) = φ a b := fun _ _ => rfl
  -- Linear functional `z ↦ ∑ i, φ (p i) (q i * z)`.
  let τ₁ : A →ₗ[F] F :=
    { toFun := fun z => ∑ i, φ (p i) (q i * z)
      map_add' := by
        intro z₁ z₂
        simp only [mul_add, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c z
        simp only [mul_smul_comm, map_smul, Finset.smul_sum, RingHom.id_apply] }
  let τ₂ : A →ₗ[F] F := φ 1 - τ₁
  have hτ₁ : ∀ z : A, τ₁ z = ∑ i, φ (p i) (q i * z) := fun _ => rfl
  have hτ₂ : ∀ z : A, τ₂ z = φ 1 z - τ₁ z := fun _ => rfl
  refine ⟨τ₁, τ₂, ?_⟩
  intro x y
  -- Step 1: twisting the separability idempotent by `x` and `y`.
  have hEq1 : ∑ i, φ (x * p i) (q i * y) = ∑ i, φ (p i) (q i * (x * y)) := by
    have h := congrArg (fun t : A ⊗[F] A => t * ((1 : A) ⊗ₜ[F] y)) (htwist x)
    rw [Finset.sum_mul, Finset.sum_mul] at h
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one] at h
    have h' := congrArg Φ h
    simp only [map_sum, hΦ] at h'
    simpa only [mul_assoc] using h'
  -- Step 2: the pointwise identity (4.1) of Bajuk--Brešar.
  have hpoint : ∀ i, φ (x * p i) (q i * y) =
      φ (p i) (q i * (y * x)) + φ x (p i * q i * y) -
        φ 1 (p i * q i * (y * x)) := by
    intro i
    have h := zpd_twoSided_identity hA φ hφ (1 : A) (p i) (q i * y) x
    simp only [one_mul, mul_one, mul_assoc] at h
    simp only [mul_assoc]
    -- h : φ (p i) (q i * (y * x)) + φ x (p i * (q i * y)) =
    --     φ 1 (p i * (q i * (y * x))) + φ (x * p i) (q i * y)
    calc φ (x * p i) (q i * y)
        = (φ (p i) (q i * (y * x)) + φ x (p i * (q i * y))) -
            φ 1 (p i * (q i * (y * x))) := by
          rw [h]
          abel
      _ = _ := rfl
  -- Step 3: sum the pointwise identity over `i`.
  have hsum_point : ∑ i, φ (x * p i) (q i * y) =
      (∑ i, φ (p i) (q i * (y * x))) +
        (∑ i, φ x (p i * q i * y)) -
        (∑ i, φ 1 (p i * q i * (y * x))) := by
    calc ∑ i, φ (x * p i) (q i * y)
        = ∑ i, (φ (p i) (q i * (y * x)) + φ x (p i * q i * y) -
            φ 1 (p i * q i * (y * x))) :=
          Finset.sum_congr rfl (fun i _ => hpoint i)
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- Step 4: simplify the three sums.
  have hsumB : ∑ i, φ x (p i * q i * y) = φ x y := by
    calc ∑ i, φ x (p i * q i * y)
        = φ x (∑ i, p i * q i * y) := by rw [map_sum]
      _ = φ x y := by rw [← Finset.sum_mul, hmul, one_mul]
  have hsumC : ∑ i, φ 1 (p i * q i * (y * x)) = φ 1 (y * x) := by
    calc ∑ i, φ 1 (p i * q i * (y * x))
        = φ 1 (∑ i, p i * q i * (y * x)) := by rw [map_sum]
      _ = φ 1 (y * x) := by rw [← Finset.sum_mul, hmul, one_mul]
  have hsumA : ∑ i, φ (p i) (q i * (y * x)) = τ₁ (y * x) := (hτ₁ (y * x)).symm
  have hsumD : ∑ i, φ (p i) (q i * (x * y)) = τ₁ (x * y) := (hτ₁ (x * y)).symm
  have hcomb : τ₁ (x * y) = τ₁ (y * x) + φ x y - φ 1 (y * x) := by
    rw [← hsumD, ← hEq1, hsum_point, hsumA, hsumB, hsumC]
  have hfinal : φ x y = τ₁ (x * y) + τ₂ (y * x) := by
    rw [hτ₂]
    calc φ x y
        = (τ₁ (y * x) + φ x y - φ 1 (y * x)) + (φ 1 (y * x) - τ₁ (y * x)) := by abel
      _ = τ₁ (x * y) + (φ 1 (y * x) - τ₁ (y * x)) := by rw [← hcomb]
  exact hfinal

/-! ## Matrix separability idempotent over the base field -/

/-- `X * E_{j r}` is the sum of the matrix units in column `r` carrying the
entries of column `j` of `X`. -/
lemma mul_single_eq_sum_single_col {F : Type*} [Field F] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (X : Matrix κ κ F) (j r : κ) :
    X * Matrix.single j r (1 : F) =
      ∑ a : κ, Matrix.single a r (X a j) := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases hbr : b = r
  · subst hbr
    rw [Matrix.mul_single_apply_same, mul_one]
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.single_apply, and_self, if_true]
    · intro a' _ ha'
      simp only [Matrix.single_apply]
      rw [if_neg]
      intro h
      exact ha' h.1
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · rw [Matrix.mul_single_apply_of_ne (1 : F) j r a b hbr]
    symm
    apply Finset.sum_eq_zero
    intro a' _
    simp only [Matrix.single_apply]
    rw [if_neg]
    intro h
    exact hbr h.2.symm

/-- `E_{r j} * X` is the sum of the matrix units in row `r` carrying the
entries of row `j` of `X`. -/
lemma single_mul_eq_sum_single_row {F : Type*} [Field F] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (X : Matrix κ κ F) (j r : κ) :
    Matrix.single r j (1 : F) * X =
      ∑ b : κ, Matrix.single r b (X j b) := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases har : a = r
  · subst har
    rw [Matrix.single_mul_apply_same, one_mul]
    rw [Finset.sum_eq_single b]
    · simp only [Matrix.single_apply, and_self, if_true]
    · intro b' _ hb'
      simp only [Matrix.single_apply]
      rw [if_neg]
      intro h
      exact hb' h.2
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  · rw [Matrix.single_mul_apply_of_ne (1 : F) r j a b har]
    symm
    apply Finset.sum_eq_zero
    intro b' _
    simp only [Matrix.single_apply]
    rw [if_neg]
    intro h
    exact har h.1.symm

/-- The standard matrix separability tensor `∑_j E_{j r} ⊗ E_{r j}` is
multiplicatively unital. -/
lemma matrix_sep_mul {F : Type*} [Field F] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (r : κ) :
    ∑ j : κ, Matrix.single j r (1 : F) * Matrix.single r j (1 : F) = 1 := by
  have h : ∀ j : κ,
      Matrix.single j r (1 : F) * Matrix.single r j (1 : F) =
        Matrix.single j j (1 : F) := by
    intro j
    rw [Matrix.single_mul_single_same]
    simp only [mul_one]
  rw [Finset.sum_congr rfl (fun j _ => h j)]
  exact Matrix.sum_single_one

/-- Twist relation for the standard matrix separability tensor:
`∑_j (X E_{j r}) ⊗ E_{r j} = ∑_j E_{j r} ⊗ (E_{r j} X)`. -/
lemma matrix_sep_twist {F : Type*} [Field F] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (r : κ) (X : Matrix κ κ F) :
    (∑ j : κ, (X * Matrix.single j r (1 : F)) ⊗ₜ[F] Matrix.single r j (1 : F)) =
      ∑ j : κ, Matrix.single j r (1 : F) ⊗ₜ[F]
        (Matrix.single r j (1 : F) * X) := by
  have hL : (∑ j : κ, (X * Matrix.single j r (1 : F)) ⊗ₜ[F]
        Matrix.single r j (1 : F)) =
      ∑ j : κ, ∑ a : κ,
        Matrix.single a r (X a j) ⊗ₜ[F] Matrix.single r j (1 : F) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_single_eq_sum_single_col]
    exact TensorProduct.sum_tmul Finset.univ
      (fun a : κ => Matrix.single a r (X a j)) (Matrix.single r j (1 : F))
  have hR : (∑ j : κ, Matrix.single j r (1 : F) ⊗ₜ[F]
        (Matrix.single r j (1 : F) * X)) =
      ∑ j : κ, ∑ b : κ,
        Matrix.single j r (1 : F) ⊗ₜ[F] Matrix.single r b (X j b) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [single_mul_eq_sum_single_row]
    exact TensorProduct.tmul_sum (Matrix.single j r (1 : F)) Finset.univ
      (fun b : κ => Matrix.single r b (X j b))
  have hR' : (∑ j : κ, ∑ b : κ,
        Matrix.single j r (1 : F) ⊗ₜ[F] Matrix.single r b (X j b)) =
      ∑ a : κ, ∑ j : κ,
        Matrix.single a r (1 : F) ⊗ₜ[F] Matrix.single r j (X a j) := by
    rw [Finset.sum_comm]
  have hterm : ∀ a j : κ,
      Matrix.single a r (X a j) ⊗ₜ[F] Matrix.single r j (1 : F) =
        Matrix.single a r (1 : F) ⊗ₜ[F] Matrix.single r j (X a j) := by
    intro a j
    have h1 : Matrix.single a r (X a j) = (X a j) • Matrix.single a r (1 : F) := by
      ext u v
      by_cases huv : a = u ∧ r = v
      · rw [Matrix.single_apply, if_pos huv, Matrix.smul_apply, Matrix.single_apply,
          if_pos huv, smul_eq_mul, mul_one]
      · rw [Matrix.single_apply, if_neg huv, Matrix.smul_apply, Matrix.single_apply,
          if_neg huv, smul_zero]
    have h2 : Matrix.single r j (X a j) = (X a j) • Matrix.single r j (1 : F) := by
      ext u v
      by_cases huv : r = u ∧ j = v
      · rw [Matrix.single_apply, if_pos huv, Matrix.smul_apply, Matrix.single_apply,
          if_pos huv, smul_eq_mul, mul_one]
      · rw [Matrix.single_apply, if_neg huv, Matrix.smul_apply, Matrix.single_apply,
          if_neg huv, smul_zero]
    rw [h1, h2, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  calc (∑ j : κ, (X * Matrix.single j r (1 : F)) ⊗ₜ[F]
        Matrix.single r j (1 : F))
      = ∑ j : κ, ∑ a : κ,
          Matrix.single a r (X a j) ⊗ₜ[F] Matrix.single r j (1 : F) := hL
    _ = ∑ a : κ, ∑ j : κ,
          Matrix.single a r (X a j) ⊗ₜ[F] Matrix.single r j (1 : F) := by
        rw [Finset.sum_comm]
    _ = ∑ a : κ, ∑ j : κ,
          Matrix.single a r (1 : F) ⊗ₜ[F] Matrix.single r j (X a j) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j _ => hterm a j))
    _ = ∑ j : κ, ∑ b : κ,
          Matrix.single j r (1 : F) ⊗ₜ[F] Matrix.single r b (X j b) := by
        rw [← hR']
    _ = ∑ j : κ, Matrix.single j r (1 : F) ⊗ₜ[F]
          (Matrix.single r j (1 : F) * X) := hR.symm

/-- Every full matrix algebra `M_n(F)` over the base field with nonempty index
type is two-sided zero product determined. -/
theorem matrix_isTwoSidedZPDAlgebra_field {F : Type*} [Field F] {κ : Type*}
    [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := Matrix κ κ F) := by
  classical
  let r : κ := Classical.arbitrary κ
  let p : κ → Matrix κ κ F := fun j => Matrix.single j r (1 : F)
  let q : κ → Matrix κ κ F := fun j => Matrix.single r j (1 : F)
  have hzpd : Zpd.IsZPDAlgebra (K := F) (A := Matrix κ κ F) :=
    Zpd.isZPD_of_generatedByIdempotents
      (Zpd.PathIncidence.matrix_generatedByIdempotents (F := F))
  refine isTwoSidedZPDAlgebra_of_separabilityIdempotent hzpd p q ?_ ?_
  · exact matrix_sep_mul r
  · intro X
    exact matrix_sep_twist r X




/-- The base field `F` is two-sided zero product determined. -/
theorem field_isTwoSidedZPDAlgebra (F : Type*) [Field F] :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := F) := by
  intro φ hφ
  let c : F := φ 1 1
  let τ : F →ₗ[F] F :=
    { toFun := fun z => c * z
      map_add' := by intro z w; rw [mul_add]
      map_smul' := by
        intro r z
        simp only [RingHom.id_apply, smul_eq_mul]
        ring }
  refine ⟨τ, 0, ?_⟩
  intro x y
  have hx : φ x y = x * φ 1 y := by
    have hx' : x = x • (1 : F) := by
      simp only [smul_eq_mul, mul_one]
    conv_lhs => rw [hx']
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hy : φ 1 y = y * c := by
    have hy' : y = y • (1 : F) := by
      simp only [smul_eq_mul, mul_one]
    conv_lhs => rw [hy']
    rw [map_smul, smul_eq_mul]
  have hval : φ x y = τ (x * y) := by
    rw [hx, hy]
    show x * (y * c) = c * (x * y)
    ring
  rw [hval, LinearMap.zero_apply, add_zero]

/-- Bilinear expansion of a bilinear form on finite sums. -/
lemma phi_sum_sum' {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    (φ : A →ₗ[F] A →ₗ[F] F) {κ μ : Type*} [Fintype κ] [Fintype μ]
    (a : κ → A) (b : μ → A) :
    φ (∑ u, a u) (∑ v, b v) = ∑ u, ∑ v, φ (a u) (b v) := by
  have h1 : φ (∑ u, a u) = ∑ u, φ (a u) := map_sum φ a Finset.univ
  rw [h1, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  exact map_sum (φ (a u)) (fun v => b v) Finset.univ

/-- A `Pi.single` function with zero value is zero. -/
lemma pi_single_zero {ι : Type*} [DecidableEq ι]
    {A : ι → Type*} [∀ i, Zero (A i)] (i : ι) :
    (Pi.single i (0 : A i) : Π k, A k) = 0 := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp only [Pi.single_eq_same, Pi.zero_apply]
  · simp only [Pi.single_eq_of_ne hki, Pi.zero_apply]

/-- Products of distinct `Pi.single` elements vanish. -/
lemma pi_single_mul_single_of_ne {ι : Type*} [DecidableEq ι]
    {A : ι → Type*} [∀ i, MulZeroOneClass (A i)]
    {i j : ι} (hij : i ≠ j) (a : A i) (b : A j) :
    (Pi.single i a : Π k, A k) * Pi.single j b = 0 := by
  ext k
  simp only [Pi.mul_apply, Pi.zero_apply]
  by_cases hki : k = i
  · subst hki
    have hkj : k ≠ j := hij
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hkj, mul_zero]
  · simp only [Pi.single_eq_of_ne hki, zero_mul]

/-- Products of two `Pi.single` elements supported at the same index. -/
lemma pi_single_mul_single_same {ι : Type*} [DecidableEq ι]
    {A : ι → Type*} [∀ i, MulZeroOneClass (A i)]
    (i : ι) (a b : A i) :
    (Pi.single i a : Π k, A k) * Pi.single i b = Pi.single i (a * b) := by
  ext k
  simp only [Pi.mul_apply]
  by_cases hki : k = i
  · subst hki
    simp only [Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne hki, zero_mul]

/-- A finite product of two-sided zero product determined algebras is two-sided
zero product determined. -/
theorem pi_isTwoSidedZPDAlgebra {F : Type*} [Field F] {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]
    (h : ∀ i, Zpd.IsTwoSidedZPDAlgebra (K := F) (A := A i)) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := Π i, A i) := by
  classical
  intro φ hφ
  -- Diagonal restrictions to each factor.
  have hcomp : ∀ i : ι, ∃ τ1 τ2 : A i →ₗ[F] F,
      ∀ x y : A i,
        φ (Pi.single i x) (Pi.single i y) = τ1 (x * y) + τ2 (y * x) := by
    intro i
    let φi : A i →ₗ[F] A i →ₗ[F] F :=
      LinearMap.compl₂ (φ.comp (LinearMap.single F A i)) (LinearMap.single F A i)
    refine h i φi ?_
    intro x y hxy hyx
    change φ (Pi.single i x) (Pi.single i y) = 0
    apply hφ
    · rw [pi_single_mul_single_same, hxy, pi_single_zero]
    · rw [pi_single_mul_single_same, hyx, pi_single_zero]
  choose τ1 τ2 hτ using hcomp
  let τ1A : (Π i, A i) →ₗ[F] F :=
    ∑ i : ι, (τ1 i).comp (LinearMap.proj i)
  let τ2A : (Π i, A i) →ₗ[F] F :=
    ∑ i : ι, (τ2 i).comp (LinearMap.proj i)
  refine ⟨τ1A, τ2A, ?_⟩
  intro x y
  have hsum : φ x y =
      ∑ i : ι, φ (Pi.single i (x i)) (Pi.single i (y i)) := by
    conv_lhs => rw [← Finset.univ_sum_single x, ← Finset.univ_sum_single y]
    rw [phi_sum_sum']
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      have hzero1 : (Pi.single i (x i) : Π k, A k) * Pi.single j (y j) = 0 :=
        pi_single_mul_single_of_ne (Ne.symm hji) (x i) (y j)
      have hzero2 : (Pi.single j (y j) : Π k, A k) * Pi.single i (x i) = 0 :=
        pi_single_mul_single_of_ne hji (y j) (x i)
      exact hφ _ _ hzero1 hzero2
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hτsum : (∑ i : ι, φ (Pi.single i (x i)) (Pi.single i (y i))) =
      ∑ i : ι, (τ1 i (x i * y i) + τ2 i (y i * x i)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact hτ i (x i) (y i)
  have hτ1eval : τ1A (x * y) = ∑ i : ι, τ1 i (x i * y i) := by
    simp only [τ1A, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Pi.mul_apply]
  have hτ2eval : τ2A (y * x) = ∑ i : ι, τ2 i (y i * x i) := by
    simp only [τ2A, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Pi.mul_apply]
  rw [hsum, hτsum, hτ1eval, hτ2eval, Finset.sum_add_distrib]

/-- A finite product of full matrix algebras over the base field (of positive
sizes) is two-sided zero product determined. -/
theorem pi_matrix_isTwoSidedZPDAlgebra_field {F : Type*} [Field F] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i) :
    Zpd.IsTwoSidedZPDAlgebra (K := F)
      (A := Π i, Matrix (Fin (n i)) (Fin (n i)) F) := by
  apply pi_isTwoSidedZPDAlgebra
  intro i
  have hpos : 0 < n i := lt_of_lt_of_le Nat.zero_lt_one (hn i)
  letI : Nonempty (Fin (n i)) := ⟨⟨0, hpos⟩⟩
  exact matrix_isTwoSidedZPDAlgebra_field

end MixedAux
end Zpd


/-!
# Supporting lemmas for `prop:blocks`: `lem:mixed-pair`

This file develops the Peirce-decomposition proof of Lemma `lem:mixed-pair`.
-/

open scoped TensorProduct

namespace Zpd
namespace PaperDim8

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- Restriction of a two-sided zero-product form to a subalgebra `S` that is
two-sided zero product determined gives functionals `α, β` on `S`. -/
lemma exists_alpha_beta_on_subalgebra
    (S : Subalgebra F A)
    (hS2 : IsTwoSidedZPDAlgebra (K := F) (A := S))
    (φ : A →ₗ[F] A →ₗ[F] F)
    (hφ : ∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0) :
    ∃ α β : S →ₗ[F] F,
      ∀ s t : S, φ (s : A) (t : A) = α (s * t) + β (t * s) := by
  let φS : S →ₗ[F] S →ₗ[F] F :=
    LinearMap.mk₂ F (fun s t : S => φ (s : A) (t : A))
      (by
        intro s₁ s₂ t
        simp only [Subalgebra.coe_add, map_add, LinearMap.add_apply])
      (by
        intro c s t
        simp only [Subalgebra.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul])
      (by
        intro s t₁ t₂
        simp only [Subalgebra.coe_add, map_add])
      (by
        intro c s t
        simp only [Subalgebra.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul])
  have hφS : ∀ s t : S, s * t = 0 → t * s = 0 → φS s t = 0 := by
    intro s t hst hts
    have hstA : (s : A) * (t : A) = 0 := by
      have := congrArg (fun z : S => (z : A)) hst
      simpa only [Subalgebra.coe_mul, Subalgebra.coe_zero] using this
    have htsA : (t : A) * (s : A) = 0 := by
      have := congrArg (fun z : S => (z : A)) hts
      simpa only [Subalgebra.coe_mul, Subalgebra.coe_zero] using this
    exact hφ (s : A) (t : A) hstA htsA
  obtain ⟨α, β, hαβ⟩ := hS2 φS hφS
  exact ⟨α, β, fun s t => hαβ s t⟩

end PaperDim8
end Zpd

namespace Zpd
namespace PaperDim8

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- Bilinear expansion for `φ (a + b) (c - d)`. -/
lemma phi_add_sub (φ : A →ₗ[F] A →ₗ[F] F) (a b c d : A) :
    φ (a + b) (c - d) = φ a c - φ a d + φ b c - φ b d := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  abel

/-- Bilinear expansion for `φ (a - b) (c + d)`. -/
lemma phi_sub_add (φ : A →ₗ[F] A →ₗ[F] F) (a b c d : A) :
    φ (a - b) (c + d) = φ a c + φ a d - φ b c - φ b d := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  abel

/-- Products of two elements of an ideal with `J * J = ⊥` vanish. -/
lemma mul_eq_zero_of_mem_of_mul_eq_bot (J : Ideal A) (hJ2 : J * J = ⊥)
    {x y : A} (hx : x ∈ J) (hy : y ∈ J) : x * y = 0 := by
  have hmem : x * y ∈ J * J := Ideal.mul_mem_mul hx hy
  rw [hJ2] at hmem
  rw [Ideal.mem_bot] at hmem
  exact hmem

/-- The four mixed Peirce pairing identities for a block decomposition. -/
lemma peirce_mixed_identities
    (J : Ideal A) [J.IsTwoSided] (hJ2 : J * J = ⊥)
    {ι : Type*} [DecidableEq ι]
    (e : ι → A)
    (he_mul : ∀ i j, e i * e j = if i = j then e i else 0)
    (φ : A →ₗ[F] A →ₗ[F] F)
    (hφ : ∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0)
    {i j : ι} (hij : i ≠ j)
    {z : A} (hzJ : z ∈ J)
    (hzi : e i * z = z) (hzj : z * e j = z)
    (s t : A)
    (hsi : e i * s = s) (hsi' : s * e i = s)
    (htj : e j * t = t) (htj' : t * e j = t) :
    φ s z = φ (e i) (s * z) ∧
      φ z t = φ (e i) (z * t) ∧
      φ z s = φ (e j) (s * z) ∧
      φ t z = φ (e j) (z * t) := by
  have he_orth : ∀ k l, k ≠ l → e k * e l = 0 := by
    intro k l hkl
    rw [he_mul k l]
    simp only [if_neg hkl]
  have hzsq : z * z = 0 := mul_eq_zero_of_mem_of_mul_eq_bot J hJ2 hzJ hzJ
  have hej_z : e j * z = 0 := by
    calc e j * z = e j * (e i * z) := by rw [hzi]
      _ = (e j * e i) * z := by rw [mul_assoc]
      _ = 0 := by rw [he_orth j i (Ne.symm hij), zero_mul]
  have hz_ei : z * e i = 0 := by
    calc z * e i = (z * e j) * e i := by rw [hzj]
      _ = z * (e j * e i) := by rw [mul_assoc]
      _ = 0 := by rw [he_orth j i (Ne.symm hij), mul_zero]
  have hej_s : e j * s = 0 := by
    calc e j * s = e j * (e i * s) := by rw [hsi]
      _ = (e j * e i) * s := by rw [mul_assoc]
      _ = 0 := by rw [he_orth j i (Ne.symm hij), zero_mul]
  have hs_ej : s * e j = 0 := by
    calc s * e j = (s * e i) * e j := by rw [hsi']
      _ = s * (e i * e j) := by rw [mul_assoc]
      _ = 0 := by rw [he_orth i j hij, mul_zero]
  have hei_t : e i * t = 0 := by
    calc e i * t = e i * (e j * t) := by rw [htj]
      _ = (e i * e j) * t := by rw [mul_assoc]
      _ = 0 := by rw [he_orth i j hij, zero_mul]
  have ht_ei : t * e i = 0 := by
    calc t * e i = (t * e j) * e i := by rw [htj']
      _ = t * (e j * e i) := by rw [mul_assoc]
      _ = 0 := by rw [he_orth j i (Ne.symm hij), mul_zero]
  have hz_s : z * s = 0 := by
    calc z * s = z * (e i * s) := by rw [hsi]
      _ = (z * e i) * s := by rw [mul_assoc]
      _ = 0 := by rw [hz_ei, zero_mul]
  have ht_z : t * z = 0 := by
    calc t * z = (t * e j) * z := by rw [htj']
      _ = t * (e j * z) := by rw [mul_assoc]
      _ = 0 := by rw [hej_z, mul_zero]
  have hsz_ei : e i * (s * z) = s * z := by rw [← mul_assoc, hsi]
  have hsz_ej : (s * z) * e j = s * z := by rw [mul_assoc, hzj]
  have hzt_ei : e i * (z * t) = z * t := by rw [← mul_assoc, hzi]
  have hzt_ej : (z * t) * e j = z * t := by rw [mul_assoc, htj']
  have hszJ : s * z ∈ J := J.mul_mem_left s hzJ
  have hztJ : z * t ∈ J := J.mul_mem_right t hzJ
  -- the two `swap` pairings for a `J_{ij}`-element `w`
  have hswap1 : ∀ w : A, w ∈ J → e i * w = w → w * e j = w →
      φ (e i) w = φ w (e j) := by
    intro w hwJ hwi hwj
    have hwsq : w * w = 0 := mul_eq_zero_of_mem_of_mul_eq_bot J hJ2 hwJ hwJ
    have hej_w : e j * w = 0 := by
      calc e j * w = e j * (e i * w) := by rw [hwi]
        _ = (e j * e i) * w := by rw [mul_assoc]
        _ = 0 := by rw [he_orth j i (Ne.symm hij), zero_mul]
    have hw_ei : w * e i = 0 := by
      calc w * e i = (w * e j) * e i := by rw [hwj]
        _ = w * (e j * e i) := by rw [mul_assoc]
        _ = 0 := by rw [he_orth j i (Ne.symm hij), mul_zero]
    have hp1 : (e i + w) * (e j - w) = 0 := by
      rw [mul_sub, add_mul, add_mul, he_orth i j hij, hwi, hwj, hwsq]
      noncomm_ring
    have hp2 : (e j - w) * (e i + w) = 0 := by
      rw [sub_mul, mul_add, mul_add, he_orth j i (Ne.symm hij), hej_w, hw_ei, hwsq]
      noncomm_ring
    have hzero := hφ (e i + w) (e j - w) hp1 hp2
    rw [phi_add_sub] at hzero
    have heij : φ (e i) (e j) = 0 :=
      hφ (e i) (e j) (he_orth i j hij) (he_orth j i (Ne.symm hij))
    have hwzero : φ w w = 0 := hφ w w hwsq hwsq
    rw [heij, hwzero] at hzero
    have hlin : φ (e i) w - φ w (e j) = 0 := by
      linear_combination -hzero
    exact sub_eq_zero.mp hlin
  have hswap2 : ∀ w : A, w ∈ J → e i * w = w → w * e j = w →
      φ w (e i) = φ (e j) w := by
    intro w hwJ hwi hwj
    have hwsq : w * w = 0 := mul_eq_zero_of_mem_of_mul_eq_bot J hJ2 hwJ hwJ
    have hej_w : e j * w = 0 := by
      calc e j * w = e j * (e i * w) := by rw [hwi]
        _ = (e j * e i) * w := by rw [mul_assoc]
        _ = 0 := by rw [he_orth j i (Ne.symm hij), zero_mul]
    have hw_ei : w * e i = 0 := by
      calc w * e i = (w * e j) * e i := by rw [hwj]
        _ = w * (e j * e i) := by rw [mul_assoc]
        _ = 0 := by rw [he_orth j i (Ne.symm hij), mul_zero]
    have hp1 : (e j + w) * (e i - w) = 0 := by
      rw [mul_sub, add_mul, add_mul, he_orth j i (Ne.symm hij), hej_w, hw_ei, hwsq]
      noncomm_ring
    have hp2 : (e i - w) * (e j + w) = 0 := by
      rw [sub_mul, mul_add, mul_add, he_orth i j hij, hwi, hwj, hwsq]
      noncomm_ring
    have hzero := hφ (e j + w) (e i - w) hp1 hp2
    rw [phi_add_sub] at hzero
    have heji : φ (e j) (e i) = 0 :=
      hφ (e j) (e i) (he_orth j i (Ne.symm hij)) (he_orth i j hij)
    have hwzero : φ w w = 0 := hφ w w hwsq hwsq
    rw [heji, hwzero] at hzero
    have hlin : φ w (e i) - φ (e j) w = 0 := by
      linear_combination hzero
    exact sub_eq_zero.mp hlin
  -- (1) `φ s z = φ (e i) (s * z)`
  have h1 : φ s z = φ (e i) (s * z) := by
    have hszz : (s * z) * z = 0 := by rw [mul_assoc, hzsq, mul_zero]
    have hzsz : z * (s * z) = 0 := by rw [← mul_assoc, hz_s, zero_mul]
    have hp1 : (s + s * z) * (e j - z) = 0 := by
      calc
        (s + s * z) * (e j - z)
            = s * e j - s * z + (s * z) * e j - (s * z) * z := by noncomm_ring
        _ = 0 := by rw [hs_ej, hsz_ej, hszz]; noncomm_ring
    have hp2 : (e j - z) * (s + s * z) = 0 := by
      have hejsz : e j * (s * z) = 0 := by rw [← mul_assoc, hej_s, zero_mul]
      calc
        (e j - z) * (s + s * z)
            = e j * s + e j * (s * z) - z * s - z * (s * z) := by noncomm_ring
        _ = 0 := by rw [hej_s, hejsz, hz_s, hzsz]; noncomm_ring
    have hzero := hφ (s + s * z) (e j - z) hp1 hp2
    rw [phi_add_sub] at hzero
    have hsej : φ s (e j) = 0 := hφ s (e j) hs_ej hej_s
    have hszzphi : φ (s * z) z = 0 := hφ (s * z) z hszz hzsz
    rw [hsej, hszzphi] at hzero
    have hlin : φ s z - φ (s * z) (e j) = 0 := by
      linear_combination -hzero
    rw [sub_eq_zero.mp hlin]
    exact (hswap1 (s * z) hszJ hsz_ei hsz_ej).symm
  -- (2) `φ z t = φ (e i) (z * t)`
  have h2 : φ z t = φ (e i) (z * t) := by
    have hzt2 : z * (z * t) = 0 := by rw [← mul_assoc, hzsq, zero_mul]
    have hztz : (z * t) * z = 0 := by rw [mul_assoc, ht_z, mul_zero]
    have hp1 : (e i + z) * (t - z * t) = 0 := by
      calc
        (e i + z) * (t - z * t)
            = e i * t - e i * (z * t) + z * t - z * (z * t) := by noncomm_ring
        _ = 0 := by rw [hei_t, hzt_ei, hzt2]; noncomm_ring
    have hp2 : (t - z * t) * (e i + z) = 0 := by
      have hzt_ei0 : (z * t) * e i = 0 := by rw [mul_assoc, ht_ei, mul_zero]
      calc
        (t - z * t) * (e i + z)
            = t * e i + t * z - (z * t) * e i - (z * t) * z := by noncomm_ring
        _ = 0 := by rw [ht_ei, ht_z, hzt_ei0, hztz]; noncomm_ring
    have hzero := hφ (e i + z) (t - z * t) hp1 hp2
    rw [phi_add_sub] at hzero
    have heit : φ (e i) t = 0 := hφ (e i) t hei_t ht_ei
    have hzzt : φ z (z * t) = 0 := hφ z (z * t) hzt2 hztz
    rw [heit, hzzt] at hzero
    have hlin : φ z t - φ (e i) (z * t) = 0 := by
      linear_combination hzero
    exact sub_eq_zero.mp hlin
  -- (3) `φ z s = φ (e j) (s * z)`
  have h3 : φ z s = φ (e j) (s * z) := by
    have hszz : (s * z) * z = 0 := by rw [mul_assoc, hzsq, mul_zero]
    have hzsz : z * (s * z) = 0 := by rw [← mul_assoc, hz_s, zero_mul]
    have hejsz : e j * (s * z) = 0 := by rw [← mul_assoc, hej_s, zero_mul]
    have hp1 : (e j + z) * (s - s * z) = 0 := by
      calc
        (e j + z) * (s - s * z)
            = e j * s - e j * (s * z) + z * s - z * (s * z) := by noncomm_ring
        _ = 0 := by rw [hej_s, hejsz, hz_s, hzsz]; noncomm_ring
    have hp2 : (s - s * z) * (e j + z) = 0 := by
      calc
        (s - s * z) * (e j + z)
            = s * e j + s * z - (s * z) * e j - (s * z) * z := by noncomm_ring
        _ = 0 := by rw [hs_ej, hsz_ej, hszz]; noncomm_ring
    have hzero := hφ (e j + z) (s - s * z) hp1 hp2
    rw [phi_add_sub] at hzero
    have hejs : φ (e j) s = 0 := hφ (e j) s hej_s hs_ej
    have hzszphi : φ z (s * z) = 0 := hφ z (s * z) hzsz hszz
    rw [hejs, hzszphi] at hzero
    have hlin : φ z s - φ (e j) (s * z) = 0 := by
      linear_combination hzero
    exact sub_eq_zero.mp hlin
  -- (4) `φ t z = φ (e j) (z * t)`
  have h4 : φ t z = φ (e j) (z * t) := by
    have hzt2 : z * (z * t) = 0 := by rw [← mul_assoc, hzsq, zero_mul]
    have hztz : (z * t) * z = 0 := by rw [mul_assoc, ht_z, mul_zero]
    have hp1 : (t - z * t) * (e i + z) = 0 := by
      have hzt_ei0 : (z * t) * e i = 0 := by rw [mul_assoc, ht_ei, mul_zero]
      calc
        (t - z * t) * (e i + z)
            = t * e i + t * z - (z * t) * e i - (z * t) * z := by noncomm_ring
        _ = 0 := by rw [ht_ei, ht_z, hzt_ei0, hztz]; noncomm_ring
    have hp2 : (e i + z) * (t - z * t) = 0 := by
      calc
        (e i + z) * (t - z * t)
            = e i * t - e i * (z * t) + z * t - z * (z * t) := by noncomm_ring
        _ = 0 := by rw [hei_t, hzt_ei, hzt2]; noncomm_ring
    have hzero := hφ (t - z * t) (e i + z) hp1 hp2
    rw [phi_sub_add] at hzero
    have htei : φ t (e i) = 0 := hφ t (e i) ht_ei hei_t
    have hztzphi : φ (z * t) z = 0 := hφ (z * t) z hztz hzt2
    rw [htei, hztzphi] at hzero
    have hlin : φ t z - φ (z * t) (e i) = 0 := by
      linear_combination hzero
    rw [sub_eq_zero.mp hlin]
    exact hswap2 (z * t) hztJ hzt_ei hzt_ej
  exact ⟨h1, h2, h3, h4⟩

end PaperDim8

end Zpd

namespace Zpd
namespace PaperDim8

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- Bilinear expansion of `φ` on finite sums. -/
lemma phi_sum_sum (φ : A →ₗ[F] A →ₗ[F] F) {κ μ : Type*} [Fintype κ] [Fintype μ]
    (a : κ → A) (b : μ → A) :
    φ (∑ u, a u) (∑ v, b v) = ∑ u, ∑ v, φ (a u) (b v) := by
  have h1 : φ (∑ u, a u) = ∑ u, φ (a u) :=
    map_sum (φ : A →ₗ[F] A →ₗ[F] F) (fun u => a u) Finset.univ
  rw [h1, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro u _
  exact map_sum (φ (a u)) (fun v => b v) Finset.univ

/-- Multiplicativity expansion for a linear functional on a product of sums. -/
lemma map_mul_sum_sum (τ : A →ₗ[F] F) {κ μ : Type*} [Fintype κ] [Fintype μ]
    (a : κ → A) (b : μ → A) :
    τ ((∑ u, a u) * (∑ v, b v)) = ∑ u, ∑ v, τ (a u * b v) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum]

/-- Product of two finite sums. -/
lemma sum_mul_sum_eq {κ μ : Type*} [Fintype κ] [Fintype μ]
    (a : κ → A) (b : μ → A) :
    (∑ u, a u) * (∑ v, b v) = ∑ u, ∑ v, a u * b v := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]

/-- Lemma `lem:mixed-pair` (Peirce-decomposition form): if `A = S ⊕ J`, `J² = 0`,
`S` is two-sided zero product determined with a complete orthogonal family of
block identities `e i`, all cross-block corners of `S` vanish, and all diagonal
corners `e i J e i` vanish, then `A` is two-sided zero product determined. -/
theorem lem_mixed_pair_conditional
    (S : Subalgebra F A) (J : Ideal A) [J.IsTwoSided]
    (hlift : ZpdPaper.IsSemisimpleLift F A S J)
    (hJ2 : J * J = ⊥)
    (hS2 : IsTwoSidedZPDAlgebra (K := F) (A := S))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → A)
    (he_mem : ∀ i, e i ∈ S)
    (he_sum : ∑ i, e i = 1)
    (he_mul : ∀ i j, e i * e j = if i = j then e i else 0)
    (he_cross : ∀ i j, i ≠ j → ∀ s ∈ S, e i * s * e j = 0)
    (he_diag : ∀ i, ∀ z ∈ J, e i * z * e i = 0) :
    IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  classical
  intro φ hφ
  -- complement data `A = S ⊕ J`
  let Jsub : Submodule F A := (J : Submodule A A).restrictScalars F
  have hcompl : IsCompl S.toSubmodule Jsub := IsCompl.of_eq hlift.2 hlift.1
  let projA : A →ₗ[F] A := S.toSubmodule.projection Jsub hcompl
  have hproj_mem : ∀ a : A, projA a ∈ S := fun a =>
    Submodule.projection_apply_mem hcompl a
  have hj_mem : ∀ a : A, a - projA a ∈ J := by
    intro a
    exact Submodule.sub_projection_mem hcompl a
  have hproj_self : ∀ s : A, s ∈ S → projA s = s := fun s hs =>
    Submodule.projection_apply_of_mem_left hcompl hs
  have hproj_eq_zero : ∀ z : A, z ∈ J → projA z = 0 := by
    intro z hz
    exact (Submodule.projection_apply_eq_zero_iff hcompl).mpr hz
  let projS : A →ₗ[F] S := projA.codRestrict S.toSubmodule (fun a => hproj_mem a)
  have hprojS_coe : ∀ a : A, (projS a : A) = projA a := fun a => rfl
  -- functionals `α, β` on `S`
  obtain ⟨α, β, hαβ⟩ := exists_alpha_beta_on_subalgebra S hS2 φ hφ
  -- Peirce components and the defect functionals on `J`
  let peirce (p q : ι) : A →ₗ[F] A :=
    (LinearMap.mulRight F (e q)).comp ((LinearMap.mulLeft F (e p)).comp LinearMap.id)
  have hpeirce_apply : ∀ (p q : ι) (a : A), peirce p q a = e p * a * e q :=
    fun p q a => rfl
  let τ1J : A →ₗ[F] F :=
    ∑ p : ι, ∑ q : ι,
      if p = q then (0 : A →ₗ[F] F) else (φ (e p)).comp (peirce p q)
  let τ2J : A →ₗ[F] F :=
    ∑ p : ι, ∑ q : ι,
      if p = q then (0 : A →ₗ[F] F) else (φ (e q)).comp (peirce p q)
  let τ1 : A →ₗ[F] F := (α.comp projS) + τ1J
  let τ2 : A →ₗ[F] F := (β.comp projS) + τ2J
  have he_orth : ∀ k l : ι, k ≠ l → e k * e l = 0 := by
    intro k l hkl
    rw [he_mul k l]
    simp only [if_neg hkl]
  have he_idem : ∀ k : ι, e k * e k = e k := by
    intro k
    rw [he_mul k k]
    simp only [if_true]
  -- `τ1J`, `τ2J` vanish on `S`
  have hτ1J_S : ∀ s : A, s ∈ S → τ1J s = 0 := by
    intro s hs
    change (∑ p : ι, ∑ q : ι,
      if p = q then (0 : A →ₗ[F] F) else (φ (e p)).comp (peirce p q)) s = 0
    rw [LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro p _
    rw [LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro q _
    by_cases hpq : p = q
    · simp only [hpq, if_true, LinearMap.zero_apply]
    · simp only [if_neg hpq, LinearMap.comp_apply, hpeirce_apply]
      rw [he_cross p q hpq s hs]
      exact map_zero _
  have hτ2J_S : ∀ s : A, s ∈ S → τ2J s = 0 := by
    intro s hs
    change (∑ p : ι, ∑ q : ι,
      if p = q then (0 : A →ₗ[F] F) else (φ (e q)).comp (peirce p q)) s = 0
    rw [LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro p _
    rw [LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro q _
    by_cases hpq : p = q
    · simp only [hpq, if_true, LinearMap.zero_apply]
    · simp only [if_neg hpq, LinearMap.comp_apply, hpeirce_apply]
      rw [he_cross p q hpq s hs]
      exact map_zero _
  -- evaluation of `τ1, τ2` on `S`
  have hprojS_of_mem : ∀ s : A, s ∈ S → (projS s : A) = s := by
    intro s hs
    rw [hprojS_coe, hproj_self s hs]
  have hτ1_S : ∀ s t : S, τ1 ((s : A) * (t : A)) = α (s * t) := by
    intro s t
    have hst_mem : (s : A) * (t : A) ∈ S := S.mul_mem s.property t.property
    have hproj : projS ((s : A) * (t : A)) = s * t := by
      apply Subtype.ext
      have h := hprojS_of_mem ((s : A) * (t : A)) hst_mem
      exact h
    change α (projS ((s : A) * (t : A))) + τ1J ((s : A) * (t : A)) = α (s * t)
    rw [hproj, hτ1J_S ((s : A) * (t : A)) hst_mem]
    simp only [add_zero]
  have hτ2_S : ∀ s t : S, τ2 ((t : A) * (s : A)) = β (t * s) := by
    intro s t
    have hts_mem : (t : A) * (s : A) ∈ S := S.mul_mem t.property s.property
    have hproj : projS ((t : A) * (s : A)) = t * s := by
      apply Subtype.ext
      exact hprojS_of_mem ((t : A) * (s : A)) hts_mem
    change β (projS ((t : A) * (s : A))) + τ2J ((t : A) * (s : A)) = β (t * s)
    rw [hproj, hτ2J_S ((t : A) * (s : A)) hts_mem]
    simp only [add_zero]
  -- evaluation of `τ1J`, `τ2J` on a Peirce block of `J`
  have hτ1J_peirce : ∀ {p q : ι}, p ≠ q → ∀ w : A, w ∈ J →
      e p * w = w → w * e q = w → τ1J w = φ (e p) w := by
    intro p q hpq w hwJ hwp hwq
    have hterm : ∀ i j : ι,
        e i * w * e j = if i = p then (if j = q then w else 0) else 0 := by
      intro i j
      by_cases hip : i = p
      · rw [if_pos hip]
        have hwp' : e i * w = w := by rw [hip]; exact hwp
        rw [hwp']
        by_cases hjq : j = q
        · rw [if_pos hjq, hjq]
          exact hwq
        · rw [if_neg hjq]
          calc
            w * e j = (w * e q) * e j := by rw [hwq]
            _ = w * (e q * e j) := by rw [mul_assoc]
            _ = 0 := by rw [he_orth q j (Ne.symm hjq), mul_zero]
      · rw [if_neg hip]
        have heiw : e i * w = 0 := by
          calc
            e i * w = e i * (e p * w) := by rw [hwp]
            _ = (e i * e p) * w := by rw [mul_assoc]
            _ = 0 := by rw [he_orth i p hip, zero_mul]
        rw [heiw, zero_mul]
    change (∑ i : ι, ∑ j : ι,
      if i = j then (0 : A →ₗ[F] F) else (φ (e i)).comp (peirce i j)) w = φ (e p) w
    rw [LinearMap.sum_apply]
    rw [Finset.sum_eq_single p]
    · rw [LinearMap.sum_apply]
      rw [Finset.sum_eq_single q]
      · simp only [if_neg hpq, LinearMap.comp_apply, hpeirce_apply, hwp, hwq]
      · intro j _ hjq
        by_cases hpj : p = j
        · subst hpj
          simp only [if_true, LinearMap.zero_apply]
        · simp only [if_neg hpj, LinearMap.comp_apply, hpeirce_apply, hterm p j]
          simp only [if_true, if_neg hjq, map_zero]
      · intro hq
        exact (hq (Finset.mem_univ q)).elim
    · intro i _ hip
      rw [LinearMap.sum_apply]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hij : i = j
      · subst hij
        simp only [if_true, LinearMap.zero_apply]
      · simp only [if_neg hij, LinearMap.comp_apply, hpeirce_apply, hterm i j]
        simp only [if_neg hip, map_zero]
    · intro hp
      exact (hp (Finset.mem_univ p)).elim
  have hτ2J_peirce : ∀ {p q : ι}, p ≠ q → ∀ w : A, w ∈ J →
      e p * w = w → w * e q = w → τ2J w = φ (e q) w := by
    intro p q hpq w hwJ hwp hwq
    have hterm : ∀ i j : ι,
        e i * w * e j = if i = p then (if j = q then w else 0) else 0 := by
      intro i j
      by_cases hip : i = p
      · rw [if_pos hip]
        have hwp' : e i * w = w := by rw [hip]; exact hwp
        rw [hwp']
        by_cases hjq : j = q
        · rw [if_pos hjq, hjq]
          exact hwq
        · rw [if_neg hjq]
          calc
            w * e j = (w * e q) * e j := by rw [hwq]
            _ = w * (e q * e j) := by rw [mul_assoc]
            _ = 0 := by rw [he_orth q j (Ne.symm hjq), mul_zero]
      · rw [if_neg hip]
        have heiw : e i * w = 0 := by
          calc
            e i * w = e i * (e p * w) := by rw [hwp]
            _ = (e i * e p) * w := by rw [mul_assoc]
            _ = 0 := by rw [he_orth i p hip, zero_mul]
        rw [heiw, zero_mul]
    change (∑ i : ι, ∑ j : ι,
      if i = j then (0 : A →ₗ[F] F) else (φ (e j)).comp (peirce i j)) w = φ (e q) w
    rw [LinearMap.sum_apply]
    rw [Finset.sum_eq_single p]
    · rw [LinearMap.sum_apply]
      rw [Finset.sum_eq_single q]
      · simp only [if_neg hpq, LinearMap.comp_apply, hpeirce_apply, hwp, hwq]
      · intro j _ hjq
        by_cases hpj : p = j
        · subst hpj
          simp only [if_true, LinearMap.zero_apply]
        · simp only [if_neg hpj, LinearMap.comp_apply, hpeirce_apply, hterm p j]
          simp only [if_true, if_neg hjq, map_zero]
      · intro hq
        exact (hq (Finset.mem_univ q)).elim
    · intro i _ hip
      rw [LinearMap.sum_apply]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hij : i = j
      · subst hij
        simp only [if_true, LinearMap.zero_apply]
      · simp only [if_neg hij, LinearMap.comp_apply, hpeirce_apply, hterm i j]
        simp only [if_neg hip, map_zero]
    · intro hp
      exact (hp (Finset.mem_univ p)).elim
  have hτ_eval_J : ∀ {p q : ι}, p ≠ q → ∀ w : A, w ∈ J →
      e p * w = w → w * e q = w →
      τ1 w = φ (e p) w ∧ τ2 w = φ (e q) w := by
    intro p q hpq w hwJ hwp hwq
    have hprojw : projS w = 0 := by
      apply Subtype.ext
      change projA w = 0
      exact hproj_eq_zero w hwJ
    constructor
    · change α (projS w) + τ1J w = φ (e p) w
      rw [hprojw, map_zero, zero_add]
      exact hτ1J_peirce hpq w hwJ hwp hwq
    · change β (projS w) + τ2J w = φ (e q) w
      rw [hprojw, map_zero, zero_add]
      exact hτ2J_peirce hpq w hwJ hwp hwq
  -- decomposition of `S` and `A` into Peirce components
  have hSdecomp : ∀ s : A, s ∈ S → s = ∑ i : ι, e i * s * e i := by
    intro s hs
    calc
      s = (1 : A) * s * 1 := by noncomm_ring
      _ = (∑ i : ι, e i) * s * (∑ k : ι, e k) := by rw [he_sum]
      _ = ∑ i : ι, ∑ k : ι, e i * s * e k := by
        rw [Finset.sum_mul, sum_mul_sum_eq]
      _ = ∑ i : ι, e i * s * e i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single i]
        · intro k _ hki
          exact he_cross i k (Ne.symm hki) s hs
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
  have hJdecomp : ∀ z : A, z ∈ J → z = ∑ i : ι, ∑ k : ι, e i * z * e k := by
    intro z hz
    calc
      z = (1 : A) * z * 1 := by noncomm_ring
      _ = (∑ i : ι, e i) * z * (∑ k : ι, e k) := by rw [he_sum]
      _ = ∑ i : ι, ∑ k : ι, e i * z * e k := by
        rw [Finset.sum_mul, sum_mul_sum_eq]
  let compS (i : ι) (a : A) : A := e i * projA a * e i
  let compJ (i k : ι) (a : A) : A := e i * (a - projA a) * e k
  let step (a : A) : ι ⊕ (ι × ι) → A
    | Sum.inl i => compS i a
    | Sum.inr ik => compJ ik.1 ik.2 a
  have hdecomp : ∀ a : A, a = ∑ u : ι ⊕ (ι × ι), step a u := by
    intro a
    have hs := hSdecomp (projA a) (hproj_mem a)
    have hj := hJdecomp (a - projA a) (hj_mem a)
    calc
      a = projA a + (a - projA a) := by abel
      _ = (∑ i : ι, e i * projA a * e i)
            + ∑ i : ι, ∑ k : ι, e i * (a - projA a) * e k :=
        congrArg₂ (fun x y => x + y) hs hj
      _ = ∑ u : ι ⊕ (ι × ι), step a u := by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hcompS_mem : ∀ (i : ι) (a : A), compS i a ∈ S := by
    intro i a
    exact S.mul_mem (S.mul_mem (he_mem i) (hproj_mem a)) (he_mem i)
  have hcompJ_mem : ∀ (i k : ι) (a : A), compJ i k a ∈ J := by
    intro i k a
    have h1 : e i * (a - projA a) ∈ J := J.mul_mem_left (e i) (hj_mem a)
    exact J.mul_mem_right (e k) h1
  have hcompS_left : ∀ (i : ι) (a : A), e i * compS i a = compS i a := by
    intro i a
    calc
      e i * compS i a = (e i * e i) * projA a * e i := by
        change e i * (e i * projA a * e i) = (e i * e i) * projA a * e i
        noncomm_ring
      _ = compS i a := by rw [he_idem i]
  have hcompS_right : ∀ (i : ι) (a : A), compS i a * e i = compS i a := by
    intro i a
    calc
      compS i a * e i = e i * projA a * (e i * e i) := by
        change e i * projA a * e i * e i = e i * projA a * (e i * e i)
        noncomm_ring
      _ = compS i a := by rw [he_idem i]
  have hcompJ_left : ∀ (i k : ι) (a : A), e i * compJ i k a = compJ i k a := by
    intro i k a
    calc
      e i * compJ i k a = (e i * e i) * (a - projA a) * e k := by
        change e i * (e i * (a - projA a) * e k)
            = (e i * e i) * (a - projA a) * e k
        noncomm_ring
      _ = compJ i k a := by rw [he_idem i]
  have hcompJ_right : ∀ (i k : ι) (a : A), compJ i k a * e k = compJ i k a := by
    intro i k a
    calc
      compJ i k a * e k = e i * (a - projA a) * (e k * e k) := by
        change e i * (a - projA a) * e k * e k
            = e i * (a - projA a) * (e k * e k)
        noncomm_ring
      _ = compJ i k a := by rw [he_idem k]
  -- bilinear defect form
  let ψ : A → A → F := fun x y => φ x y - τ1 (x * y) - τ2 (y * x)
  have hψ_decomp : ∀ x y : A, ψ x y = ∑ u, ∑ v, ψ (step x u) (step y v) := by
    intro x y
    have h1 : φ x y = ∑ u, ∑ v, φ (step x u) (step y v) := by
      conv_lhs => rw [hdecomp x, hdecomp y]
      exact phi_sum_sum φ (step x) (step y)
    have h2 : τ1 (x * y) = ∑ u, ∑ v, τ1 (step x u * step y v) := by
      conv_lhs => rw [hdecomp x, hdecomp y]
      exact map_mul_sum_sum τ1 (step x) (step y)
    have h3 : τ2 (y * x) = ∑ u, ∑ v, τ2 (step y v * step x u) := by
      conv_lhs => rw [hdecomp y, hdecomp x]
      rw [map_mul_sum_sum τ2 (step y) (step x), Finset.sum_comm]
    calc
      ψ x y = φ x y - τ1 (x * y) - τ2 (y * x) := rfl
      _ = (∑ u, ∑ v, φ (step x u) (step y v))
            - (∑ u, ∑ v, τ1 (step x u * step y v))
            - (∑ u, ∑ v, τ2 (step y v * step x u)) := by rw [h1, h2, h3]
      _ = ∑ u, ∑ v, ψ (step x u) (step y v) := by
        simp only [ψ, Finset.sum_sub_distrib]
  -- component-by-component verification
  have hSS : ∀ (i j : ι) (x y : A), ψ (compS i x) (compS j y) = 0 := by
    intro i j x y
    have hsS : compS i x ∈ S := hcompS_mem i x
    have htS : compS j y ∈ S := hcompS_mem j y
    have hstS : compS i x * compS j y ∈ S := S.mul_mem hsS htS
    have htsS : compS j y * compS i x ∈ S := S.mul_mem htS hsS
    have hφst : φ (compS i x) (compS j y) =
        α (⟨compS i x * compS j y, hstS⟩ : S) +
          β (⟨compS j y * compS i x, htsS⟩ : S) := by
      have h := hαβ (⟨compS i x, hsS⟩ : S) (⟨compS j y, htS⟩ : S)
      exact h
    have hτ1st : τ1 (compS i x * compS j y) =
        α (⟨compS i x * compS j y, hstS⟩ : S) := by
      have h := hτ1_S (⟨compS i x, hsS⟩ : S) (⟨compS j y, htS⟩ : S)
      exact h
    have hτ2ts : τ2 (compS j y * compS i x) =
        β (⟨compS j y * compS i x, htsS⟩ : S) := by
      have h := hτ2_S (⟨compS i x, hsS⟩ : S) (⟨compS j y, htS⟩ : S)
      exact h
    change φ (compS i x) (compS j y)
        - τ1 (compS i x * compS j y) - τ2 (compS j y * compS i x) = 0
    rw [hφst, hτ1st, hτ2ts]
    ring
  have hJJ : ∀ (p q r s : ι) (x y : A), ψ (compJ p q x) (compJ r s y) = 0 := by
    intro p q r s x y
    have hzJ : compJ p q x ∈ J := hcompJ_mem p q x
    have hwJ : compJ r s y ∈ J := hcompJ_mem r s y
    have hzw : compJ p q x * compJ r s y = 0 :=
      mul_eq_zero_of_mem_of_mul_eq_bot J hJ2 hzJ hwJ
    have hwz : compJ r s y * compJ p q x = 0 :=
      mul_eq_zero_of_mem_of_mul_eq_bot J hJ2 hwJ hzJ
    have hφzw : φ (compJ p q x) (compJ r s y) = 0 := hφ _ _ hzw hwz
    change φ (compJ p q x) (compJ r s y)
        - τ1 (compJ p q x * compJ r s y)
        - τ2 (compJ r s y * compJ p q x) = 0
    rw [hφzw, hzw, hwz, map_zero τ1, map_zero τ2]
    ring
  have hSJ : ∀ (i p q : ι) (x y : A), ψ (compS i x) (compJ p q y) = 0 := by
    intro i p q x y
    let s := compS i x
    let z := compJ p q y
    have hsS : s ∈ S := hcompS_mem i x
    have hsi : e i * s = s := hcompS_left i x
    have hsi' : s * e i = s := hcompS_right i x
    have hzJ : z ∈ J := hcompJ_mem p q y
    have hzp : e p * z = z := hcompJ_left p q y
    have hzq : z * e q = z := hcompJ_right p q y
    by_cases hpq : p = q
    · have hz0 : z = 0 := by
        change e p * (y - projA y) * e q = 0
        rw [← hpq]
        exact he_diag p (y - projA y) (hj_mem y)
      change ψ s z = 0
      rw [hz0]
      change φ s 0 - τ1 (s * 0) - τ2 (0 * s) = 0
      rw [map_zero (φ s), mul_zero, zero_mul, map_zero τ1, map_zero τ2]
      ring
    · by_cases hip : i = p
      · have hzi : e i * z = z := by rw [hip]; exact hzp
        have hiq : i ≠ q := by rw [hip]; exact hpq
        have hszJ : s * z ∈ J := J.mul_mem_left s hzJ
        have hsz_left : e i * (s * z) = s * z := by rw [← mul_assoc, hsi]
        have hsz_right : (s * z) * e q = s * z := by rw [mul_assoc, hzq]
        have hzs : z * s = 0 := by
          calc
            z * s = z * (e i * s) := by rw [hsi]
            _ = (z * e i) * s := (mul_assoc z (e i) s).symm
            _ = 0 := by
              have hzei : z * e i = 0 := by
                calc
                  z * e i = (z * e q) * e i := by rw [hzq]
                  _ = z * (e q * e i) := by rw [mul_assoc]
                  _ = 0 := by rw [he_orth q i (Ne.symm hiq), mul_zero]
              rw [hzei, zero_mul]
        obtain ⟨hpair, -, -, -⟩ := peirce_mixed_identities J hJ2 e he_mul φ hφ
          hiq hzJ hzi hzq s 0 hsi hsi' (by rw [mul_zero]) (by rw [zero_mul])
        have hτ1_val : τ1 (s * z) = φ (e i) (s * z) :=
          (hτ_eval_J hiq (s * z) hszJ hsz_left hsz_right).1
        change φ s z - τ1 (s * z) - τ2 (z * s) = 0
        rw [hpair, hτ1_val, hzs, map_zero τ2]
        ring
      · by_cases hqi : q = i
        · have hqs : e q * s = s := by rw [hqi]; exact hsi
          have hqs' : s * e q = s := by rw [hqi]; exact hsi'
          have hsz : s * z = 0 := by
            calc
              s * z = (s * e i) * z := by rw [hsi']
              _ = s * (e i * z) := by rw [mul_assoc]
              _ = 0 := by
                have hzei : e i * z = 0 := by
                  calc e i * z = e i * (e p * z) := by rw [hzp]
                    _ = (e i * e p) * z := by rw [mul_assoc]
                    _ = 0 := by rw [he_orth i p hip, zero_mul]
                rw [hzei, mul_zero]
          have hzsJ : z * s ∈ J := J.mul_mem_right s hzJ
          have hzs_left : e p * (z * s) = z * s := by rw [← mul_assoc, hzp]
          have hzs_right : (z * s) * e q = z * s := by rw [mul_assoc, hqs']
          obtain ⟨-, -, -, hpair⟩ := peirce_mixed_identities J hJ2 e he_mul φ hφ
            hpq hzJ hzp hzq 0 s (by rw [mul_zero]) (by rw [zero_mul]) hqs hqs'
          have hτ2_val : τ2 (z * s) = φ (e q) (z * s) :=
            (hτ_eval_J hpq (z * s) hzsJ hzs_left hzs_right).2
          change φ s z - τ1 (s * z) - τ2 (z * s) = 0
          rw [hpair, hsz, map_zero τ1, hτ2_val]
          ring
        · have hsz : s * z = 0 := by
            calc
              s * z = (s * e i) * z := by rw [hsi']
              _ = s * (e i * z) := by rw [mul_assoc]
              _ = 0 := by
                have hzei : e i * z = 0 := by
                  calc e i * z = e i * (e p * z) := by rw [hzp]
                    _ = (e i * e p) * z := by rw [mul_assoc]
                    _ = 0 := by rw [he_orth i p hip, zero_mul]
                rw [hzei, mul_zero]
          have hzs : z * s = 0 := by
            calc
              z * s = z * (e i * s) := by rw [hsi]
              _ = (z * e i) * s := (mul_assoc z (e i) s).symm
              _ = 0 := by
                have hzei : z * e i = 0 := by
                  calc z * e i = (z * e q) * e i := by rw [hzq]
                    _ = z * (e q * e i) := by rw [mul_assoc]
                    _ = 0 := by rw [he_orth q i hqi, mul_zero]
                rw [hzei, zero_mul]
          have hφ0 : φ s z = 0 := hφ s z hsz hzs
          change φ s z - τ1 (s * z) - τ2 (z * s) = 0
          rw [hφ0, hsz, hzs, map_zero τ1, map_zero τ2]
          ring
  have hJS : ∀ (p q j : ι) (x y : A), ψ (compJ p q x) (compS j y) = 0 := by
    intro p q j x y
    let z := compJ p q x
    let t := compS j y
    have hzJ : z ∈ J := hcompJ_mem p q x
    have hzp : e p * z = z := hcompJ_left p q x
    have hzq : z * e q = z := hcompJ_right p q x
    have htS : t ∈ S := hcompS_mem j y
    have htj : e j * t = t := hcompS_left j y
    have htj' : t * e j = t := hcompS_right j y
    by_cases hpq : p = q
    · have hz0 : z = 0 := by
        change e p * (x - projA x) * e q = 0
        rw [← hpq]
        exact he_diag p (x - projA x) (hj_mem x)
      change ψ z t = 0
      rw [hz0]
      change φ 0 t - τ1 (0 * t) - τ2 (t * 0) = 0
      rw [map_zero φ, LinearMap.zero_apply, mul_zero, zero_mul, map_zero τ1, map_zero τ2]
      ring
    · by_cases hqj : q = j
      · have hpj : p ≠ j := by rw [← hqj]; exact hpq
        have hqt : e q * t = t := by rw [hqj]; exact htj
        have hqt' : t * e q = t := by rw [hqj]; exact htj'
        have hztJ : z * t ∈ J := J.mul_mem_right t hzJ
        have hzt_left : e p * (z * t) = z * t := by rw [← mul_assoc, hzp]
        have hzt_right : (z * t) * e q = z * t := by rw [mul_assoc, hqt']
        have htz : t * z = 0 := by
          calc
            t * z = (t * e q) * z := by rw [hqt']
            _ = t * (e q * z) := by rw [mul_assoc]
            _ = 0 := by
              have heqz : e q * z = 0 := by
                calc e q * z = e q * (e p * z) := by rw [hzp]
                  _ = (e q * e p) * z := by rw [mul_assoc]
                  _ = 0 := by rw [he_orth q p (Ne.symm hpq), zero_mul]
              rw [heqz, mul_zero]
        obtain ⟨-, hpair, -, -⟩ := peirce_mixed_identities J hJ2 e he_mul φ hφ
          hpq hzJ hzp hzq 0 t (by rw [mul_zero]) (by rw [zero_mul]) hqt hqt'
        have hτ1_val : τ1 (z * t) = φ (e p) (z * t) :=
          (hτ_eval_J hpq (z * t) hztJ hzt_left hzt_right).1
        change φ z t - τ1 (z * t) - τ2 (t * z) = 0
        rw [hpair, hτ1_val, htz, map_zero τ2]
        ring
      · by_cases hpj : p = j
        · have hpt : e p * t = t := by rw [hpj]; exact htj
          have hpt' : t * e p = t := by rw [hpj]; exact htj'
          have heqt : e q * t = 0 := by
            calc
              e q * t = e q * (e j * t) := by rw [htj]
              _ = (e q * e j) * t := by rw [mul_assoc]
              _ = 0 := by rw [he_orth q j hqj, zero_mul]
          have hzt : z * t = 0 := by
            calc
              z * t = (z * e q) * t := by rw [hzq]
              _ = z * (e q * t) := by rw [mul_assoc]
              _ = 0 := by rw [heqt, mul_zero]
          have htzJ : t * z ∈ J := J.mul_mem_left t hzJ
          have htz_left : e p * (t * z) = t * z := by rw [← mul_assoc, hpt]
          have htz_right : (t * z) * e q = t * z := by rw [mul_assoc, hzq]
          obtain ⟨-, -, hpair, -⟩ := peirce_mixed_identities J hJ2 e he_mul φ hφ
            hpq hzJ hzp hzq t 0 hpt hpt' (by rw [mul_zero]) (by rw [zero_mul])
          have hτ2_val : τ2 (t * z) = φ (e q) (t * z) :=
            (hτ_eval_J hpq (t * z) htzJ htz_left htz_right).2
          change φ z t - τ1 (z * t) - τ2 (t * z) = 0
          rw [hpair, hzt, map_zero τ1, hτ2_val]
          ring
        · have hzt : z * t = 0 := by
            calc
              z * t = z * (e j * t) := by rw [htj]
              _ = (z * e j) * t := (mul_assoc z (e j) t).symm
              _ = 0 := by
                have hzej : z * e j = 0 := by
                  calc z * e j = (z * e q) * e j := by rw [hzq]
                    _ = z * (e q * e j) := by rw [mul_assoc]
                    _ = 0 := by rw [he_orth q j hqj, mul_zero]
                rw [hzej, zero_mul]
          have htz : t * z = 0 := by
            calc
              t * z = (t * e j) * z := by rw [htj']
              _ = t * (e j * z) := by rw [mul_assoc]
              _ = 0 := by
                have hejz : e j * z = 0 := by
                  calc e j * z = e j * (e p * z) := by rw [hzp]
                    _ = (e j * e p) * z := by rw [mul_assoc]
                    _ = 0 := by rw [he_orth j p (Ne.symm hpj), zero_mul]
                rw [hejz, mul_zero]
          have hφ0 : φ z t = 0 := hφ z t hzt htz
          change φ z t - τ1 (z * t) - τ2 (t * z) = 0
          rw [hφ0, hzt, htz, map_zero τ1, map_zero τ2]
          ring
  refine ⟨τ1, τ2, ?_⟩
  intro x y
  have hψxy : ψ x y = 0 := by
    rw [hψ_decomp x y]
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    cases u with
    | inl i =>
      cases v with
      | inl j => exact hSS i j x y
      | inr pq => exact hSJ i pq.1 pq.2 x y
    | inr pq =>
      cases v with
      | inl j => exact hJS pq.1 pq.2 j x y
      | inr rs => exact hJJ pq.1 pq.2 rs.1 rs.2 x y
  change φ x y = τ1 (x * y) + τ2 (y * x)
  linear_combination hψxy

end PaperDim8
end Zpd

namespace Zpd
namespace PaperDim8

/-- Two-sided zero product determination is invariant under an `F`-algebra
equivalence. -/
theorem isTwoSidedZPDAlgebra_of_algEquiv_bridge
    {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (e : A ≃ₐ[F] B)
    (h : Zpd.IsTwoSidedZPDAlgebra (K := F) (A := A)) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := B) := by
  intro φ hφ
  let φA : A →ₗ[F] A →ₗ[F] F :=
    LinearMap.mk₂ F (fun x y => φ (e x) (e y))
      (by intro x₁ x₂ y; simp only [map_add, LinearMap.add_apply])
      (by intro c x y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (by intro x y₁ y₂; simp only [map_add])
      (by intro c x y; simp only [map_smul, smul_eq_mul])
  have hφA : ∀ x y : A, x * y = 0 → y * x = 0 → φA x y = 0 := by
    intro x y hxy hyx
    refine hφ (e x) (e y) ?_ ?_
    · rw [← map_mul, hxy, map_zero]
    · rw [← map_mul, hyx, map_zero]
  obtain ⟨τ1, τ2, hτ⟩ := h φA hφA
  refine ⟨τ1.comp e.symm.toLinearMap, τ2.comp e.symm.toLinearMap, ?_⟩
  intro x' y'
  have hx : e (e.symm x') = x' := e.apply_symm_apply x'
  have hy : e (e.symm y') = y' := e.apply_symm_apply y'
  have hval : φA (e.symm x') (e.symm y') = φ x' y' := by
    simp only [φA, LinearMap.mk₂_apply, hx, hy]
  have hmul1 : e.symm (x' * y') = e.symm x' * e.symm y' := map_mul e.symm x' y'
  have hmul2 : e.symm (y' * x') = e.symm y' * e.symm x' := map_mul e.symm y' x'
  have hstep := hτ (e.symm x') (e.symm y')
  rw [hval] at hstep
  change φ x' y' = τ1 (e.symm (x' * y')) + τ2 (e.symm (y' * x'))
  rw [hmul1, hmul2]
  exact hstep

/-- A split semisimple algebra of the form `∏ᵢ M_{nᵢ}(F)` (`nᵢ ≥ 1`) is
two-sided zero product determined. -/
theorem splitSemisimple_isTwoSidedZPDAlgebra
    {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i) :
    Zpd.IsTwoSidedZPDAlgebra (K := F)
      (A := Π i, Matrix (Fin (n i)) (Fin (n i)) F) :=
  Zpd.MixedAux.pi_matrix_isTwoSidedZPDAlgebra_field n hn

/-- Lemma `lem:mixed-pair` for split semisimple `S`: if `A = S ⊕ J` with `J²=0`,
`S` split semisimple (some `∏ᵢ M_{nᵢ}(F)`, `nᵢ ≥ 1`), block identities `eᵢ` of the
blocks of `S`, and every diagonal corner `eᵢ J eᵢ` vanishes, then `A` is
two-sided zero product determined. -/
theorem lem_mixed_pair_split
    {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (S : Subalgebra F A) (J : Ideal A) [J.IsTwoSided]
    (hlift : ZpdPaper.IsSemisimpleLift F A S J)
    (hJ2 : J * J = ⊥)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i)
    (hequiv : Nonempty (S ≃ₐ[F] Π i, Matrix (Fin (n i)) (Fin (n i)) F))
    (e : ι → A)
    (he_mem : ∀ i, e i ∈ S)
    (he_sum : ∑ i, e i = 1)
    (he_mul : ∀ i j, e i * e j = if i = j then e i else 0)
    (he_cross : ∀ i j, i ≠ j → ∀ s ∈ S, e i * s * e j = 0)
    (he_diag : ∀ i, ∀ z ∈ J, e i * z * e i = 0) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  have hS2 : Zpd.IsTwoSidedZPDAlgebra (K := F) (A := S) := by
    obtain ⟨eqS⟩ := hequiv
    exact isTwoSidedZPDAlgebra_of_algEquiv_bridge eqS.symm
      (splitSemisimple_isTwoSidedZPDAlgebra n hn)
  exact lem_mixed_pair_conditional S J hlift hJ2 hS2 e he_mem he_sum he_mul
    he_cross he_diag

end PaperDim8
end Zpd
