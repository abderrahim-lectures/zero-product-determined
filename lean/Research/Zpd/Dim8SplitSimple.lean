import Research.Zpd.Dim8NonSplit
import Research.Zpd.Dim8Derivation
import Research.Zpd.ZadSimple

/-!
# Complete split-simple case of `thm:simple-separable`

This single-file package combines the prior derivation-obstruction candidate
`Dim8DerivObstruction.lean` (nonseparable `K/F` implies `M_n(K)` is not
two-sided zero product determined) with `MatrixSeparableZPD.lean` (separable
`K/F` implies `M_n(K)` is two-sided zero product determined).  For every
finite-dimensional field extension `K/F` and every `n ≥ 2` it gives the
equivalence

`M_n(K)` is 2-zpd over `F`  ↔  `K/F` is separable.

For `K = F` this says `M_n(F)` is 2-zpd for every `n ≥ 2`.
-/


/-!
# Matrix algebras over finite separable field extensions are two-sided ZPD

This module generalizes the separable direction of `prop:simple` from
quadratic extensions and `2 × 2` matrices to arbitrary finite-dimensional
separable field extensions `K/F` and arbitrary matrix sizes `n ≥ 2`.

The proof uses the trace-dual basis of `K/F`, builds the separability
idempotent `∑_{k,r} E_{r r₀}(b_k) ⊗ E_{r₀ r}(b'_k)` of `M_n(K)` over `F`,
and applies the general separability-idempotent criterion of Bajuk--Brešar.
Combined with the prior candidate `Dim8DerivObstruction.lean` (nonseparable
`K/F` implies `M_n(K)` is not 2-zpd), this yields the split simple case of
`thm:simple-separable` for every `n ≥ 2`.
-/

open scoped TensorProduct
open LinearMap Matrix

set_option linter.unusedSectionVars false

namespace Zpd
namespace SplitSimpleAux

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

section GeneralFieldTrace

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [Algebra.IsSeparable F K]

/-- The coordinate of `x` in a basis `b` equals the trace pairing of `x` with
the trace-dual basis element. -/
lemma repr_eq_trace_mul_traceDual {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F K)
    (x : K) (k : ι) :
    b.repr x k = Algebra.trace F K (x * b.traceDual k) := by
  have hx : x = ∑ j, b.repr x j • b j := (b.sum_repr x).symm
  conv_rhs => rw [hx]
  rw [Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul]
  rw [Finset.sum_eq_single k]
  · rw [Module.Basis.trace_mul_traceDual]
    simp only [if_true, smul_eq_mul, mul_one]
  · intro j _ hjk
    rw [Module.Basis.trace_mul_traceDual]
    simp only [if_neg hjk, smul_eq_mul, zero_mul, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- The coordinate of `x` in the trace-dual basis equals the trace pairing of
`x` with the original basis element. -/
lemma traceDual_repr_eq_trace_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F K)
    (x : K) (k : ι) :
    b.traceDual.repr x k = Algebra.trace F K (x * b k) := by
  have h := repr_eq_trace_mul_traceDual b.traceDual x k
  rw [Module.Basis.traceDual_traceDual] at h
  exact h

/-- Matrix entries of multiplication by `x` in the trace-dual basis match the
entries in the original basis. -/
lemma traceDual_mul_repr_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F K)
    (x : K) (p q : ι) :
    b.repr (x * b q) p = b.traceDual.repr (b.traceDual p * x) q := by
  rw [repr_eq_trace_mul_traceDual b (x * b q) p,
    traceDual_repr_eq_trace_mul b (b.traceDual p * x) q]
  congr 1
  ring

/-- Field-level separability identity for the trace-dual basis: twisting by `x`
on the left is the same as twisting by `x` on the right. -/
lemma traceDual_twist_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F K) (x : K) :
    (∑ k : ι, (x * b k) ⊗ₜ[F] (b.traceDual k)) =
      ∑ k : ι, b k ⊗ₜ[F] (b.traceDual k * x) := by
  let B := Module.Basis.tensorProduct b b.traceDual
  apply B.repr.injective
  apply Finsupp.ext
  rintro ⟨p, q⟩
  rw [map_sum, map_sum]
  have hL : (∑ k : ι, B.repr ((x * b k) ⊗ₜ[F] (b.traceDual k))) (p, q) =
      ∑ k : ι, (B.repr ((x * b k) ⊗ₜ[F] (b.traceDual k))) (p, q) := by
    rw [← Finsupp.applyAddHom_apply (p, q)
      (∑ k : ι, B.repr ((x * b k) ⊗ₜ[F] (b.traceDual k)))]
    exact map_sum (Finsupp.applyAddHom (p, q) : (ι × ι →₀ F) →+ F)
      (fun k => B.repr ((x * b k) ⊗ₜ[F] (b.traceDual k))) Finset.univ
  have hR : (∑ k : ι, B.repr (b k ⊗ₜ[F] (b.traceDual k * x))) (p, q) =
      ∑ k : ι, (B.repr (b k ⊗ₜ[F] (b.traceDual k * x))) (p, q) := by
    rw [← Finsupp.applyAddHom_apply (p, q)
      (∑ k : ι, B.repr (b k ⊗ₜ[F] (b.traceDual k * x)))]
    exact map_sum (Finsupp.applyAddHom (p, q) : (ι × ι →₀ F) →+ F)
      (fun k => B.repr (b k ⊗ₜ[F] (b.traceDual k * x))) Finset.univ
  rw [hL, hR]
  dsimp only [B]
  simp only [Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  have hLsum : (∑ k : ι, (if q = k then (1 : F) else 0) * b.repr (x * b k) p) =
      b.repr (x * b q) p := by
    rw [Finset.sum_eq_single_of_mem (a := q) (Finset.mem_univ q)]
    · simp only [if_true, one_mul]
    · intro k _ hk
      simp only [if_neg (Ne.symm hk), zero_mul]
  have hRsum : (∑ k : ι, b.traceDual.repr (b.traceDual k * x) q *
        (if p = k then (1 : F) else 0)) =
      b.traceDual.repr (b.traceDual p * x) q := by
    rw [Finset.sum_eq_single_of_mem (a := p) (Finset.mem_univ p)]
    · simp only [if_true, mul_one]
    · intro k _ hk
      simp only [if_neg (Ne.symm hk), mul_zero]
  rw [hLsum, hRsum]
  exact traceDual_mul_repr_eq b x p q

/-- Field-level separability identity: `∑ bᵢ * bᵢ' = 1` for a trace-dual basis. -/
lemma sum_mul_traceDual_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F K) :
    ∑ k : ι, b k * b.traceDual k = 1 := by
  have htr : ∀ z : K, Algebra.trace F K ((∑ k : ι, b k * b.traceDual k) * z) =
      ∑ k : ι, b.repr (z * b k) k := by
    intro z
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [repr_eq_trace_mul_traceDual b (z * b k) k]
    congr 1
    ring
  have htrz : ∀ z : K, Algebra.trace F K z = ∑ k : ι, b.repr (z * b k) k := by
    intro z
    rw [Algebra.trace_eq_matrix_trace b z, Matrix.trace]
    simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have hzero : ∀ z : K, Algebra.trace F K ((∑ k : ι, b k * b.traceDual k) * z) =
      Algebra.trace F K z := by
    intro z
    rw [htr z, ← htrz z]
  have hsub : ∀ z : K,
      Algebra.trace F K (((∑ k : ι, b k * b.traceDual k) - 1) * z) = 0 := by
    intro z
    rw [sub_mul, one_mul, map_sub, hzero z, sub_self]
  have hw : (∑ k : ι, b k * b.traceDual k) - 1 = 0 := by
    apply (traceForm_nondegenerate F K).1
    intro z
    rw [Algebra.traceForm_apply]
    exact hsub z
  exact sub_eq_zero.mp hw

end GeneralFieldTrace



section MatrixSeparabilityExtension

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [Algebra.IsSeparable F K]

/-- `X * E_{j r}(c)` is the sum of the matrix units in column `r` carrying the
entries `X a j * c` of column `j` of `X`. -/
lemma mul_single_eq_sum_single_col_K {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix κ κ K) (j r : κ) (c : K) :
    X * Matrix.single j r c =
      ∑ a : κ, Matrix.single a r (X a j * c) := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases hbr : b = r
  · subst b
    rw [Matrix.mul_single_apply_same]
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.single_apply, and_self, if_true]
    · intro a' _ ha'
      rw [Matrix.single_apply]
      rw [if_neg]
      intro h
      exact ha' h.1
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · rw [Matrix.mul_single_apply_of_ne c j r a b hbr]
    symm
    apply Finset.sum_eq_zero
    intro a' _
    rw [Matrix.single_apply]
    rw [if_neg]
    intro h
    exact hbr h.2.symm

/-- `E_{r j}(c) * X` is the sum of the matrix units in row `r` carrying the
entries `c * X j b` of row `j` of `X`. -/
lemma single_mul_eq_sum_single_row_K {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix κ κ K) (j r : κ) (c : K) :
    Matrix.single r j c * X =
      ∑ b : κ, Matrix.single r b (c * X j b) := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases har : a = r
  · subst a
    rw [Matrix.single_mul_apply_same]
    rw [Finset.sum_eq_single b]
    · simp only [Matrix.single_apply, and_self, if_true]
    · intro b' _ hb'
      rw [Matrix.single_apply]
      rw [if_neg]
      intro h
      exact hb' h.2
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  · rw [Matrix.single_mul_apply_of_ne c r j a b har]
    symm
    apply Finset.sum_eq_zero
    intro b' _
    rw [Matrix.single_apply]
    rw [if_neg]
    intro h
    exact har h.1.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- First factor `pᵢ = E_{r, r₀}(b_k)` of the matrix separability idempotent
over `F`. -/
noncomputable def sepP (b : Module.Basis ι F K) (r0 : κ) (i : ι × κ) :
    Matrix κ κ K :=
  Matrix.single i.2 r0 (b i.1)

/-- Second factor `qᵢ = E_{r₀, r}(b'_k)` of the matrix separability idempotent
over `F`. -/
noncomputable def sepQ (b : Module.Basis ι F K) (r0 : κ) (i : ι × κ) :
    Matrix κ κ K :=
  Matrix.single r0 i.2 (b.traceDual i.1)

/-- The product of the two factors of the matrix separability idempotent sums
to the identity matrix. -/
lemma sepP_mul_sepQ_sum (b : Module.Basis ι F K) (r0 : κ) :
    ∑ i : ι × κ, sepP b r0 i * sepQ b r0 i = 1 := by
  rw [Fintype.sum_prod_type]
  have hstep : ∀ k : ι, ∑ r : κ, sepP b r0 (k, r) * sepQ b r0 (k, r) =
      ∑ r : κ, Matrix.single r r (b k * b.traceDual k) := by
    intro k
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [sepP, sepQ]
    rw [Matrix.single_mul_single_same]
  simp only [hstep]
  rw [Finset.sum_comm]
  have hcol : ∀ r : κ, ∑ k : ι, Matrix.single r r (b k * b.traceDual k) =
      Matrix.single r r (∑ k : ι, b k * b.traceDual k) := by
    intro r
    exact (map_sum (Matrix.singleAddMonoidHom r r)
      (fun k => b k * b.traceDual k) Finset.univ).symm
  simp only [hcol, sum_mul_traceDual_eq_one]
  exact Matrix.sum_single_one

/-- Twist relation for the matrix separability idempotent over `F`:
`∑ (X pᵢ) ⊗ qᵢ = ∑ pᵢ ⊗ (qᵢ X)` for every `X ∈ M_n(K)`. -/
lemma sepP_twist (b : Module.Basis ι F K) (r0 : κ)
    (X : Matrix κ κ K) :
    (∑ i : ι × κ, (X * sepP b r0 i) ⊗ₜ[F] sepQ b r0 i) =
      ∑ i : ι × κ, sepP b r0 i ⊗ₜ[F] (sepQ b r0 i * X) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hLexpand : ∀ k : ι, ∀ r : κ,
      (X * sepP b r0 (k, r)) ⊗ₜ[F] sepQ b r0 (k, r) =
        ∑ p : κ, Matrix.single p r0 (X p r * b k) ⊗ₜ[F]
          Matrix.single r0 r (b.traceDual k) := by
    intro k r
    simp only [sepP, sepQ]
    rw [mul_single_eq_sum_single_col_K X r r0 (b k)]
    exact TensorProduct.sum_tmul Finset.univ
      (fun p : κ => Matrix.single p r0 (X p r * b k))
      (Matrix.single r0 r (b.traceDual k))
  have hRexpand : ∀ k : ι, ∀ r : κ,
      sepP b r0 (k, r) ⊗ₜ[F] (sepQ b r0 (k, r) * X) =
        ∑ q : κ, Matrix.single r r0 (b k) ⊗ₜ[F]
          Matrix.single r0 q (b.traceDual k * X r q) := by
    intro k r
    simp only [sepP, sepQ]
    rw [single_mul_eq_sum_single_row_K X r r0 (b.traceDual k)]
    exact TensorProduct.tmul_sum (Matrix.single r r0 (b k)) Finset.univ
      (fun q : κ => Matrix.single r0 q (b.traceDual k * X r q))
  simp only [hLexpand, hRexpand]
  have hLreorder :
      (∑ k : ι, ∑ r : κ, ∑ p : κ,
        Matrix.single p r0 (X p r * b k) ⊗ₜ[F]
          Matrix.single r0 r (b.traceDual k)) =
      (∑ p : κ, ∑ r : κ, ∑ k : ι,
        Matrix.single p r0 (X p r * b k) ⊗ₜ[F]
          Matrix.single r0 r (b.traceDual k)) := by
    calc
      (∑ k : ι, ∑ r : κ, ∑ p : κ,
          Matrix.single p r0 (X p r * b k) ⊗ₜ[F]
            Matrix.single r0 r (b.traceDual k))
          = ∑ k : ι, ∑ p : κ, ∑ r : κ,
              Matrix.single p r0 (X p r * b k) ⊗ₜ[F]
                Matrix.single r0 r (b.traceDual k) := by
            refine Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
        _ = ∑ p : κ, ∑ k : ι, ∑ r : κ,
              Matrix.single p r0 (X p r * b k) ⊗ₜ[F]
                Matrix.single r0 r (b.traceDual k) := by
            rw [Finset.sum_comm]
        _ = ∑ p : κ, ∑ r : κ, ∑ k : ι,
              Matrix.single p r0 (X p r * b k) ⊗ₜ[F]
                Matrix.single r0 r (b.traceDual k) := by
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
  have hRreorder :
      (∑ k : ι, ∑ r : κ, ∑ q : κ,
        Matrix.single r r0 (b k) ⊗ₜ[F]
          Matrix.single r0 q (b.traceDual k * X r q)) =
      (∑ p : κ, ∑ r : κ, ∑ k : ι,
        Matrix.single p r0 (b k) ⊗ₜ[F]
          Matrix.single r0 r (b.traceDual k * X p r)) := by
    calc
      (∑ k : ι, ∑ r : κ, ∑ q : κ,
          Matrix.single r r0 (b k) ⊗ₜ[F]
            Matrix.single r0 q (b.traceDual k * X r q))
          = ∑ k : ι, ∑ p : κ, ∑ r : κ,
              Matrix.single p r0 (b k) ⊗ₜ[F]
                Matrix.single r0 r (b.traceDual k * X p r) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.sum_comm]
        _ = ∑ p : κ, ∑ k : ι, ∑ r : κ,
              Matrix.single p r0 (b k) ⊗ₜ[F]
                Matrix.single r0 r (b.traceDual k * X p r) := by
            rw [Finset.sum_comm]
        _ = ∑ p : κ, ∑ r : κ, ∑ k : ι,
              Matrix.single p r0 (b k) ⊗ₜ[F]
                Matrix.single r0 r (b.traceDual k * X p r) := by
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
  rw [hLreorder, hRreorder]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ => ?_))
  have hfield := traceDual_twist_sum b (X p r)
  have hmap := congrArg
    (TensorProduct.map (Matrix.singleLinearMap F p r0)
      (Matrix.singleLinearMap F r0 r))
    hfield
  simpa only [map_sum, TensorProduct.map_tmul, Matrix.singleLinearMap_apply] using hmap

/-- Every matrix algebra `M_n(K)` (`n ≥ 2`) over a finite separable field
extension `K/F` is two-sided zero product determined over `F`. -/
theorem matrix_isTwoSidedZPDAlgebra_of_isSeparable
    {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K]
    {n : ℕ} (hn : 2 ≤ n) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin n) (Fin n) K) := by
  classical
  let b : Module.Basis (Fin (Module.finrank F K)) F K := Module.finBasis F K
  have hpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hn
  let r0 : Fin n := ⟨0, hpos⟩
  have hzpd : Zpd.IsZPDAlgebra (K := F) (A := Matrix (Fin n) (Fin n) K) :=
    Zpd.isZPD_of_generatedByIdempotents
      (Zpd.Zad.matrix_generatedByIdempotents_division (K := F) (D := K) hn)
  exact isTwoSidedZPDAlgebra_of_separabilityIdempotent hzpd
    (sepP b r0) (sepQ b r0) (sepP_mul_sepQ_sum b r0) (sepP_twist b r0)

end MatrixSeparabilityExtension

end SplitSimpleAux
end Zpd


/-!
# Derivation obstruction for two-sided zpd algebras

Bajuk--Brešar (2022), Theorem 3.3 / Corollary 3.4 and the key step in the
converse direction of Theorem 4.1: if `A` is a two-sided zero product
determined algebra, then the image of every derivation `δ : A → A` is
contained in the linear span of the square-zero elements of `A`.

This file also derives a concrete consequence for `M₂(K)` when a finite field
extension `K/F` is not separable: a nonzero `F`-derivation of `K` yields an
entrywise derivation of `M₂(K)` whose image contains a matrix with nonzero
trace, while every square-zero matrix has trace zero, so `M₂(K)` is not 2-zpd.
-/

open scoped TensorProduct
open Zpd

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Zpd
namespace SplitBB22

universe u v

/-! ## The general derivation obstruction -/

section General

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- The `F`-linear span of the square-zero elements of `A`. -/
noncomputable def squareZeroSpan (F A : Type*) [Field F] [Ring A] [Algebra F A] :
    Submodule F A :=
  Submodule.span F {x : A | x * x = 0}

/-- Every square-zero element belongs to `squareZeroSpan`. -/
lemma mem_squareZeroSpan_of_sq_eq_zero {x : A} (hx : x * x = 0) :
    x ∈ squareZeroSpan F A :=
  Submodule.subset_span hx

/-- An `F`-derivation of `A`, viewed as an `F`-linear endomorphism satisfying the
Leibniz rule `δ (xy) = δ x * y + x * δ y`. -/
def IsDerivation (δ : A →ₗ[F] A) : Prop :=
  ∀ x y : A, δ (x * y) = δ x * y + x * δ y

/-- A derivation sends `1` to `0`. -/
lemma IsDerivation.map_one_eq_zero {δ : A →ₗ[F] A} (hδ : IsDerivation δ) :
    δ 1 = 0 := by
  have h := hδ 1 1
  simp only [one_mul, mul_one] at h
  have h' : δ 1 + 0 = δ 1 + δ 1 := by
    rw [add_zero]
    exact h
  exact (add_left_cancel h').symm

/-- If `x * y = 0` and `y * x = 0`, then `x * δ y` is square-zero. -/
lemma sq_eq_zero_mul_deriv {δ : A →ₗ[F] A} (hδ : IsDerivation δ)
    {x y : A} (hxy : x * y = 0) (hyx : y * x = 0) :
    (x * δ y) * (x * δ y) = 0 := by
  have h0 : δ (x * y) = 0 := by rw [hxy, map_zero]
  have h1 : δ x * y + x * δ y = 0 := by
    rw [← hδ x y, h0]
  have h2 : (δ x * y + x * δ y) * x = 0 := by rw [h1, zero_mul]
  have hleft : (δ x * y) * x = 0 := by rw [mul_assoc, hyx, mul_zero]
  rw [add_mul, hleft, zero_add] at h2
  calc (x * δ y) * (x * δ y) = ((x * δ y) * x) * δ y :=
      (mul_assoc (x * δ y) x (δ y)).symm
    _ = 0 := by rw [h2, zero_mul]

/-- The linear map `A ⊗_F A → A`, `x ⊗ y ↦ x * δ y`. -/
noncomputable def derivTensorMap (δ : A →ₗ[F] A) : A ⊗[F] A →ₗ[F] A :=
  TensorProduct.lift
    (LinearMap.mk₂ F (fun x y : A => x * δ y)
      (by intro x₁ x₂ y; rw [add_mul])
      (by intro c x y; exact Algebra.smul_mul_assoc c x (δ y))
      (by intro x y₁ y₂; rw [map_add, mul_add])
      (by intro c x y; rw [map_smul, Algebra.mul_smul_comm]))

/-- `derivTensorMap δ` on pure tensors. -/
@[simp]
lemma derivTensorMap_tmul (δ : A →ₗ[F] A) (x y : A) :
    derivTensorMap δ (x ⊗ₜ[F] y) = x * δ y := by
  simp [derivTensorMap]

/-- `derivTensorMap δ` maps `W_0(A)` into the span of square-zero elements. -/
lemma derivTensorMap_mem_squareZeroSpan {δ : A →ₗ[F] A} (hδ : IsDerivation δ)
    {z : A ⊗[F] A} (hz : z ∈ ZpdPaper.W0 F A) :
    derivTensorMap δ z ∈ squareZeroSpan F A := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro t ⟨x, y, hxy, hyx, rfl⟩
    rw [derivTensorMap_tmul]
    exact mem_squareZeroSpan_of_sq_eq_zero (sq_eq_zero_mul_deriv hδ hxy hyx)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

/-- Bajuk--Brešar (2022), Corollary 3.4: in a two-sided zpd algebra, the image
of every derivation is contained in the linear span of the square-zero
elements.

Indeed `1 ⊗ w - w ⊗ 1` lies in `W_0(A) = ker T_A`; applying
`x ⊗ y ↦ x * δ y` (which sends every generator `x ⊗ y` with `xy = yx = 0` to
the square-zero element `x * δ y`) gives `δ w`. -/
theorem derivation_mem_squareZeroSpan_of_isTwoSidedZPD
    (hA : IsTwoSidedZPDAlgebra (K := F) (A := A))
    {δ : A →ₗ[F] A} (hδ : IsDerivation δ) (w : A) :
    δ w ∈ squareZeroSpan F A := by
  have hker : ZpdPaper.W0 F A = LinearMap.ker (ZpdPaper.TA F A) :=
    (ZpdPaper.lem_two_sided_criterion (F := F) (A := A)).mp hA
  have hmem : (1 : A) ⊗ₜ[F] w - w ⊗ₜ[F] (1 : A) ∈ ZpdPaper.W0 F A := by
    rw [hker, LinearMap.mem_ker, map_sub, ZpdPaper.TA_tmul, ZpdPaper.TA_tmul,
      one_mul, mul_one]
    exact sub_self (w, w)
  have hz := derivTensorMap_mem_squareZeroSpan (F := F) (A := A) hδ hmem
  have hval : derivTensorMap δ ((1 : A) ⊗ₜ[F] w - w ⊗ₜ[F] (1 : A)) = δ w := by
    rw [map_sub, derivTensorMap_tmul, derivTensorMap_tmul, hδ.map_one_eq_zero,
      one_mul, mul_zero, sub_zero]
  rwa [hval] at hz

/-- Contrapositive form: a derivation with an image value outside the span of
square-zero elements witnesses failure of the two-sided zpd property. -/
theorem not_isTwoSidedZPD_of_derivation_not_mem
    {δ : A →ₗ[F] A} (hδ : IsDerivation δ) {a : A}
    (ha : δ a ∉ squareZeroSpan F A) :
    ¬ IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  intro hA
  exact ha (derivation_mem_squareZeroSpan_of_isTwoSidedZPD hA hδ a)

end General

/-! ## A finite non-separable field extension gives a nonzero derivation -/

section FieldDerivation

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Over any field, a `2 × 2` matrix whose square is zero has trace zero. -/
lemma trace_eq_zero_of_sq_eq_zero (X : Matrix (Fin 2) (Fin 2) K) (h : X * X = 0) :
    Matrix.trace X = 0 := by
  have h00 : X 0 0 * X 0 0 + X 0 1 * X 1 0 = 0 := by
    have := congr_fun (congr_fun h 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : X 0 0 * X 0 1 + X 0 1 * X 1 1 = 0 := by
    have := congr_fun (congr_fun h 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : X 1 0 * X 0 0 + X 1 1 * X 1 0 = 0 := by
    have := congr_fun (congr_fun h 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : X 1 0 * X 0 1 + X 1 1 * X 1 1 = 0 := by
    have := congr_fun (congr_fun h 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  rw [Matrix.trace_fin_two]
  set a : K := X 0 0 with ha
  set b : K := X 0 1 with hb
  set c : K := X 1 0 with hc
  set d : K := X 1 1 with hd
  have hsq : (a - d) * (a + d) = 0 := by
    linear_combination h00 - h11
  by_contra htr
  have hsum : a + d ≠ 0 := htr
  have had : a = d := sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hsum)
  have hsum' : a + a ≠ 0 := by rwa [← had] at hsum
  rw [← had] at h01 h10
  have h2ab : (2 : K) * (a * b) = 0 := by linear_combination h01
  have h2ac : (2 : K) * (a * c) = 0 := by linear_combination h10
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hsum'
    rw [ha0]
    ring
  have h2_ne : (2 : K) ≠ 0 := by
    intro h2
    apply hsum'
    linear_combination a * h2
  have hb0 : b = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h2ab).resolve_left h2_ne)).resolve_left ha_ne
  have hc0 : c = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h2ac).resolve_left h2_ne)).resolve_left ha_ne
  have ha2 : a * a = 0 := by
    rw [hb0, hc0] at h00
    simpa using h00
  exact ha_ne (mul_self_eq_zero.mp ha2)

/-- A finite non-separable field extension `K/F` admits a nonzero `F`-derivation
`K → K`.  (This is the derivation existence step in the converse direction of
Bajuk--Brešar Theorem 4.1, via Kähler differentials: a finite extension is
separable iff it is formally unramified, i.e. iff `Ω[K/F]` is trivial.) -/
theorem exists_nonzero_derivation_of_not_isSeparable [FiniteDimensional F K]
    (h : ¬ Algebra.IsSeparable F K) :
    ∃ D : K →ₗ[F] K, IsDerivation D ∧ ∃ x : K, D x ≠ 0 := by
  have hEss : Algebra.EssFiniteType F K := inferInstance
  have hFU : ¬ Algebra.FormallyUnramified F K := by
    intro h'
    exact h ((Algebra.FormallyUnramified.iff_isSeparable F K).mp h')
  have hΩ : ¬ Subsingleton (KaehlerDifferential F K) := by
    intro hsub
    exact hFU ⟨hsub⟩
  obtain ⟨ω, hω⟩ : ∃ ω : KaehlerDifferential F K, ω ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hΩ ⟨fun a b => by rw [hcon a, hcon b]⟩
  obtain ⟨lam, hlam⟩ :=
    Module.Projective.exists_dual_ne_zero (V := KaehlerDifferential F K) K hω
  let e := KaehlerDifferential.linearMapEquivDerivation F K (M := K)
  let Dk : Derivation F K K := e lam
  have heD : e.symm Dk = lam := e.symm_apply_apply lam
  have hDne : Dk ≠ 0 := by
    intro h0
    apply hlam
    have h1 : lam = 0 := by
      rw [← heD, h0, map_zero]
    rw [h1]
    rfl
  obtain ⟨x, hx⟩ : ∃ x : K, Dk x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hDne (by ext y; exact hcon y)
  refine ⟨(Dk : K →ₗ[F] K), ?_, x, hx⟩
  intro x' y'
  have hleib := Derivation.leibniz Dk x' y'
  simp only [smul_eq_mul] at hleib
  calc (Dk : K →ₗ[F] K) (x' * y') = Dk (x' * y') := rfl
    _ = x' * Dk y' + y' * Dk x' := hleib
    _ = Dk x' * y' + x' * Dk y' := by ring

/-- The matrix algebra `M₂(K)` over an arbitrary finite non-separable field
extension `K/F` is not two-sided zero product determined over `F`.

This is the `M₂(K)` instance of the converse direction of
`thm:simple-separable`.  Proof: take a nonzero `F`-derivation `d` of `K`
(from `exists_nonzero_derivation_of_not_isSeparable`), extend it entrywise to
`δ` on `M₂(K)`, and pick `x` with `d x ≠ 0`.  Then `δ (x E₁₁) = (d x) E₁₁`,
whose trace is `d x ≠ 0`, while every square-zero matrix has trace zero.
Hence `δ (x E₁₁)` is not in the span of the square-zero elements, and the
general derivation obstruction (`not_isTwoSidedZPD_of_derivation_not_mem`)
finishes the proof. -/
theorem matrix2_not_twoSidedZPD_of_not_isSeparable [FiniteDimensional F K]
    (h : ¬ Algebra.IsSeparable F K) :
    ¬ IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨d, hd, x, hx⟩ := exists_nonzero_derivation_of_not_isSeparable (F := F) h
  let δ : Matrix (Fin 2) (Fin 2) K →ₗ[F] Matrix (Fin 2) (Fin 2) K := Zpd.Models.matDeriv d
  have hδ : IsDerivation δ := Zpd.Models.matDeriv_mul d hd
  -- an `F`-linear functional on `K` which is nonzero at `d x`
  obtain ⟨lam, hlam⟩ := Module.Projective.exists_dual_ne_zero (V := K) F hx
  -- the trace functional `X ↦ lam (trace X)` on `M₂(K)`
  let g : Matrix (Fin 2) (Fin 2) K →ₗ[F] F :=
    lam.comp (Matrix.traceLinearMap (Fin 2) F K)
  have hle : squareZeroSpan F (Matrix (Fin 2) (Fin 2) K) ≤ LinearMap.ker g := by
    rw [squareZeroSpan, Submodule.span_le]
    rintro X hX
    change g X = 0
    simp [g, trace_eq_zero_of_sq_eq_zero X hX]
  have hmat_single : δ (Matrix.single 0 0 x) = Matrix.single 0 0 (d x) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [δ, Zpd.Models.matDeriv_apply]
  have hgval : g (δ (Matrix.single 0 0 x)) ≠ 0 := by
    rw [hmat_single]
    simp [g, hlam]
  have hnotmem : δ (Matrix.single 0 0 x) ∉ squareZeroSpan F (Matrix (Fin 2) (Fin 2) K) := by
    intro hmem
    have hker : g (δ (Matrix.single 0 0 x)) = 0 := by
      simpa using hle hmem
    exact hgval hker
  exact not_isTwoSidedZPD_of_derivation_not_mem hδ hnotmem

end FieldDerivation

/-! ## All matrix algebras `M_n(K)`, `n ≥ 2`, over non-separable extensions -/

section MatrixGeneral

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n : Type*}
  [Fintype n] [DecidableEq n]

/-- Over any field, a square-zero matrix has trace zero. -/
lemma matrix_trace_eq_zero_of_sq_eq_zero (X : Matrix n n K) (h : X * X = 0) :
    Matrix.trace X = 0 := by
  have hnil : IsNilpotent X := ⟨2, by simpa [pow_two] using h⟩
  have htr : IsNilpotent (Matrix.trace X) := Matrix.isNilpotent_trace_of_isNilpotent hnil
  exact IsNilpotent.eq_zero htr

/-- Entrywise derivation on square matrices induced by a derivation of the entries. -/
noncomputable def matrixDeriv (d : K →ₗ[F] K) :
    Matrix n n K →ₗ[F] Matrix n n K where
  toFun X := Matrix.of fun i j => d (X i j)
  map_add' X Y := by
    ext i j
    simp [Matrix.add_apply]
  map_smul' c X := by
    ext i j
    simp [Matrix.smul_apply]

/-- `matrixDeriv d` acts entrywise. -/
lemma matrixDeriv_apply (d : K →ₗ[F] K) (X : Matrix n n K) (i j : n) :
    matrixDeriv d X i j = d (X i j) := rfl

/-- `matrixDeriv d` satisfies the Leibniz rule when `d` does. -/
lemma matrixDeriv_mul (d : K →ₗ[F] K)
    (hd : ∀ x y : K, d (x * y) = d x * y + x * d y)
    (X Y : Matrix n n K) :
    matrixDeriv d (X * Y) = matrixDeriv d X * Y + X * matrixDeriv d Y := by
  ext i j
  simp [matrixDeriv_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, hd,
    Finset.sum_add_distrib]

end MatrixGeneral

/-- If `n ≥ 2` and `K/F` is a finite non-separable field extension, then the
matrix algebra `M_n(K)` is not two-sided zero product determined over `F`.

This is the `M_n(K)` instance of the converse direction of
`thm:simple-separable`: any finite-dimensional split simple algebra that is
not a division algebra and whose center is not separable fails 2-zpd. -/
theorem matrix_not_twoSidedZPD_of_not_isSeparable {F K : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] {n : ℕ} (hn : 2 ≤ n)
    (h : ¬ Algebra.IsSeparable F K) :
    ¬ IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin n) (Fin n) K) := by
  obtain ⟨d, hd, x, hx⟩ := exists_nonzero_derivation_of_not_isSeparable (F := F) h
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (show (0 : ℕ) < 2 by norm_num) hn⟩
  let δ : Matrix (Fin n) (Fin n) K →ₗ[F] Matrix (Fin n) (Fin n) K :=
    matrixDeriv (n := Fin n) d
  have hδ : IsDerivation δ := matrixDeriv_mul d hd
  obtain ⟨lam, hlam⟩ := Module.Projective.exists_dual_ne_zero (V := K) F hx
  let g : Matrix (Fin n) (Fin n) K →ₗ[F] F :=
    lam.comp (Matrix.traceLinearMap (Fin n) F K)
  have hle : squareZeroSpan F (Matrix (Fin n) (Fin n) K) ≤ LinearMap.ker g := by
    rw [squareZeroSpan, Submodule.span_le]
    rintro X hX
    change g X = 0
    simp [g, matrix_trace_eq_zero_of_sq_eq_zero X hX]
  have hmat_single : δ (Matrix.single i₀ i₀ x) = Matrix.single i₀ i₀ (d x) := by
    change matrixDeriv (n := Fin n) d (Matrix.single i₀ i₀ x) = Matrix.single i₀ i₀ (d x)
    ext i j
    simp only [matrixDeriv_apply]
    by_cases hij : i = i₀ ∧ j = i₀
    · obtain ⟨rfl, rfl⟩ := hij
      simp only [Matrix.single_apply_same]
    · have hji : ¬ (i₀ = i ∧ i₀ = j) := by
        rintro ⟨h1, h2⟩
        exact hij ⟨h1.symm, h2.symm⟩
      simp only [Matrix.single_apply_of_ne i₀ i₀ x i j hji,
        Matrix.single_apply_of_ne i₀ i₀ (d x) i j hji, map_zero]
  have hgval : g (δ (Matrix.single i₀ i₀ x)) ≠ 0 := by
    rw [hmat_single]
    simp [g, Matrix.trace_single_eq_same, hlam]
  have hnotmem : δ (Matrix.single i₀ i₀ x) ∉
      squareZeroSpan F (Matrix (Fin n) (Fin n) K) := by
    intro hmem
    have hker : g (δ (Matrix.single i₀ i₀ x)) = 0 := by
      simpa using hle hmem
    exact hgval hker
  exact not_isTwoSidedZPD_of_derivation_not_mem hδ hnotmem

/-- For a finite field extension `K/F` and `n ≥ 2`, if `M_n(K)` is two-sided
zpd over `F` then `K/F` is separable. -/
theorem algebra_isSeparable_of_matrix_isTwoSidedZPD {F K : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] {n : ℕ} (hn : 2 ≤ n)
    (h : IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin n) (Fin n) K)) :
    Algebra.IsSeparable F K := by
  by_contra hns
  exact matrix_not_twoSidedZPD_of_not_isSeparable hn hns h



/-- If `K/F` is a finite separable field extension, then every `F`-derivation
`K → K` is zero.  Companion to `exists_nonzero_derivation_of_not_isSeparable`. -/
theorem derivation_eq_zero_of_isSeparable {F K : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    {d : K →ₗ[F] K} (hd : IsDerivation d) : d = 0 := by
  have hEss : Algebra.EssFiniteType F K := inferInstance
  have hFU : Algebra.FormallyUnramified F K :=
    (Algebra.FormallyUnramified.iff_isSeparable F K).mpr inferInstance
  haveI : Algebra.FormallyUnramified F K := hFU
  have hsub : Subsingleton (KaehlerDifferential F K) := inferInstance
  let D : Derivation F K K :=
    { toLinearMap := d
      map_one_eq_zero' := hd.map_one_eq_zero
      leibniz' := fun a b => by
        rw [smul_eq_mul, smul_eq_mul, hd a b]
        ring }
  let e := KaehlerDifferential.linearMapEquivDerivation F K (M := K)
  have hf0 : e.symm D = 0 := by
    apply LinearMap.ext
    intro ω
    have hω0 : ω = 0 := Subsingleton.elim ω 0
    rw [hω0, map_zero]
    rfl
  have hD0 : D = 0 := by
    calc D = e (e.symm D) := (e.apply_symm_apply D).symm
      _ = e 0 := by rw [hf0]
      _ = 0 := map_zero e
  ext x
  have hx := congrArg (fun D' : Derivation F K K => (D' : K →ₗ[F] K) x) hD0
  simpa [D] using hx

/-- For a finite field extension `K/F`, there exists a nonzero `F`-derivation
`K → K` if and only if `K/F` is not separable. -/
theorem exists_nonzero_derivation_iff_not_isSeparable {F K : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] :
    (∃ d : K →ₗ[F] K, IsDerivation d ∧ ∃ x : K, d x ≠ 0) ↔
      ¬ Algebra.IsSeparable F K := by
  constructor
  · rintro ⟨d, hd, x, hx⟩ hsep
    haveI : Algebra.IsSeparable F K := hsep
    have h0 : d = 0 := derivation_eq_zero_of_isSeparable hd
    rw [h0] at hx
    exact hx rfl
  · exact exists_nonzero_derivation_of_not_isSeparable (F := F)

/-! ## Bridge to the paper's `IsSeparableAlgebra` predicate -/

/-- The center `Subalgebra.center F K` of a separable finite extension `K/F`
is separable over `F`. -/
lemma center_isSeparable {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Algebra.IsSeparable F K] :
    Algebra.IsSeparable F (Subalgebra.center F K) := by
  refine ⟨fun x => ?_⟩
  let incl : Subalgebra.center F K →ₐ[F] K :=
    { toFun := fun x => x.1
      map_one' := rfl
      map_mul' := fun x y => rfl
      map_zero' := rfl
      map_add' := fun x y => rfl
      commutes' := fun r => rfl }
  exact IsSeparable.of_algHom F incl (Algebra.IsSeparable.isSeparable F x.1)

/-- If `K/F` is a finite separable field extension and `n ≥ 1`, then the
matrix algebra `M_n(K)` is a separable algebra in the paper's sense
(`ZpdPaper.IsSeparableAlgebra`, using the canonical center
`Subalgebra.center F K`). -/
theorem isSeparableAlgebra_matrix_of_isSeparable {F : Type u} {K : Type v}
    [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] {n : ℕ} (hn : 0 < n) :
    ZpdPaper.IsSeparableAlgebra F (Matrix (Fin n) (Fin n) K) := by
  classical
  have hcenter : Algebra.IsSeparable F (Subalgebra.center F K) :=
    center_isSeparable (F := F) (K := K)
  refine ⟨ULift.{u} (Fin 1), inferInstance, fun _ => n, fun _ => K,
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => hcenter, fun _ => ⟨Nat.pos_iff_ne_zero.mp hn⟩, ?_⟩
  refine ⟨?_⟩
  exact (AlgEquiv.funUnique F (ULift.{u} (Fin 1)) (Matrix (Fin n) (Fin n) K)).symm

/-- Converse direction of `thm:simple-separable` for split simple matrix
algebras: if `K/F` is a finite field extension, `n ≥ 2`, and `M_n(K)` is
two-sided zpd over `F`, then `M_n(K)` is a separable `F`-algebra in the
paper's sense. -/
theorem isSeparableAlgebra_matrix_of_isTwoSidedZPD {F : Type u} {K : Type v}
    [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] {n : ℕ}
    (hn : 2 ≤ n)
    (h : IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin n) (Fin n) K)) :
    ZpdPaper.IsSeparableAlgebra F (Matrix (Fin n) (Fin n) K) := by
  have hsep : Algebra.IsSeparable F K :=
    algebra_isSeparable_of_matrix_isTwoSidedZPD hn h
  haveI : Algebra.IsSeparable F K := hsep
  exact isSeparableAlgebra_matrix_of_isSeparable (F := F) (K := K) (n := n)
    (lt_of_lt_of_le (show (0 : ℕ) < 2 by norm_num) hn)


end SplitBB22
end Zpd

namespace Zpd
namespace SplitSimple

/-- Split simple case of `thm:simple-separable`: for a finite-dimensional field
extension `K/F` and `n ≥ 2`, the matrix algebra `M_n(K)` is two-sided zero
product determined over `F` if and only if `K/F` is separable. -/
theorem matrix_isTwoSidedZPDAlgebra_iff_isSeparable
    {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {n : ℕ} (hn : 2 ≤ n) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin n) (Fin n) K) ↔
      Algebra.IsSeparable F K := by
  constructor
  · exact Zpd.SplitBB22.algebra_isSeparable_of_matrix_isTwoSidedZPD hn
  · intro hsep
    haveI : Algebra.IsSeparable F K := hsep
    exact Zpd.SplitSimpleAux.matrix_isTwoSidedZPDAlgebra_of_isSeparable hn

/-- In particular, `M_n(F)` is two-sided zero product determined over `F` for
every `n ≥ 2`. -/
theorem matrix_base_isTwoSidedZPDAlgebra {F : Type*} [Field F] {n : ℕ}
    (hn : 2 ≤ n) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin n) (Fin n) F) :=
  (matrix_isTwoSidedZPDAlgebra_iff_isSeparable (K := F) hn).2
    (Algebra.isSeparable_self F)

end SplitSimple
end Zpd
