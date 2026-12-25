import Research.Zpd.Dim8Defects

/-!
# Separable direction of Proposition `prop:simple`

For a quadratic separable field extension `L/F`, the algebra `M₂(L)` is 2-zpd.
-/

open scoped TensorProduct
open LinearMap Matrix

set_option linter.unusedSectionVars false

namespace ZpdSep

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



section FieldTrace

variable {F L : Type*} [Field F] [Field L] [Algebra F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]

/-- The coordinate of `x` in a basis `b` equals the trace pairing of `x` with
the trace-dual basis element. -/
lemma repr_eq_trace_mul_traceDual (b : Module.Basis (Fin 2) F L) (x : L) (k : Fin 2) :
    b.repr x k = Algebra.trace F L (x * b.traceDual k) := by
  have hx : x = ∑ j, b.repr x j • b j := (b.sum_repr x).symm
  conv_rhs => rw [hx]
  rw [Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul]
  rw [Finset.sum_eq_single k]
  · rw [Module.Basis.trace_mul_traceDual]
    simp only [if_true, smul_eq_mul, mul_one]
  · intro j _ hjk
    rw [Module.Basis.trace_mul_traceDual]
    simp only [if_neg hjk, if_neg (Ne.symm hjk), smul_eq_mul, zero_mul, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- The coordinate of `x` in the trace-dual basis equals the trace pairing of
`x` with the original basis element. -/
lemma traceDual_repr_eq_trace_mul (b : Module.Basis (Fin 2) F L) (x : L) (k : Fin 2) :
    b.traceDual.repr x k = Algebra.trace F L (x * b k) := by
  simpa using repr_eq_trace_mul_traceDual b.traceDual x k

/-- The matrix entries of multiplication by `x` in the trace-dual basis match
the entries in the original basis (the two bases are dual under the trace). -/
lemma traceDual_mul_repr_eq (b : Module.Basis (Fin 2) F L) (x : L) (p q : Fin 2) :
    b.repr (x * b q) p = b.traceDual.repr (b.traceDual p * x) q := by
  rw [repr_eq_trace_mul_traceDual b (x * b q) p,
    traceDual_repr_eq_trace_mul b (b.traceDual p * x) q]
  congr 1
  ring

/-- Field-level separability identity for the trace-dual basis: twisting by `x`
on the left is the same as twisting by `x` on the right. -/
lemma traceDual_twist_sum (b : Module.Basis (Fin 2) F L) (x : L) :
    (∑ k : Fin 2, (x * b k) ⊗ₜ[F] (b.traceDual k)) =
      ∑ k : Fin 2, b k ⊗ₜ[F] (b.traceDual k * x) := by
  let B := Module.Basis.tensorProduct b b.traceDual
  apply B.repr.injective
  apply Finsupp.ext
  rintro ⟨p, q⟩
  rw [map_sum, map_sum]
  have hL : (∑ k : Fin 2, B.repr ((x * b k) ⊗ₜ[F] (b.traceDual k))) (p, q) =
      ∑ k : Fin 2, (B.repr ((x * b k) ⊗ₜ[F] (b.traceDual k))) (p, q) := by
    rw [← Finsupp.applyAddHom_apply (p, q)
      (∑ k : Fin 2, B.repr ((x * b k) ⊗ₜ[F] (b.traceDual k)))]
    exact map_sum (Finsupp.applyAddHom (p, q) : (Fin 2 × Fin 2 →₀ F) →+ F)
      (fun k => B.repr ((x * b k) ⊗ₜ[F] (b.traceDual k))) Finset.univ
  have hR : (∑ k : Fin 2, B.repr (b k ⊗ₜ[F] (b.traceDual k * x))) (p, q) =
      ∑ k : Fin 2, (B.repr (b k ⊗ₜ[F] (b.traceDual k * x))) (p, q) := by
    rw [← Finsupp.applyAddHom_apply (p, q)
      (∑ k : Fin 2, B.repr (b k ⊗ₜ[F] (b.traceDual k * x)))]
    exact map_sum (Finsupp.applyAddHom (p, q) : (Fin 2 × Fin 2 →₀ F) →+ F)
      (fun k => B.repr (b k ⊗ₜ[F] (b.traceDual k * x))) Finset.univ
  rw [hL, hR]
  dsimp only [B]
  simp only [Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  have hLsum : (∑ k : Fin 2, (if q = k then (1 : F) else 0) * b.repr (x * b k) p) =
      b.repr (x * b q) p := by
    rw [Finset.sum_eq_single_of_mem (a := q) (Finset.mem_univ q)]
    · simp only [if_true, one_mul]
    · intro k _ hk
      simp only [if_neg (Ne.symm hk), zero_mul]
  have hRsum : (∑ k : Fin 2, b.traceDual.repr (b.traceDual k * x) q *
        (if p = k then (1 : F) else 0)) =
      b.traceDual.repr (b.traceDual p * x) q := by
    rw [Finset.sum_eq_single_of_mem (a := p) (Finset.mem_univ p)]
    · simp only [if_true, mul_one]
    · intro k _ hk
      simp only [if_neg (Ne.symm hk), mul_zero]
  rw [hLsum, hRsum]
  exact traceDual_mul_repr_eq b x p q

/-- Field-level separability identity: `∑ bᵢ * bᵢ' = 1` for a trace-dual basis. -/
lemma sum_mul_traceDual_eq_one (b : Module.Basis (Fin 2) F L) :
    ∑ k : Fin 2, b k * b.traceDual k = 1 := by
  have htr : ∀ z : L, Algebra.trace F L ((∑ k : Fin 2, b k * b.traceDual k) * z) =
      ∑ k : Fin 2, b.repr (z * b k) k := by
    intro z
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [repr_eq_trace_mul_traceDual b (z * b k) k]
    congr 1
    ring
  have htrz : ∀ z : L, Algebra.trace F L z = ∑ k : Fin 2, b.repr (z * b k) k := by
    intro z
    rw [Algebra.trace_eq_matrix_trace b z, Matrix.trace]
    simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have hzero : ∀ z : L, Algebra.trace F L ((∑ k : Fin 2, b k * b.traceDual k) * z) =
      Algebra.trace F L z := by
    intro z
    rw [htr z, ← htrz z]
  have hsub : ∀ z : L,
      Algebra.trace F L (((∑ k : Fin 2, b k * b.traceDual k) - 1) * z) = 0 := by
    intro z
    rw [sub_mul, one_mul, map_sub, hzero z, sub_self]
  have hw : (∑ k : Fin 2, b k * b.traceDual k) - 1 = 0 := by
    apply (traceForm_nondegenerate F L).1
    intro z
    rw [Algebra.traceForm_apply]
    exact hsub z
  exact sub_eq_zero.mp hw

end FieldTrace


section MatrixTrace

variable {F L : Type*} [Field F] [Field L] [Algebra F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]

/-- Right multiplication by the matrix unit in column `0` selects column `r`
of `X`. -/
lemma mul_matE_col_zero (X : Matrix (Fin 2) (Fin 2) L) (r : Fin 2) (a : L) :
    X * Zpd.Models.matE r 0 a =
      ∑ p : Fin 2, Zpd.Models.matE p 0 (X p r * a) := by
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp only [Zpd.Models.matE_apply, Matrix.mul_apply, Matrix.sum_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      if_true, if_false, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, true_and, and_true, and_false, false_and,
      Fin.zero_ne_one', Ne.symm (Fin.zero_ne_one' (n := 1))]

/-- Left multiplication by the matrix unit in row `0` selects row `r` of `X`. -/
lemma matE_row_zero_mul (X : Matrix (Fin 2) (Fin 2) L) (r : Fin 2) (a : L) :
    Zpd.Models.matE 0 r a * X =
      ∑ q : Fin 2, Zpd.Models.matE 0 q (a * X r q) := by
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp only [Zpd.Models.matE_apply, Matrix.mul_apply, Matrix.sum_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      if_true, if_false, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, true_and, and_true, and_false, false_and,
      Fin.zero_ne_one', Ne.symm (Fin.zero_ne_one' (n := 1))]

/-- First factor `pᵢ = E_{r,0}(b_k)` of the matrix separability idempotent. -/
noncomputable def sepP (b : Module.Basis (Fin 2) F L) (i : Fin 2 × Fin 2) :
    Matrix (Fin 2) (Fin 2) L :=
  Zpd.Models.matE i.2 0 (b i.1)

/-- Second factor `qᵢ = E_{0,r}(b'_k)` of the matrix separability idempotent. -/
noncomputable def sepQ (b : Module.Basis (Fin 2) F L) (i : Fin 2 × Fin 2) :
    Matrix (Fin 2) (Fin 2) L :=
  Zpd.Models.matE 0 i.2 (b.traceDual i.1)

/-- The product of the two factors of the matrix separability idempotent sums
to the identity matrix. -/
lemma sepP_mul_sepQ_sum (b : Module.Basis (Fin 2) F L) :
    ∑ i : Fin 2 × Fin 2, sepP b i * sepQ b i = 1 := by
  rw [Fintype.sum_prod_type]
  have hstep : ∀ k : Fin 2, ∑ r : Fin 2, sepP b (k, r) * sepQ b (k, r) =
      ∑ r : Fin 2, Zpd.Models.matE r r (b k * b.traceDual k) := by
    intro k
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [sepP, sepQ]
    rw [Zpd.Models.matE_mul_matE]
    simp only [if_true]
  simp only [hstep]
  rw [Finset.sum_comm]
  have hcol : ∀ r : Fin 2, ∑ k : Fin 2, Zpd.Models.matE r r (b k * b.traceDual k) =
      Zpd.Models.matE r r (∑ k : Fin 2, b k * b.traceDual k) := by
    intro r
    exact (map_sum (Matrix.singleAddMonoidHom r r)
      (fun k => b k * b.traceDual k) Finset.univ).symm
  simp only [hcol, sum_mul_traceDual_eq_one b]
  exact Matrix.sum_single_one

/-- The twist relation for the matrix separability idempotent:
`(X ⊗ 1) e = e (1 ⊗ X)` for every `X ∈ M₂(L)`. -/
lemma sepP_twist (b : Module.Basis (Fin 2) F L)
    (X : Matrix (Fin 2) (Fin 2) L) :
    (∑ i : Fin 2 × Fin 2, (X * sepP b i) ⊗ₜ[F] sepQ b i) =
      ∑ i : Fin 2 × Fin 2, sepP b i ⊗ₜ[F] (sepQ b i * X) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hLexpand : ∀ k r : Fin 2,
      (X * sepP b (k, r)) ⊗ₜ[F] sepQ b (k, r) =
        ∑ p : Fin 2, Zpd.Models.matE p 0 (X p r * b k) ⊗ₜ[F]
          Zpd.Models.matE 0 r (b.traceDual k) := by
    intro k r
    simp only [sepP, sepQ]
    rw [mul_matE_col_zero]
    exact TensorProduct.sum_tmul Finset.univ
      (fun p : Fin 2 => Zpd.Models.matE p 0 (X p r * b k))
      (Zpd.Models.matE 0 r (b.traceDual k))
  have hRexpand : ∀ k r : Fin 2,
      sepP b (k, r) ⊗ₜ[F] (sepQ b (k, r) * X) =
        ∑ q : Fin 2, Zpd.Models.matE r 0 (b k) ⊗ₜ[F]
          Zpd.Models.matE 0 q (b.traceDual k * X r q) := by
    intro k r
    simp only [sepP, sepQ]
    rw [matE_row_zero_mul]
    exact TensorProduct.tmul_sum (Zpd.Models.matE r 0 (b k)) Finset.univ
      (fun q : Fin 2 => Zpd.Models.matE 0 q (b.traceDual k * X r q))
  simp only [hLexpand, hRexpand]
  -- Reorder the left-hand triple sum to `∑ p, ∑ r, ∑ k`.
  have hLreorder :
      (∑ k : Fin 2, ∑ r : Fin 2, ∑ p : Fin 2,
        Zpd.Models.matE p 0 (X p r * b k) ⊗ₜ[F]
          Zpd.Models.matE 0 r (b.traceDual k)) =
      (∑ p : Fin 2, ∑ r : Fin 2, ∑ k : Fin 2,
        Zpd.Models.matE p 0 (X p r * b k) ⊗ₜ[F]
          Zpd.Models.matE 0 r (b.traceDual k)) := by
    calc
      (∑ k : Fin 2, ∑ r : Fin 2, ∑ p : Fin 2,
          Zpd.Models.matE p 0 (X p r * b k) ⊗ₜ[F]
            Zpd.Models.matE 0 r (b.traceDual k))
          = ∑ k : Fin 2, ∑ p : Fin 2, ∑ r : Fin 2,
              Zpd.Models.matE p 0 (X p r * b k) ⊗ₜ[F]
                Zpd.Models.matE 0 r (b.traceDual k) := by
            refine Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
        _ = ∑ p : Fin 2, ∑ k : Fin 2, ∑ r : Fin 2,
              Zpd.Models.matE p 0 (X p r * b k) ⊗ₜ[F]
                Zpd.Models.matE 0 r (b.traceDual k) := by
            rw [Finset.sum_comm]
        _ = ∑ p : Fin 2, ∑ r : Fin 2, ∑ k : Fin 2,
              Zpd.Models.matE p 0 (X p r * b k) ⊗ₜ[F]
                Zpd.Models.matE 0 r (b.traceDual k) := by
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
  -- Reorder the right-hand triple sum to `∑ p, ∑ r, ∑ k` (renaming indices).
  have hRreorder :
      (∑ k : Fin 2, ∑ r : Fin 2, ∑ q : Fin 2,
        Zpd.Models.matE r 0 (b k) ⊗ₜ[F]
          Zpd.Models.matE 0 q (b.traceDual k * X r q)) =
      (∑ p : Fin 2, ∑ r : Fin 2, ∑ k : Fin 2,
        Zpd.Models.matE p 0 (b k) ⊗ₜ[F]
          Zpd.Models.matE 0 r (b.traceDual k * X p r)) := by
    have hrename : (∑ k : Fin 2, ∑ r : Fin 2, ∑ q : Fin 2,
        Zpd.Models.matE r 0 (b k) ⊗ₜ[F]
          Zpd.Models.matE 0 q (b.traceDual k * X r q)) =
        (∑ k : Fin 2, ∑ p : Fin 2, ∑ r : Fin 2,
          Zpd.Models.matE p 0 (b k) ⊗ₜ[F]
            Zpd.Models.matE 0 r (b.traceDual k * X p r)) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]
    rw [hrename]
    calc
      (∑ k : Fin 2, ∑ p : Fin 2, ∑ r : Fin 2,
          Zpd.Models.matE p 0 (b k) ⊗ₜ[F]
            Zpd.Models.matE 0 r (b.traceDual k * X p r))
          = ∑ p : Fin 2, ∑ k : Fin 2, ∑ r : Fin 2,
              Zpd.Models.matE p 0 (b k) ⊗ₜ[F]
                Zpd.Models.matE 0 r (b.traceDual k * X p r) := by
            rw [Finset.sum_comm]
        _ = ∑ p : Fin 2, ∑ r : Fin 2, ∑ k : Fin 2,
              Zpd.Models.matE p 0 (b k) ⊗ₜ[F]
                Zpd.Models.matE 0 r (b.traceDual k * X p r) := by
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [Finset.sum_comm]
  rw [hLreorder, hRreorder]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ => ?_))
  -- Apply the field twist identity through the matrix-unit embedding.
  have hfield := traceDual_twist_sum b (X p r)
  have hmap := congrArg
    (TensorProduct.map (Matrix.singleLinearMap F p (0 : Fin 2))
      (Matrix.singleLinearMap F (0 : Fin 2) r))
    hfield
  simpa only [map_sum, TensorProduct.map_tmul, Matrix.singleLinearMap_apply,
    Zpd.Models.matE] using hmap

end MatrixTrace


/-! ## The separable direction of Proposition `prop:simple` -/

/-- For a separable quadratic field extension `L/F`, the matrix algebra
`M₂(L)` is two-sided zero product determined over `F`. -/
theorem matrix2_isTwoSidedZPDAlgebra_of_isSeparable
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Algebra.IsQuadraticExtension F L] (hsep : Algebra.IsSeparable F L) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) L) := by
  haveI : Algebra.IsSeparable F L := hsep
  let b : Module.Basis (Fin 2) F L :=
    Module.finBasisOfFinrankEq F L (Algebra.IsQuadraticExtension.finrank_eq_two F L)
  have hzpd : Zpd.IsZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) L) :=
    Zpd.Models.matrix2_isZPDAlgebra (K := F) (R := L)
  exact isTwoSidedZPDAlgebra_of_separabilityIdempotent hzpd (sepP b) (sepQ b)
    (sepP_mul_sepQ_sum b) (sepP_twist b)

/-- The separable direction of Proposition `prop:simple`, stated as an
implication. -/
theorem paper_prop_simple_separable
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Algebra.IsQuadraticExtension F L] :
    Algebra.IsSeparable F L →
      Zpd.IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) L) :=
  fun hsep => matrix2_isTwoSidedZPDAlgebra_of_isSeparable hsep

theorem paper_prop_simple_pure_inseparable_not_twoSided
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Algebra.IsQuadraticExtension F L] [IsPurelyInseparable F L] [CharP F 2] :
    ¬ Zpd.IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) L) := by
  have hns : ¬ Algebra.IsSeparable F L :=
    Zpd.not_isSeparable_of_isPurelyInseparable (F := F) (L := L)
  obtain ⟨α, c, d, hαsq, hc, hspan, hdα, hdF, hdleib, hker, hdd, him⟩ :=
    Zpd.exists_inseparable_derivation (F := F) (L := L) hns
  obtain ⟨lam, hlam⟩ : ∃ lam : L →ₗ[F] F, lam 1 ≠ 0 := by
    have hli : LinearIndepOn F (fun _ : Unit => (1 : L)) Set.univ := by
      rw [linearIndepOn_univ_iff]
      simpa using (linearIndependent_unique_iff (R := F)
        (v := fun _ : Unit => (1 : L))).mpr (one_ne_zero : (1 : L) ≠ 0)
    obtain ⟨lam, hlam⟩ := Module.exists_dual_forall_apply_eq_one (K := F)
      (V := L) (s := Set.univ) (v := fun _ : Unit => (1 : L)) hli
    refine ⟨lam, ?_⟩
    have h := hlam () (Set.mem_univ ())
    rw [h]
    exact one_ne_zero
  refine Zpd.Models.matrix2_not_twoSidedZPD_of_derivation (F := F) (D := L)
    d hdleib lam α ?_
  simpa [hdα] using hlam

/-- Complete two-sided zpd dichotomy of Proposition `prop:simple`: for a
quadratic extension `L/F`, `M₂(L)` is 2-zpd if and only if `L/F` is separable. -/
theorem paper_prop_simple_twoSided_iff
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Algebra.IsQuadraticExtension F L] :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) L) ↔
      Algebra.IsSeparable F L := by
  constructor
  · intro h2
    by_contra hns
    obtain ⟨hchar, c, hc, α, hαsq, hspan, hpure⟩ :=
      (Zpd.quadratic_dichotomy (F := F) (L := L)).resolve_left hns
    haveI : CharP F 2 := hchar
    haveI : IsPurelyInseparable F L := hpure
    exact (paper_prop_simple_pure_inseparable_not_twoSided
      (F := F) (L := L)) h2
  · intro hsep
    exact matrix2_isTwoSidedZPDAlgebra_of_isSeparable hsep


end ZpdSep
