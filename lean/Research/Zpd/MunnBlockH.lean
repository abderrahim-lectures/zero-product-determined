import Mathlib
import Research.Zpd.Foundation

open Research.Zpd

open scoped TensorProduct Matrix
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd.BlockH

variable {F : Type*} [Field F]

/-! ## Basic Munn algebra predicate -/

/-- The bilinear map `(X,Y) ↦ X P Y` of the Munn algebra `M(B,P)`. -/
def munnBilin (B : Type*) [Ring B] [Algebra F B] (n : ℕ)
    (P : Matrix (Fin n) (Fin n) B) :
    Matrix (Fin n) (Fin n) B →ₗ[F] Matrix (Fin n) (Fin n) B →ₗ[F]
      Matrix (Fin n) (Fin n) B :=
  LinearMap.mk₂ F (fun X Y => X * P * Y)
    (fun X₁ X₂ Y => by simp only [add_mul])
    (fun c X Y => by simp only [smul_mul_assoc])
    (fun X Y₁ Y₂ => by simp only [mul_add])
    (fun c X Y => by simp only [mul_smul_comm])

@[simp]
lemma munnBilin_apply (B : Type*) [Ring B] [Algebra F B] (n : ℕ)
    (P : Matrix (Fin n) (Fin n) B) (X Y : Matrix (Fin n) (Fin n) B) :
    munnBilin (F := F) B n P X Y = X * P * Y := rfl

/-- The Munn algebra `M(B,P)` is zero product determined. -/
def MunnIsZPD (B : Type*) [Ring B] [Algebra F B] (n : ℕ)
    (P : Matrix (Fin n) (Fin n) B) : Prop :=
  Research.Zpd.IsZPD (munnBilin (F := F) B n P)

/-! ## Transport of zpd along linear equivalences -/

/-- If a linear equivalence intertwines two bilinear multiplications, zpd transfers. -/
lemma isZPD_of_linearEquiv {A A' : Type*}
    [Ring A] [Algebra F A] [Ring A'] [Algebra F A']
    {μ : A →ₗ[F] A →ₗ[F] A} {μ' : A' →ₗ[F] A' →ₗ[F] A'}
    (e : A ≃ₗ[F] A') (he : ∀ x y : A, e (μ x y) = μ' (e x) (e y))
    (h : Research.Zpd.IsZPD μ) : Research.Zpd.IsZPD μ' := by
  intro φ' hφ'
  -- Pull back the bilinear form along e.
  let φ : A →ₗ[F] A →ₗ[F] F :=
    LinearMap.mk₂ F (fun x y => φ' (e x) (e y))
      (by intro x₁ x₂ y; simp only [map_add, LinearMap.add_apply])
      (by intro c x y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (by intro x y₁ y₂; simp only [map_add])
      (by intro c x y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
  have hφzero : ∀ x y : A, μ x y = 0 → φ x y = 0 := by
    intro x y hxy
    have h1 : μ' (e x) (e y) = 0 := by
      rw [← he x y, hxy, map_zero]
    exact hφ' (e x) (e y) h1
  obtain ⟨τ, hτ⟩ := h φ hφzero
  refine ⟨τ.comp e.symm.toLinearMap, ?_⟩
  intro x' y'
  set x : A := e.symm x' with hxdef
  set y : A := e.symm y' with hydef
  have hx : e x = x' := e.apply_symm_apply x'
  have hy : e y = y' := e.apply_symm_apply y'
  have hval : φ x y = φ' x' y' := by
    simp only [φ, LinearMap.mk₂_apply, hx, hy]
  have heq : e.symm (μ' x' y') = μ x y := by
    rw [← hx, ← hy, ← he x y, e.symm_apply_apply]
  change φ' x' y' = τ (e.symm (μ' x' y'))
  calc φ' x' y' = φ x y := hval.symm
    _ = τ (μ x y) := hτ x y
    _ = τ (e.symm (μ' x' y')) := by rw [heq]

/-- Equivalence version of zpd transport along a linear equivalence. -/
lemma isZPD_iff_linearEquiv {A A' : Type*}
    [Ring A] [Algebra F A] [Ring A'] [Algebra F A']
    {μ : A →ₗ[F] A →ₗ[F] A} {μ' : A' →ₗ[F] A' →ₗ[F] A'}
    (e : A ≃ₗ[F] A') (he : ∀ x y : A, e (μ x y) = μ' (e x) (e y)) :
    Research.Zpd.IsZPD μ ↔ Research.Zpd.IsZPD μ' := by
  constructor
  · exact isZPD_of_linearEquiv e he
  · apply isZPD_of_linearEquiv e.symm
    intro x' y'
    have h := he (e.symm x') (e.symm y')
    simp only [e.apply_symm_apply] at h
    rw [← h, e.symm_apply_apply]

/-! ## Finite products of zero product determined algebras -/

/-- A finite product of zpd algebras (componentwise multiplication) is zpd. -/
lemma isZPDAlgebra_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]
    (h : ∀ i, Research.Zpd.IsZPDAlgebra (K := F) (A := A i)) :
    Research.Zpd.IsZPDAlgebra (K := F) (A := (i : ι) → A i) := by
  intro φ hφzero
  -- Restrict φ to the i-th component using the idempotent `Pi.single i 1`.
  let φi : ∀ i, A i →ₗ[F] A i →ₗ[F] F := fun i =>
    LinearMap.mk₂ F (fun a b => φ (Pi.single i a) (Pi.single i b))
      (by intro a₁ a₂ b; simp only [Pi.single_add, map_add, LinearMap.add_apply])
      (by intro c a b; simp only [Pi.single_smul, map_smul, LinearMap.smul_apply, smul_eq_mul])
      (by intro a b₁ b₂; simp only [Pi.single_add, map_add, LinearMap.add_apply])
      (by intro c a b; simp only [Pi.single_smul, map_smul, LinearMap.smul_apply, smul_eq_mul])
  have hφi_zero : ∀ i (a b : A i), a * b = 0 → φi i a b = 0 := by
    intro i a b hab
    have hsingle : Pi.single i a * Pi.single i b = 0 := by
      rw [← Pi.single_mul, hab, Pi.single_zero]
    exact hφzero _ _ hsingle
  choose τi hτi using fun i => h i (φi i) (hφi_zero i)
  -- Global functional obtained by summing the component functionals.
  let τ : ((i : ι) → A i) →ₗ[F] F :=
    { toFun := fun z => ∑ i, τi i (z i)
      map_add' := by
        intro x y
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum] }
  refine ⟨τ, ?_⟩
  intro x y
  -- Expand x and y into their components and use bilinearity.
  have hx : ∑ i, Pi.single i (x i) = x := Finset.univ_sum_single x
  have hy : ∑ i, Pi.single i (y i) = y := Finset.univ_sum_single y
  have hxy : φ x y =
      ∑ i, ∑ j, φ (Pi.single i (x i)) (Pi.single j (y j)) := by
    conv_lhs => rw [← hx, ← hy]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  have hdiag : ∀ i, φ (Pi.single i (x i)) (Pi.single i (y i)) =
      τi i (x i * y i) := by
    intro i
    have h := hτi i (x i) (y i)
    simpa [φi] using h
  have hoff : ∀ i j, i ≠ j →
      φ (Pi.single i (x i)) (Pi.single j (y j)) = 0 := by
    intro i j hij
    have hprod : Pi.single i (x i) * Pi.single j (y j) = 0 := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp [Pi.single_eq_of_ne hij, Pi.mul_apply]
      · simp [Pi.single_eq_of_ne hki, Pi.mul_apply]
    exact hφzero _ _ hprod
  have hsplit : φ x y = ∑ i, τi i (x i * y i) := by
    rw [hxy]
    calc ∑ i, ∑ j, φ (Pi.single i (x i)) (Pi.single j (y j))
        = ∑ i, φ (Pi.single i (x i)) (Pi.single i (y i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            exact hoff i j (Ne.symm hji)
          · intro hi
            exact absurd (Finset.mem_univ i) hi
      _ = ∑ i, τi i (x i * y i) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hdiag i
  rw [hsplit]
  change ∑ i, τi i (x i * y i) = τ (x * y)
  simp only [τ, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply]

/-! ## Scalar bilinear forms over a field -/

/-- The scalar bilinear form `b_P(x,y) = x ⬝ᵥ (P *ᵥ y)` attached to a scalar matrix. -/
def matrixBilin (n : ℕ) (P : Matrix (Fin n) (Fin n) F) :
    (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => x ⬝ᵥ (P *ᵥ y))
    (by intro x₁ x₂ y; rw [add_dotProduct])
    (by intro c x y; rw [smul_dotProduct, smul_eq_mul])
    (by intro x y₁ y₂; rw [Matrix.mulVec_add, dotProduct_add])
    (by intro c x y; rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul])

@[simp]
lemma matrixBilin_apply (n : ℕ) (P : Matrix (Fin n) (Fin n) F)
    (x y : Fin n → F) :
    matrixBilin (F := F) n P x y = x ⬝ᵥ (P *ᵥ y) := rfl

/-- Evaluation of the scalar bilinear form of a diagonal matrix. -/
lemma matrixBilin_diagonal_apply {n : ℕ} (D : Fin n → F)
    (x y : Fin n → F) :
    matrixBilin (F := F) n (Matrix.diagonal D) x y =
      ∑ i, x i * (D i * y i) := by
  simp only [matrixBilin_apply, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Every bilinear form on `F^n` is the sum of its coefficients against the standard basis. -/
lemma bilin_eq_sum_coeff {n : ℕ} (ψ : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F)
    (x y : Fin n → F) :
    ψ x y = ∑ i, ∑ j,
      ψ (Pi.single i (1 : F)) (Pi.single j (1 : F)) * x i * y j := by
  let e : Fin n → (Fin n → F) := fun i => Pi.single i (1 : F)
  have hsingle : ∀ (i : Fin n) (a : F), Pi.single i a = a • e i := by
    intro i a
    simpa [e] using (Pi.single_smul (f := fun _ : Fin n => F) i a (1 : F))
  have hx : x = ∑ i, x i • e i := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    apply Finset.sum_congr rfl
    intro i _
    exact hsingle i (x i)
  have hy : y = ∑ j, y j • e j := by
    conv_lhs => rw [← Finset.univ_sum_single y]
    apply Finset.sum_congr rfl
    intro j _
    exact hsingle j (y j)
  have hxexp : ψ x y = ∑ i, x i * ψ (e i) y := by
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    simp only [LinearMap.smul_apply, smul_eq_mul]
  have hyexp : ∀ i, ψ (e i) y = ∑ j, y j * ψ (e i) (e j) := by
    intro i
    conv_lhs => rw [hy]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [hxexp]
  apply Finset.sum_congr rfl
  intro i _
  rw [hyexp i]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Over a field, every bilinear form vanishing on the zero locus of a diagonal
bilinear form is a scalar multiple of it. -/
lemma diagonal_form_factor {n : ℕ} (D : Fin n → F)
    (ψ : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F)
    (hψ : ∀ x y : Fin n → F,
      matrixBilin (F := F) n (Matrix.diagonal D) x y = 0 → ψ x y = 0) :
    ∃ c : F, ∀ x y : Fin n → F,
      ψ x y = c * matrixBilin (F := F) n (Matrix.diagonal D) x y := by
  classical
  let A : Matrix (Fin n) (Fin n) F :=
    fun i j => ψ (Pi.single i (1 : F)) (Pi.single j (1 : F))
  -- The coefficients off the diagonal vanish.
  have hoff : ∀ i j : Fin n, i ≠ j → A i j = 0 := by
    intro i j hij
    apply hψ
    rw [matrixBilin_diagonal_apply]
    simp [Pi.single_apply, hij, Ne.symm hij]
  -- Diagonal coefficients at positions with `D i = 0` vanish.
  have hzero : ∀ i : Fin n, D i = 0 → A i i = 0 := by
    intro i hi
    apply hψ
    rw [matrixBilin_diagonal_apply]
    simp [Pi.single_apply, hi]
  -- Diagonal coefficients at active positions are proportional to `D i`.
  have hactive_ratio : ∀ i j : Fin n, D i ≠ 0 → D j ≠ 0 → A i i * D j = A j j * D i := by
    intro i j hi hj
    by_cases hij : i = j
    · subst hij; ring
    · let ei : Fin n → F := Pi.single i (1 : F)
      let ej : Fin n → F := Pi.single j (1 : F)
      let c : F := -D i / D j
      have hc : D j * c = -D i := by
        simp only [c]
        field_simp [hj]
      have hzero' : matrixBilin (F := F) n (Matrix.diagonal D) (ei + ej) (ei + c • ej) = 0 := by
        rw [matrixBilin_diagonal_apply]
        have hterm : ∀ k : Fin n,
            (ei + ej) k * (D k * (ei + c • ej) k) =
              if k = i then D i else if k = j then D j * c else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki
            simp [ei, ej, Pi.single_apply, hij]
          · by_cases hkj : k = j
            · subst hkj
              simp [ei, ej, Pi.single_apply, hki, Ne.symm hij]
            · simp [ei, ej, Pi.single_apply, hki, hkj]
        simp_rw [hterm]
        have hsum_ij : (∑ k : Fin n,
            (if k = i then D i else if k = j then D j * c else 0)) =
            D i + D j * c := by
          let f : Fin n → F := fun k =>
            if k = i then D i else if k = j then D j * c else 0
          change ∑ k, f k = D i + D j * c
          rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
          have hfi : f i = D i := by simp [f]
          have herase : ∑ k ∈ Finset.univ.erase i, f k = D j * c := by
            have hsum := Finset.sum_eq_single (s := Finset.univ.erase i) (f := f) j
              (by
                intro b hb hbj
                have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
                simp [f, hbi, hbj])
              (by
                intro hjnot
                have hmem : j ∈ Finset.univ.erase i :=
                  Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
                exact absurd hmem hjnot)
            rw [hsum]
            simp [f, Ne.symm hij]
          rw [hfi, herase]
        rw [hsum_ij, hc]
        ring
      have hψval := hψ _ _ hzero'
      have hAeval : ψ (ei + ej) (ei + c • ej) = A i i + c * A j j := by
        have h1 : ψ (ei + ej) (ei + c • ej) =
            ψ ei ei + c * ψ ei ej + ψ ej ei + c * ψ ej ej := by
          simp only [map_add, map_smul, LinearMap.add_apply, smul_eq_mul]
          ring
        rw [h1]
        have h1a : ψ ei ej = A i j := rfl
        have h2a : ψ ej ei = A j i := rfl
        have h3a : ψ ej ej = A j j := rfl
        have h4a : ψ ei ei = A i i := rfl
        rw [h1a, h2a, hoff i j hij, hoff j i (Ne.symm hij)]
        simp only [A]
        ring
      rw [hAeval] at hψval
      have hAi : A i i = -c * A j j := by linear_combination hψval
      calc A i i * D j = (-c * A j j) * D j := by rw [hAi]
        _ = A j j * (-(D j * c)) := by ring
        _ = A j j * D i := by rw [hc]; ring
  -- Produce a single scalar `c`.
  let c : F := if h : ∃ i : Fin n, D i ≠ 0 then A (Classical.choose h) (Classical.choose h) /
      D (Classical.choose h) else 0
  have hdiag : ∀ i : Fin n, A i i = c * D i := by
    intro i
    by_cases hi : D i = 0
    · rw [hi, hzero i hi, mul_zero]
    · have hex : ∃ k : Fin n, D k ≠ 0 := ⟨i, hi⟩
      let k : Fin n := Classical.choose hex
      have hck : D k ≠ 0 := Classical.choose_spec hex
      have hc : c = A k k / D k := by
        simp only [c, hex, dite_true, k]
      have hratio := hactive_ratio i k hi hck
      rw [hc]
      field_simp [hi, hck]
      exact hratio
  refine ⟨c, ?_⟩
  intro x y
  rw [bilin_eq_sum_coeff ψ x y, matrixBilin_diagonal_apply]
  -- Kill off-diagonal summands, then substitute `A i i = c * D i`.
  have hsum : ∑ i, ∑ j, A i j * x i * y j = ∑ i, A i i * x i * y i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [hoff i j (Ne.symm hji), zero_mul, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  simp_rw [hdiag]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring


/-- The scalar bilinear form can be written with `vecMul`. -/
lemma matrixBilin_eq_vecMul_dot {n : ℕ} (P : Matrix (Fin n) (Fin n) F)
    (x y : Fin n → F) :
    matrixBilin (F := F) n P x y = Matrix.vecMul x P ⬝ᵥ y := by
  rw [matrixBilin_apply, Matrix.dotProduct_mulVec]

/-- Compatibility of the scalar bilinear form with multiplying the variables by
fixed matrices. -/
lemma matrixBilin_vecMul_mulVec {n : ℕ} (P V U : Matrix (Fin n) (Fin n) F)
    (u v : Fin n → F) :
    matrixBilin (F := F) n P (Matrix.vecMul u V) (U *ᵥ v) =
      matrixBilin (F := F) n (V * P * U) u v := by
  rw [matrixBilin_eq_vecMul_dot, matrixBilin_eq_vecMul_dot]
  rw [Matrix.dotProduct_mulVec (Matrix.vecMul (Matrix.vecMul u V) P) U v]
  simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc]

/-- Over a field, every bilinear form vanishing on the zero set of `b_P` is a
scalar multiple of `b_P`. -/
lemma scalar_form_factor {n : ℕ} (P : Matrix (Fin n) (Fin n) F)
    (ψ : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F)
    (hψ : ∀ x y : Fin n → F,
      matrixBilin (F := F) n P x y = 0 → ψ x y = 0) :
    ∃ c : F, ∀ x y : Fin n → F,
      ψ x y = c * matrixBilin (F := F) n P x y := by
  classical
  -- Put `P` in diagonal form by elementary row and column operations.
  obtain ⟨L, L', D, hLPU⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal P
  let V : Matrix (Fin n) (Fin n) F :=
    (L.map Matrix.TransvectionStruct.toMatrix).prod
  let U : Matrix (Fin n) (Fin n) F :=
    (L'.map Matrix.TransvectionStruct.toMatrix).prod
  have hVPU : V * P * U = Matrix.diagonal D := hLPU
  have hVunit : IsUnit V := by
    refine IsUnit.of_mul_eq_one
      (L.reverse.map (Matrix.TransvectionStruct.toMatrix ∘
        Matrix.TransvectionStruct.inv)).prod ?_
    simpa [V] using Matrix.TransvectionStruct.prod_mul_reverse_inv_prod L
  have hUunit : IsUnit U := by
    refine IsUnit.of_mul_eq_one
      (L'.reverse.map (Matrix.TransvectionStruct.toMatrix ∘
        Matrix.TransvectionStruct.inv)).prod ?_
    simpa [U] using Matrix.TransvectionStruct.prod_mul_reverse_inv_prod L'
  have hVTunit : IsUnit Vᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det] at hVunit ⊢
    simpa [Matrix.det_transpose] using hVunit
  -- The two invertible changes of variables `u ↦ u ᵥ* V` and `v ↦ U *ᵥ v`.
  let e₁ : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    Matrix.toLinearEquiv' Vᵀ hVTunit.invertible
  let e₂ : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    Matrix.toLinearEquiv' U hUunit.invertible
  have he₁ : ∀ u : Fin n → F, e₁ u = Matrix.vecMul u V := by
    intro u
    change ((Matrix.toLinearEquiv' Vᵀ hVTunit.invertible :
      (Fin n → F) →ₗ[F] (Fin n → F)) u) = Matrix.vecMul u V
    rw [Matrix.toLinearEquiv'_apply, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
  have he₂ : ∀ v : Fin n → F, e₂ v = U *ᵥ v := by
    intro v
    change ((Matrix.toLinearEquiv' U hUunit.invertible :
      (Fin n → F) →ₗ[F] (Fin n → F)) v) = U *ᵥ v
    rw [Matrix.toLinearEquiv'_apply, Matrix.mulVecLin_apply]
  -- The pullback of `ψ` along the two changes of variables.
  let ψ' : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F :=
    LinearMap.mk₂ F (fun u v => ψ (e₁ u) (e₂ v))
      (by intro u₁ u₂ v; simp only [map_add, LinearMap.add_apply])
      (by intro c u v; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (by intro u v₁ v₂; simp only [map_add, LinearMap.add_apply])
      (by intro c u v; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
  have hPB : ∀ u v : Fin n → F,
      matrixBilin (F := F) n P (e₁ u) (e₂ v) =
        matrixBilin (F := F) n (Matrix.diagonal D) u v := by
    intro u v
    rw [he₁, he₂, matrixBilin_vecMul_mulVec, hVPU]
  have hψ' : ∀ u v : Fin n → F,
      matrixBilin (F := F) n (Matrix.diagonal D) u v = 0 → ψ' u v = 0 := by
    intro u v huv
    have hval : ψ' u v = ψ (e₁ u) (e₂ v) := rfl
    rw [hval]
    apply hψ
    rw [hPB]
    exact huv
  obtain ⟨c, hc⟩ := diagonal_form_factor D ψ' hψ'
  refine ⟨c, ?_⟩
  intro x y
  let u : Fin n → F := e₁.symm x
  let v : Fin n → F := e₂.symm y
  have hx : e₁ u = x := e₁.apply_symm_apply x
  have hy : e₂ v = y := e₂.apply_symm_apply y
  have hval : ψ' u v = ψ x y := by
    simp only [ψ', LinearMap.mk₂_apply, hx, hy]
  calc ψ x y = ψ' u v := hval.symm
    _ = c * matrixBilin (F := F) n (Matrix.diagonal D) u v := hc u v
    _ = c * matrixBilin (F := F) n P (e₁ u) (e₂ v) := by rw [hPB]
    _ = c * matrixBilin (F := F) n P x y := by rw [hx, hy]


/-! ## The scalar-field Munn algebra is zero product determined -/

/-- The matrix whose `i`-th row is `u` and whose other rows are zero. -/
def rowMat {n : ℕ} (i : Fin n) (u : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  fun a b => if a = i then u b else 0

/-- The matrix whose `l`-th column is `v` and whose other columns are zero. -/
def colMat {n : ℕ} (l : Fin n) (v : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  fun a b => if b = l then v a else 0

/-- `rowMat i` as a linear map. -/
def rowMatLin {n : ℕ} (i : Fin n) : (Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F :=
  { toFun := fun u => rowMat (F := F) i u
    map_add' := by
      intro u v
      ext a b
      by_cases h : a = i <;> simp [rowMat, h]
    map_smul' := by
      intro c u
      ext a b
      by_cases h : a = i <;> simp [rowMat, h] }

/-- `colMat l` as a linear map. -/
def colMatLin {n : ℕ} (l : Fin n) : (Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F :=
  { toFun := fun v => colMat (F := F) l v
    map_add' := by
      intro u v
      ext a b
      by_cases h : b = l <;> simp [colMat, h]
    map_smul' := by
      intro c u
      ext a b
      by_cases h : b = l <;> simp [colMat, h] }

@[simp]
lemma rowMatLin_apply {n : ℕ} (i : Fin n) (u : Fin n → F) :
    rowMatLin (F := F) i u = rowMat (F := F) i u := rfl

@[simp]
lemma colMatLin_apply {n : ℕ} (l : Fin n) (v : Fin n → F) :
    colMatLin (F := F) l v = colMat (F := F) l v := rfl

/-- Every matrix is the sum of its rows. -/
lemma sum_rowMat {n : ℕ} (X : Matrix (Fin n) (Fin n) F) :
    ∑ i, rowMat (F := F) i (fun j => X i j) = X := by
  ext a b
  simp only [Matrix.sum_apply, rowMat]
  rw [Finset.sum_eq_single a]
  · simp only [if_true]
  · intro i _ hia
    have hai : ¬ a = i := fun h => hia h.symm
    simp [hai]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Every matrix is the sum of its columns. -/
lemma sum_colMat {n : ℕ} (Y : Matrix (Fin n) (Fin n) F) :
    ∑ l, colMat (F := F) l (fun k => Y k l) = Y := by
  ext a b
  simp only [Matrix.sum_apply, colMat]
  rw [Finset.sum_eq_single b]
  · simp only [if_true]
  · intro l _ hlb
    have hbl : ¬ b = l := fun h => hlb h.symm
    simp [hbl]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Entry computation for a row matrix times `P` times a column matrix. -/
lemma rowMat_mul_P_mul_colMat_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) F)
    (i l : Fin n) (u v : Fin n → F) (a b : Fin n) :
    (rowMat (F := F) i u * P * colMat (F := F) l v) a b =
      if a = i ∧ b = l then matrixBilin (F := F) n P u v else 0 := by
  by_cases hai : a = i
  · by_cases hbl : b = l
    · subst hai
      subst hbl
      simp only [if_true, and_self]
      -- Reduce the left side to a double sum and rearrange.
      rw [matrixBilin_apply]
      simp only [Matrix.mul_apply, rowMat, colMat, dotProduct, Matrix.mulVec,
        if_true]
      calc (∑ k : Fin n, (∑ j : Fin n, u j * P j k) * v k)
          = ∑ k : Fin n, ∑ j : Fin n, (u j * P j k) * v k := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.sum_mul]
        _ = ∑ j : Fin n, ∑ k : Fin n, (u j * P j k) * v k := Finset.sum_comm
        _ = ∑ j : Fin n, u j * ∑ k : Fin n, P j k * v k := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
    · have hnot : ¬ (a = i ∧ b = l) := fun h => hbl h.2
      simp only [hnot, if_false]
      simp only [Matrix.mul_apply, rowMat, colMat, hai, hbl, if_true, if_false,
        zero_mul, mul_zero, Finset.sum_const_zero]
  · have hnot : ¬ (a = i ∧ b = l) := fun h => hai h.1
    simp only [hnot, if_false]
    simp only [Matrix.mul_apply, rowMat, colMat, hai, if_false, zero_mul, mul_zero,
      Finset.sum_const_zero]

/-- Evaluation of `matrixBilin` on a row and a column of two matrices. -/
lemma matrixBilin_row_col {n : ℕ} (P X Y : Matrix (Fin n) (Fin n) F) (i l : Fin n) :
    matrixBilin (F := F) n P (fun j => X i j) (fun k => Y k l) = (X * P * Y) i l := by
  rw [matrixBilin_eq_vecMul_dot]
  have hrow : Matrix.vecMul (fun j => X i j) P = fun k => (X * P) i k := by
    ext k
    simp [dotProduct, Matrix.vecMul, Matrix.mul_apply]
  rw [hrow]
  simp [dotProduct, Matrix.mul_apply]

/-- The Munn algebra over a field is zero product determined, in every characteristic. -/
theorem munnIsZPD_field {n : ℕ} (P : Matrix (Fin n) (Fin n) F) :
    MunnIsZPD (F := F) F n P := by
  intro φ hφzero
  -- The `(i,l)` component bilinear form of `φ` on rows and columns.
  let ψ : ∀ i l : Fin n, (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F := fun i l =>
    LinearMap.mk₂ F (fun u v => φ (rowMatLin i u) (colMatLin l v))
      (by intro u₁ u₂ v; simp only [map_add, LinearMap.add_apply])
      (by intro c u v; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (by intro u v₁ v₂; simp only [map_add, LinearMap.add_apply])
      (by intro c u v; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
  have hψzero : ∀ i l (u v : Fin n → F),
      matrixBilin (F := F) n P u v = 0 → ψ i l u v = 0 := by
    intro i l u v huv
    apply hφzero
    ext a b
    simp only [munnBilin_apply, Matrix.zero_apply, rowMatLin_apply, colMatLin_apply]
    rw [rowMat_mul_P_mul_colMat_apply P i l u v a b]
    simp [huv]
  choose c hc using fun i l =>
    scalar_form_factor P (ψ i l) (hψzero i l)
  -- The global functional `τ(Z) = ∑_{i,l} c_{i,l} Z_{i,l}`.
  let τ : Matrix (Fin n) (Fin n) F →ₗ[F] F :=
    { toFun := fun Z => ∑ i, ∑ l, c i l * Z i l
      map_add' := by
        intro Z W
        simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a Z
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        ring }
  refine ⟨τ, ?_⟩
  intro X Y
  have hX := sum_rowMat (F := F) X
  have hY := sum_colMat (F := F) Y
  -- Expand φ in the row-column decomposition.
  have hφXY : φ X Y = ∑ i, ∑ l, ψ i l (fun j => X i j) (fun k => Y k l) := by
    conv_lhs => rw [← hX, ← hY]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    simp only [ψ, LinearMap.mk₂_apply, rowMatLin_apply, colMatLin_apply]
  rw [hφXY]
  have hterm : ∀ i l : Fin n,
      ψ i l (fun j => X i j) (fun k => Y k l) =
        c i l * (X * P * Y) i l := by
    intro i l
    rw [hc i l]
    rw [matrixBilin_row_col P X Y i l]
  simp_rw [hterm]
  rfl


/-! ## Finite products of bilinear multiplications -/

/-- Componentwise bilinear multiplication on a finite product of modules. -/
def piBilin {ι : Type*} {A : ι → Type*} [∀ t, Ring (A t)] [∀ t, Algebra F (A t)]
    (μ : ∀ t, A t →ₗ[F] A t →ₗ[F] A t) :
    (∀ t, A t) →ₗ[F] (∀ t, A t) →ₗ[F] (∀ t, A t) :=
  LinearMap.mk₂ F (fun x y t => μ t (x t) (y t))
    (by intro x₁ x₂ y; ext t; simp only [Pi.add_apply, map_add, LinearMap.add_apply])
    (by intro c x y; ext t; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul])
    (by intro x y₁ y₂; ext t; simp only [Pi.add_apply, map_add, LinearMap.add_apply])
    (by intro c x y; ext t; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul])

@[simp]
lemma piBilin_apply {ι : Type*} {A : ι → Type*} [∀ t, Ring (A t)] [∀ t, Algebra F (A t)]
    (μ : ∀ t, A t →ₗ[F] A t →ₗ[F] A t) (x y : ∀ t, A t) (t : ι) :
    piBilin (F := F) μ x y t = μ t (x t) (y t) := rfl

/-- A finite product of zpd bilinear multiplications is zpd. -/
lemma isZPD_pi_bilin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ t, Ring (A t)] [∀ t, Algebra F (A t)]
    {μ : ∀ t, A t →ₗ[F] A t →ₗ[F] A t}
    (h : ∀ t, Research.Zpd.IsZPD (μ t)) :
    Research.Zpd.IsZPD (piBilin (F := F) μ) := by
  intro φ hφzero
  let φi : ∀ t, A t →ₗ[F] A t →ₗ[F] F := fun t =>
    LinearMap.mk₂ F (fun a b => φ (Pi.single t a) (Pi.single t b))
      (by intro a₁ a₂ b; simp only [Pi.single_add, map_add, LinearMap.add_apply])
      (by intro c a b; simp only [Pi.single_smul, map_smul, LinearMap.smul_apply,
            smul_eq_mul])
      (by intro a b₁ b₂; simp only [Pi.single_add, map_add, LinearMap.add_apply])
      (by intro c a b; simp only [Pi.single_smul, map_smul, LinearMap.smul_apply,
            smul_eq_mul])
  have hφi_zero : ∀ t (a b : A t), μ t a b = 0 → φi t a b = 0 := by
    intro t a b hab
    apply hφzero
    ext s
    by_cases hst : s = t
    · subst hst
      simp only [piBilin_apply, Pi.single_eq_same, hab, Pi.zero_apply]
    · simp only [piBilin_apply, Pi.single_eq_of_ne hst, map_zero, Pi.zero_apply]
  choose τt hτt using fun t => h t (φi t) (hφi_zero t)
  let τ : (∀ t, A t) →ₗ[F] F :=
    { toFun := fun z => ∑ t, τt t (z t)
      map_add' := by
        intro x y
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum] }
  refine ⟨τ, ?_⟩
  intro x y
  have hx : ∑ t, Pi.single t (x t) = x := Finset.univ_sum_single x
  have hy : ∑ t, Pi.single t (y t) = y := Finset.univ_sum_single y
  have hxy : φ x y = ∑ t, ∑ s, φ (Pi.single t (x t)) (Pi.single s (y s)) := by
    conv_lhs => rw [← hx, ← hy]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  have hdiag : ∀ t, φ (Pi.single t (x t)) (Pi.single t (y t)) =
      τt t (μ t (x t) (y t)) := by
    intro t
    have hh := hτt t (x t) (y t)
    simpa [φi] using hh
  have hoff : ∀ t s, t ≠ s → φ (Pi.single t (x t)) (Pi.single s (y s)) = 0 := by
    intro t s hts
    apply hφzero
    ext r
    by_cases hrt : r = t
    · subst hrt
      simp only [piBilin_apply, Pi.single_eq_same, Pi.single_eq_of_ne hts,
        map_zero, LinearMap.zero_apply, Pi.zero_apply]
    · simp only [piBilin_apply, Pi.single_eq_of_ne hrt, map_zero, LinearMap.zero_apply,
        Pi.zero_apply]
  have hsplit : φ x y = ∑ t, τt t (μ t (x t) (y t)) := by
    rw [hxy]
    calc ∑ t, ∑ s, φ (Pi.single t (x t)) (Pi.single s (y s))
        = ∑ t, φ (Pi.single t (x t)) (Pi.single t (y t)) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_eq_single t]
          · intro s _ hst
            exact hoff t s (Ne.symm hst)
          · intro ht; exact absurd (Finset.mem_univ t) ht
      _ = ∑ t, τt t (μ t (x t) (y t)) := by
          apply Finset.sum_congr rfl
          intro t _
          exact hdiag t
  rw [hsplit]
  change ∑ t, τt t (μ t (x t) (y t)) = τ (piBilin (F := F) μ x y)
  simp only [τ, LinearMap.coe_mk, AddHom.coe_mk, piBilin_apply]

/-! ## Finite products of copies of the base field -/

/-- Splitting a matrix over `ι → F` into its `ι` scalar components. -/
def splitMatrixLin (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Matrix (Fin n) (Fin n) (ι → F) →ₗ[F]
      (∀ t : ι, Matrix (Fin n) (Fin n) F) :=
  { toFun := fun X t i j => X i j t
    map_add' := by
      intro X Y
      ext t i j
      rfl
    map_smul' := by
      intro c X
      ext t i j
      change c * X i j t = ((RingHom.id F) c) • X i j t
      rw [RingHom.id_apply, smul_eq_mul] }

/-- Joining `ι` scalar matrices into a matrix over `ι → F`. -/
def joinMatrixLin (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    (∀ t : ι, Matrix (Fin n) (Fin n) F) →ₗ[F]
      Matrix (Fin n) (Fin n) (ι → F) :=
  { toFun := fun Y i j t => Y t i j
    map_add' := by
      intro Y Z
      ext i j t
      rfl
    map_smul' := by
      intro c Y
      ext i j t
      change c * Y t i j = ((RingHom.id F) c) • Y t i j
      rw [RingHom.id_apply, smul_eq_mul] }

/-- The linear equivalence between `M_n(ι → F)` and `ι → M_n(F)`. -/
def splitMatrixEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Matrix (Fin n) (Fin n) (ι → F) ≃ₗ[F]
      (∀ t : ι, Matrix (Fin n) (Fin n) F) :=
  LinearEquiv.ofLinear (splitMatrixLin ι n) (joinMatrixLin ι n)
    (by ext Y t i j; rfl)
    (by ext X i j t; rfl)

@[simp]
lemma splitMatrixEquiv_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)
    (X : Matrix (Fin n) (Fin n) (ι → F)) (t : ι) (i j : Fin n) :
    splitMatrixEquiv (F := F) ι n X t i j = X i j t := rfl

/-- The scalar component of a sandwich matrix. -/
def blockOf {ι : Type*} (n : ℕ) (P : Matrix (Fin n) (Fin n) (ι → F)) (t : ι) :
    Matrix (Fin n) (Fin n) F :=
  fun i j => P i j t

/-- Splitting commutes with the Munn product componentwise. -/
lemma splitMatrixEquiv_munnBilin {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (P : Matrix (Fin n) (Fin n) (ι → F))
    (X Y : Matrix (Fin n) (Fin n) (ι → F)) :
    splitMatrixEquiv (F := F) ι n (munnBilin (F := F) (ι → F) n P X Y) =
      piBilin (F := F) (fun t => munnBilin (F := F) F n (blockOf n P t))
        (splitMatrixEquiv (F := F) ι n X) (splitMatrixEquiv (F := F) ι n Y) := by
  ext t i j
  simp only [splitMatrixEquiv_apply, piBilin_apply, munnBilin_apply, blockOf,
    Matrix.mul_apply, Pi.mul_apply, Finset.sum_apply]

/-- Every Munn algebra over a finite product of copies of the field is zpd. -/
theorem munnIsZPD_pi_field {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (ι → F)) :
    MunnIsZPD (F := F) (ι → F) n P := by
  have hpi : Research.Zpd.IsZPD (piBilin (F := F)
      (fun t => munnBilin (F := F) F n (blockOf n P t))) :=
    isZPD_pi_bilin (fun t => munnIsZPD_field (blockOf n P t))
  exact (isZPD_iff_linearEquiv (splitMatrixEquiv (F := F) ι n)
    (splitMatrixEquiv_munnBilin n P)).mpr hpi


/-! ## Directed unions of unital subalgebras -/

/-- Part (i) of Theorem `thm:directed-unions`: a directed union of unital zpd
subalgebras is zpd. -/
theorem isZPDAlgebra_of_directed_union {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {B : Type*} [Ring B] [Algebra F B]
    (C : ι → Subalgebra F B)
    (hmono : ∀ {α β : ι}, α ≤ β → C α ≤ C β)
    (hunion : ∀ b : B, ∃ α, b ∈ C α)
    (hC : ∀ α, Research.Zpd.IsZPDAlgebra (K := F) (A := C α)) :
    Research.Zpd.IsZPDAlgebra (K := F) (A := B) := by
  intro φ hφzero
  -- Restrict φ to each unital subalgebra and use its zpd property.
  have hrestrict : ∀ α, ∃ τ : C α →ₗ[F] F,
      ∀ x y : C α, φ (x : B) (y : B) = τ (x * y) := by
    intro α
    let φC : C α →ₗ[F] C α →ₗ[F] F :=
      LinearMap.mk₂ F (fun x y => φ (x : B) (y : B))
        (by intro x₁ x₂ y; simp only [Subalgebra.coe_add, map_add, LinearMap.add_apply])
        (by intro c x y; simp only [Subalgebra.coe_smul, map_smul, LinearMap.smul_apply,
          smul_eq_mul])
        (by intro x y₁ y₂; simp only [Subalgebra.coe_add, map_add, LinearMap.add_apply])
        (by intro c x y; simp only [Subalgebra.coe_smul, map_smul, LinearMap.smul_apply,
          smul_eq_mul])
    have hφCzero : ∀ x y : C α, x * y = 0 → φC x y = 0 := by
      intro x y hxy
      apply hφzero
      have hxyB : (x : B) * (y : B) = 0 := by
        rw [← Subalgebra.coe_mul, hxy, Subalgebra.coe_zero]
      simpa [Research.Zpd.mulBilin] using hxyB
    obtain ⟨τ, hτ⟩ := hC α φC hφCzero
    refine ⟨τ, ?_⟩
    intro x y
    simpa [φC, Research.Zpd.mulBilin] using hτ x y
  choose τ hτ using hrestrict
  -- On `C α`, the functional is determined by `z ↦ φ z 1`.
  have hτone : ∀ α (z : C α), τ α z = φ (z : B) (1 : B) := by
    intro α z
    have h := hτ α z 1
    rw [mul_one] at h
    exact h.symm
  let τglobal : B →ₗ[F] F :=
    { toFun := fun z => φ z 1
      map_add' := by intro z w; simp only [map_add, LinearMap.add_apply]
      map_smul' := by
        intro c z
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
  refine ⟨τglobal, ?_⟩
  intro x y
  -- Find a common stage containing `x` and `y`.
  obtain ⟨αx, hx⟩ := hunion x
  obtain ⟨αy, hy⟩ := hunion y
  obtain ⟨α, hαx, hαy⟩ := exists_ge_ge αx αy
  have hxα : x ∈ C α := hmono hαx hx
  have hyα : y ∈ C α := hmono hαy hy
  let xα : C α := ⟨x, hxα⟩
  let yα : C α := ⟨y, hyα⟩
  calc φ x y = τ α (xα * yα) := hτ α xα yα
    _ = φ ((xα * yα : C α) : B) (1 : B) := hτone α (xα * yα)
    _ = τglobal (x * y) := by
      change φ ((xα * yα : C α) : B) (1 : B) = φ (x * y) 1
      have hcoeeq : ((xα * yα : C α) : B) = x * y := by
        rw [Subalgebra.coe_mul]
      rw [hcoeeq]

/-- Collecting a finite set of elements into one stage of a directed union. -/
lemma exists_stage_finset {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {B : Type*} [Ring B] [Algebra F B]
    (C : ι → Subalgebra F B)
    (hmono : ∀ {α β : ι}, α ≤ β → C α ≤ C β)
    (hunion : ∀ b : B, ∃ α, b ∈ C α)
    (S : Finset B) (α0 : ι) :
    ∃ β, α0 ≤ β ∧ ∀ b ∈ S, b ∈ C β := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨α0, le_rfl, by simp⟩
  | insert b S hb ih =>
    obtain ⟨β0, hα0β0, hS⟩ := ih
    obtain ⟨γ, hbγ⟩ := hunion b
    obtain ⟨β, hγβ, hβ0β⟩ := exists_ge_ge γ β0
    refine ⟨β, le_trans hα0β0 hβ0β, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hmono hγβ hbγ
    · exact hmono hβ0β (hS x hxS)

/-! ## Matrix lifting along subalgebra inclusions -/

/-- Coercion of a matrix over a subalgebra to a matrix over the ambient algebra. -/
def coerceMatrix {B : Type*} [Ring B] [Algebra F B] (C : Subalgebra F B) (n : ℕ)
    (X : Matrix (Fin n) (Fin n) C) : Matrix (Fin n) (Fin n) B :=
  fun i j => (X i j : B)

/-- The linear map underlying `coerceMatrix`. -/
def coerceMatrixLin {B : Type*} [Ring B] [Algebra F B] (C : Subalgebra F B) (n : ℕ) :
    Matrix (Fin n) (Fin n) C →ₗ[F] Matrix (Fin n) (Fin n) B :=
  { toFun := coerceMatrix C n
    map_add' := by
      intro X Y
      ext i j
      simp only [coerceMatrix, Matrix.add_apply, Subalgebra.coe_add]
    map_smul' := by
      intro c X
      ext i j
      simp only [coerceMatrix, Matrix.smul_apply, Subalgebra.coe_smul, smul_eq_mul,
        RingHom.id_apply] }

@[simp]
lemma coerceMatrixLin_apply {B : Type*} [Ring B] [Algebra F B] (C : Subalgebra F B) (n : ℕ)
    (X : Matrix (Fin n) (Fin n) C) :
    coerceMatrixLin C n X = coerceMatrix C n X := rfl

lemma coerceMatrixLin_injective {B : Type*} [Ring B] [Algebra F B] (C : Subalgebra F B) (n : ℕ) :
    Function.Injective (coerceMatrixLin C n) := by
  intro X Y hXY
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  have hval := congrFun (congrFun hXY i) j
  simpa [coerceMatrix] using hval

/-- Multiplication of matrix coerced from a subalgebra. -/
lemma coerceMatrix_mul {B : Type*} [Ring B] [Algebra F B] {C : Subalgebra F B} {n : ℕ}
    (X P Y : Matrix (Fin n) (Fin n) C) :
    coerceMatrix C n (X * P * Y) =
      coerceMatrix C n X * coerceMatrix C n P * coerceMatrix C n Y := by
  ext i j
  simp only [coerceMatrix, Matrix.mul_apply]
  push_cast
  rfl

/-- Inclusion of matrices induced by `C α ≤ C β`. -/
def liftMatrix {ι : Type*} {B : Type*} [Ring B] [Algebra F B] (C : ι → Subalgebra F B)
    {α β : ι} (h : C α ≤ C β) (n : ℕ)
    (X : Matrix (Fin n) (Fin n) (C α)) : Matrix (Fin n) (Fin n) (C β) :=
  fun i j => Subalgebra.inclusion h (X i j)

lemma coerceMatrix_liftMatrix {ι : Type*} {B : Type*} [Ring B] [Algebra F B]
    (C : ι → Subalgebra F B) {α β : ι} (h : C α ≤ C β) (n : ℕ)
    (X : Matrix (Fin n) (Fin n) (C α)) :
    coerceMatrix (C β) n (liftMatrix C h n X) =
      coerceMatrix (C α) n X := by
  ext i j
  simp only [coerceMatrix, liftMatrix, Subalgebra.coe_inclusion]

/-- The entries of a matrix form a finite set. -/
def matrixEntries {B : Type*} [DecidableEq B] (n : ℕ)
    (X : Matrix (Fin n) (Fin n) B) : Finset B :=
  Finset.univ.biUnion (fun i : Fin n =>
    Finset.univ.image (fun j : Fin n => X i j))

lemma matrixEntries_mem {B : Type*} [DecidableEq B] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) B) (i j : Fin n) :
    X i j ∈ matrixEntries n X := by
  classical
  rw [matrixEntries, Finset.mem_biUnion]
  refine ⟨i, Finset.mem_univ i, ?_⟩
  rw [Finset.mem_image]
  exact ⟨j, Finset.mem_univ j, rfl⟩

/-- A single matrix over a directed union lands in some stage. -/
lemma exists_stage_matrix {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {B : Type*} [Ring B] [Algebra F B]
    (C : ι → Subalgebra F B)
    (hmono : ∀ {α β : ι}, α ≤ β → C α ≤ C β)
    (hunion : ∀ b : B, ∃ α, b ∈ C α)
    {n : ℕ} (X : Matrix (Fin n) (Fin n) B) (α0 : ι) :
    ∃ β, α0 ≤ β ∧ ∀ i j : Fin n, X i j ∈ C β := by
  classical
  obtain ⟨β, hα0β, hβ⟩ := exists_stage_finset C hmono hunion (matrixEntries n X) α0
  exact ⟨β, hα0β, fun i j => hβ (X i j) (matrixEntries_mem X i j)⟩

/-- A finite family of matrices over a directed union lands in one stage. -/
lemma exists_stage_matrix_pairs {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {B : Type*} [Ring B] [Algebra F B]
    (C : ι → Subalgebra F B)
    (hmono : ∀ {α β : ι}, α ≤ β → C α ≤ C β)
    (hunion : ∀ b : B, ∃ α, b ∈ C α)
    {n : ℕ} (S : Finset (Matrix (Fin n) (Fin n) B × Matrix (Fin n) (Fin n) B))
    (α0 : ι) :
    ∃ β, α0 ≤ β ∧ ∀ p ∈ S,
      (∀ i j : Fin n, p.1 i j ∈ C β) ∧ (∀ i j : Fin n, p.2 i j ∈ C β) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨α0, le_rfl, by simp⟩
  | insert p S hp ih =>
    obtain ⟨β1, hα0β1, hS⟩ := ih
    obtain ⟨β2, hβ1β2, hp1⟩ := exists_stage_matrix C hmono hunion p.1 β1
    obtain ⟨β3, hβ2β3, hp2⟩ := exists_stage_matrix C hmono hunion p.2 β2
    refine ⟨β3, le_trans hα0β1 (le_trans hβ1β2 hβ2β3), ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact ⟨fun i j => hmono hβ2β3 (hp1 i j), hp2⟩
    · have hq := hS q hqS
      exact ⟨fun i j => hmono hβ2β3 (hmono hβ1β2 (hq.1 i j)),
        fun i j => hmono hβ2β3 (hmono hβ1β2 (hq.2 i j))⟩

/-- Part (ii) of Theorem `thm:directed-unions`: zpd of the Munn algebras at all
stages above `α0` transfers to the Munn algebra over the union. -/
theorem munnIsZPD_of_directed_union {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {B : Type*} [Ring B] [Algebra F B]
    (C : ι → Subalgebra F B)
    (hmono : ∀ {α β : ι}, α ≤ β → C α ≤ C β)
    (hunion : ∀ b : B, ∃ α, b ∈ C α)
    {n : ℕ} {α0 : ι}
    (P : Matrix (Fin n) (Fin n) (C α0))
    (hC : ∀ α (hα : α0 ≤ α),
      MunnIsZPD (F := F) (C α) n (liftMatrix C (hmono hα) n P)) :
    MunnIsZPD (F := F) B n (coerceMatrix (C α0) n P) := by
  let μB : Matrix (Fin n) (Fin n) B →ₗ[F] Matrix (Fin n) (Fin n) B →ₗ[F]
      Matrix (Fin n) (Fin n) B := munnBilin (F := F) B n (coerceMatrix (C α0) n P)
  rw [MunnIsZPD, Research.Zpd.isZPD_iff_ker_eq]
  refine le_antisymm ?_ (Research.Zpd.Z2_le_ker_tensorMul μB)
  intro T hT
  rw [LinearMap.mem_ker] at hT
  -- Decompose `T` as a finite sum of pure tensors.
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset T
  obtain ⟨β, hα0β, hβ⟩ := exists_stage_matrix_pairs C hmono hunion S α0
  let Pβ : Matrix (Fin n) (Fin n) (C β) := liftMatrix C (hmono hα0β) n P
  let μβ : Matrix (Fin n) (Fin n) (C β) →ₗ[F] Matrix (Fin n) (Fin n) (C β) →ₗ[F]
      Matrix (Fin n) (Fin n) (C β) := munnBilin (F := F) (C β) n Pβ
  let e : Matrix (Fin n) (Fin n) (C β) →ₗ[F] Matrix (Fin n) (Fin n) B :=
    coerceMatrixLin (C β) n
  have he_inj : Function.Injective e := coerceMatrixLin_injective (C β) n
  -- `e` intertwines the two Munn multiplications.
  have he_mul : ∀ X Y : Matrix (Fin n) (Fin n) (C β),
      e (μβ X Y) = μB (e X) (e Y) := by
    intro X Y
    change coerceMatrix (C β) n (X * Pβ * Y) =
      coerceMatrix (C β) n X * coerceMatrix (C α0) n P * coerceMatrix (C β) n Y
    rw [coerceMatrix_mul]
    have hP : coerceMatrix (C β) n Pβ = coerceMatrix (C α0) n P :=
      coerceMatrix_liftMatrix C (hmono hα0β) n P
    rw [hP, Matrix.mul_assoc]
  -- Push `T` down to stage `β` using `S.attach`.
  let Tβ : Matrix (Fin n) (Fin n) (C β) ⊗[F] Matrix (Fin n) (Fin n) (C β) :=
    ∑ p : {x // x ∈ S},
      (fun i j : Fin n => (⟨p.1.1 i j, (hβ p.1 p.2).1 i j⟩ : C β)) ⊗ₜ[F]
      (fun i j : Fin n => (⟨p.1.2 i j, (hβ p.1 p.2).2 i j⟩ : C β))
  have hmapT : TensorProduct.map e e Tβ = T := by
    have h1 : TensorProduct.map e e Tβ =
        ∑ p : {x // x ∈ S},
          coerceMatrix (C β) n
            (fun i j : Fin n => (⟨p.1.1 i j, (hβ p.1 p.2).1 i j⟩ : C β)) ⊗ₜ[F]
          coerceMatrix (C β) n
            (fun i j : Fin n => (⟨p.1.2 i j, (hβ p.1 p.2).2 i j⟩ : C β)) := by
      simp only [Tβ, map_sum, TensorProduct.map_tmul]
      rfl
    rw [h1]
    have h2 : (∑ p : {x // x ∈ S},
          coerceMatrix (C β) n
            (fun i j : Fin n => (⟨p.1.1 i j, (hβ p.1 p.2).1 i j⟩ : C β)) ⊗ₜ[F]
          coerceMatrix (C β) n
            (fun i j : Fin n => (⟨p.1.2 i j, (hβ p.1 p.2).2 i j⟩ : C β))) =
        ∑ p : {x // x ∈ S}, p.1.1 ⊗ₜ[F] p.1.2 := by
      apply Finset.sum_congr rfl
      intro p _
      congr 1 <;> ext i j <;> rfl
    rw [h2]
    exact (Finset.sum_coe_sort S (fun i : _ × _ => i.1 ⊗ₜ[F] i.2)).trans hS.symm
  -- `e` conjugates the two tensor multiplication maps.
  have he_tensor : ∀ W : Matrix (Fin n) (Fin n) (C β) ⊗[F]
      Matrix (Fin n) (Fin n) (C β),
      Research.Zpd.tensorMul μB (TensorProduct.map e e W) =
        e (Research.Zpd.tensorMul μβ W) := by
    intro W
    induction W using TensorProduct.induction_on with
    | zero => simp
    | tmul X Y =>
        simp only [TensorProduct.map_tmul, Research.Zpd.tensorMul_tmul]
        exact (he_mul X Y).symm
    | add W₁ W₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
  -- Hence `Tβ` is in the kernel at stage `β`.
  have hTβker : Research.Zpd.tensorMul μβ Tβ = 0 := by
    apply he_inj
    have h0 : e (Research.Zpd.tensorMul μβ Tβ) = 0 := by
      rw [← he_tensor Tβ, hmapT]
      exact hT
    simpa using h0
  have hTβZ2 : Tβ ∈ Research.Zpd.Z2 μβ := by
    have hzpdβ := hC β hα0β
    have hker := (Research.Zpd.isZPD_iff_ker_eq μβ).mp hzpdβ
    rw [← hker]
    exact LinearMap.mem_ker.mpr hTβker
  -- Images of zero-product tensors under `e` are zero-product tensors.
  have hZ2map : ∀ W ∈ Research.Zpd.Z2 μβ, TensorProduct.map e e W ∈ Research.Zpd.Z2 μB := by
    intro W hW
    rw [Research.Zpd.Z2] at hW ⊢
    induction hW using Submodule.span_induction with
    | mem t ht =>
        rcases ht with ⟨X, Y, hXY, rfl⟩
        have hXY' : μB (e X) (e Y) = 0 := by
          rw [← he_mul X Y, hXY]
          simp only [map_zero]
        rw [TensorProduct.map_tmul]
        exact Research.Zpd.tmul_mem_Z2 hXY'
    | zero => simp
    | add x y hx hy ihx ihy =>
        rw [map_add]
        exact Submodule.add_mem _ ihx ihy
    | smul c x hx ihx =>
        rw [map_smul]
        exact Submodule.smul_mem _ c ihx
  rw [← hmapT]
  exact hZ2map Tβ hTβZ2


/-! ## The algebra of eventually constant functions -/

/-- A function `I → F` is eventually constant if it is constant outside a finite set. -/
def IsEventuallyConstant {I F : Type*} (f : I → F) : Prop :=
  ∃ S : Set I, S.Finite ∧ ∃ a : F, ∀ i, i ∉ S → f i = a

/-- The unital `F`-subalgebra of `I → F` consisting of eventually constant functions. -/
def eventuallyConstant (I : Type*) (F : Type*) [Field F] : Subalgebra F (I → F) where
  carrier := {f | IsEventuallyConstant f}
  add_mem' := by
    rintro f g ⟨S, hS, a, hfa⟩ ⟨T, hT, b, hgb⟩
    refine ⟨S ∪ T, hS.union hT, a + b, ?_⟩
    intro i hi
    have hiS : i ∉ S := fun h => hi (Set.mem_union_left T h)
    have hiT : i ∉ T := fun h => hi (Set.mem_union_right S h)
    simp [hfa i hiS, hgb i hiT]
  zero_mem' := ⟨∅, Set.finite_empty, 0, by intro i _; rfl⟩
  mul_mem' := by
    rintro f g ⟨S, hS, a, hfa⟩ ⟨T, hT, b, hgb⟩
    refine ⟨S ∪ T, hS.union hT, a * b, ?_⟩
    intro i hi
    have hiS : i ∉ S := fun h => hi (Set.mem_union_left T h)
    have hiT : i ∉ T := fun h => hi (Set.mem_union_right S h)
    simp [hfa i hiS, hgb i hiT]
  one_mem' := ⟨∅, Set.finite_empty, 1, by intro i _; rfl⟩
  algebraMap_mem' := by
    intro r
    refine ⟨∅, Set.finite_empty, r, ?_⟩
    intro i _
    rfl

@[simp]
lemma eventuallyConstant_mem {I F : Type*} [Field F] {f : I → F} :
    f ∈ eventuallyConstant I F ↔ IsEventuallyConstant f := Iff.rfl

/-- The function obtained by extending `g` on `s` by its value on `Unit` outside `s`. -/
noncomputable def stageFun {I F : Type*} [DecidableEq I] (s : Finset I)
    (g : ({i : I // i ∈ s} ⊕ Unit) → F) : I → F :=
  fun i => if h : i ∈ s then g (Sum.inl ⟨i, h⟩) else g (Sum.inr ())

lemma stageFun_mem {I F : Type*} [Field F] [DecidableEq I] (s : Finset I)
    (g : ({i : I // i ∈ s} ⊕ Unit) → F) :
    IsEventuallyConstant (stageFun s g) := by
  refine ⟨(s : Set I), s.finite_toSet, g (Sum.inr ()), ?_⟩
  intro i hi
  simp only [stageFun]
  rw [dif_neg]
  exact hi

/-- The algebraic map from functions on `s ⊕ Unit` into the function algebra `I → F`. -/
noncomputable def stageAlgHom {I F : Type*} [Field F] [DecidableEq I] (s : Finset I) :
    (({i : I // i ∈ s} ⊕ Unit) → F) →ₐ[F] (I → F) where
  toFun := fun g => stageFun s g
  map_one' := by
    funext i
    simp only [stageFun]
    split_ifs <;> rfl
  map_mul' := by
    intro g h
    funext i
    simp only [stageFun, Pi.mul_apply]
    split_ifs <;> rfl
  map_zero' := by
    funext i
    simp only [stageFun, Pi.zero_apply]
    split_ifs <;> rfl
  map_add' := by
    intro g h
    funext i
    simp only [stageFun, Pi.add_apply]
    split_ifs <;> rfl
  map_smul' := by
    intro c g
    funext i
    simp only [stageFun, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> rfl
  commutes' := by
    intro r
    funext i
    simp only [stageFun]
    split_ifs <;> rfl

/-- Membership in the range of `stageAlgHom s` is exactly being constant outside `s`. -/
lemma mem_range_stageAlgHom_iff {I F : Type*} [Field F] [DecidableEq I]
    (s : Finset I) (f : I → F) :
    f ∈ (stageAlgHom (F := F) s).range ↔
      ∃ a : F, ∀ i, i ∉ s → f i = a := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g (Sum.inr ()), ?_⟩
    intro i hi
    change stageFun s g i = g (Sum.inr ())
    simp [stageFun, hi]
  · rintro ⟨a, ha⟩
    refine ⟨Sum.elim (fun i => f i.1) (fun _ => a), ?_⟩
    funext i
    change stageFun s (Sum.elim (fun i : {i // i ∈ s} => f i.1)
      (fun _ : Unit => a)) i = f i
    by_cases hi : i ∈ s
    · simp [stageFun, hi]
    · simp [stageFun, hi, ha i hi]

/-- Injectivity of `stageAlgHom s`. -/
lemma stageAlgHom_injective {I F : Type*} [Field F] [DecidableEq I] [Infinite I]
    (s : Finset I) : Function.Injective (stageAlgHom (F := F) s) := by
  intro g h hgh
  obtain ⟨i0, hi0⟩ := Infinite.exists_notMem_finset s
  ext x
  cases x with
  | inl y =>
      have hval := congrFun hgh y.1
      change stageFun s g y.1 = stageFun s h y.1 at hval
      simpa [stageFun, y.2] using hval
  | inr u =>
      cases u
      have hval := congrFun hgh i0
      change stageFun s g i0 = stageFun s h i0 at hval
      simpa [stageFun, hi0] using hval

/-- The range of `stageAlgHom s` as a subalgebra of the ambient function algebra. -/
noncomputable def stageSubalgebra {I F : Type*} [Field F] [DecidableEq I] (s : Finset I) :
    Subalgebra F (I → F) :=
  (stageAlgHom (F := F) s).range

/-- Each stage is contained in the algebra of eventually constant functions. -/
lemma stageSubalgebra_le_eventuallyConstant {I F : Type*} [Field F] [DecidableEq I]
    (s : Finset I) :
    stageSubalgebra (F := F) s ≤ eventuallyConstant I F := by
  intro f hf
  rw [stageSubalgebra, mem_range_stageAlgHom_iff] at hf
  rcases hf with ⟨a, ha⟩
  exact ⟨(s : Set I), s.finite_toSet, a, ha⟩

/-- Each finite stage is isomorphic to a finite product of copies of `F`. -/
noncomputable def stageAlgEquiv {I F : Type*} [Field F] [DecidableEq I] [Infinite I]
    (s : Finset I) :
    (({i : I // i ∈ s} ⊕ Unit) → F) ≃ₐ[F] stageSubalgebra (F := F) s :=
  AlgEquiv.ofInjective (stageAlgHom (F := F) s) (stageAlgHom_injective s)

/-! ## Transport of Munn zpd across coefficient algebra equivalences -/

/-- Munn zpd is invariant under an `F`-algebra equivalence of coefficient algebras. -/
lemma munnIsZPD_map_algEquiv {B B' : Type*} [Ring B] [Algebra F B]
    [Ring B'] [Algebra F B'] (e : B ≃ₐ[F] B') {n : ℕ}
    (P : Matrix (Fin n) (Fin n) B) :
    MunnIsZPD (F := F) B n P ↔
      MunnIsZPD (F := F) B' n (e.mapMatrix P) := by
  let em : Matrix (Fin n) (Fin n) B ≃ₗ[F] Matrix (Fin n) (Fin n) B' :=
    (e.mapMatrix).toLinearEquiv
  apply isZPD_iff_linearEquiv em
  intro X Y
  ext i j
  simp only [em, AlgEquiv.coe_toLinearEquiv, AlgEquiv.mapMatrix_apply, Matrix.map_apply,
    munnBilin_apply, Matrix.mul_apply, map_sum, map_mul, map_add]

/-- The base field is zero product determined as an algebra over itself. -/
lemma isZPDAlgebra_field : Research.Zpd.IsZPDAlgebra (K := F) (A := F) := by
  intro φ _hzero
  refine ⟨{ toFun := fun z => φ z 1
            map_add' := by intro z w; simp only [map_add, LinearMap.add_apply]
            map_smul' := by
              intro c z
              change φ (c • z) 1 = c • φ z 1
              rw [map_smul, LinearMap.smul_apply] }, ?_⟩
  intro x y
  change φ x y = φ (x * y) 1
  have hx : φ x y = x * φ 1 y := by
    have h := congrArg (fun f : F →ₗ[F] F => f y) (map_smul φ x (1 : F))
    simpa only [smul_eq_mul, mul_one, LinearMap.smul_apply] using h
  have hy : φ 1 y = y * φ 1 1 := by
    have h := map_smul (φ 1) y (1 : F)
    simpa only [smul_eq_mul, mul_one, LinearMap.smul_apply] using h
  have hxy : φ (x * y) 1 = (x * y) * φ 1 1 := by
    have h := map_smul φ (x * y) (1 : F)
    simpa only [smul_eq_mul, mul_one, LinearMap.smul_apply] using
      congrArg (fun f : F →ₗ[F] F => f 1) h
  rw [hx, hy, hxy]
  ring

/-- The standard product on a finite product of copies of `F` is zpd. -/
lemma isZPDAlgebra_pi_field {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Research.Zpd.IsZPDAlgebra (K := F) (A := ι → F) :=
  isZPDAlgebra_pi (fun _ => isZPDAlgebra_field)

/-- Each finite stage subalgebra of `B_I^∞` is zero product determined. -/
lemma stageSubalgebra_isZPDAlgebra {I F : Type*} [Field F] [DecidableEq I] [Infinite I]
    (s : Finset I) :
    Research.Zpd.IsZPDAlgebra (K := F) (A := stageSubalgebra (F := F) s) := by
  have hdom : Research.Zpd.IsZPDAlgebra (K := F)
      (A := ({i : I // i ∈ s} ⊕ Unit) → F) := isZPDAlgebra_pi_field
  change Research.Zpd.IsZPD (Research.Zpd.mulBilin (K := F) (A := ({i : I // i ∈ s} ⊕ Unit) → F)) at hdom
  have he : ∀ x y : (({i : I // i ∈ s} ⊕ Unit) → F),
      (stageAlgEquiv (F := F) s) (Research.Zpd.mulBilin (K := F) x y) =
        Research.Zpd.mulBilin (K := F) ((stageAlgEquiv (F := F) s) x)
          ((stageAlgEquiv (F := F) s) y) := by
    intro x y
    exact map_mul (stageAlgEquiv (F := F) s) x y
  exact (isZPD_iff_linearEquiv (stageAlgEquiv (F := F) s).toLinearEquiv he).mp hdom

/-- Every Munn algebra over a finite stage subalgebra of `B_I^∞` is zpd. -/
lemma stageSubalgebra_munnIsZPD {I F : Type*} [Field F] [DecidableEq I] [Infinite I]
    (s : Finset I) {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) (stageSubalgebra (F := F) s)) :
    MunnIsZPD (F := F) (stageSubalgebra (F := F) s) n Q := by
  have hdom : MunnIsZPD (F := F) (({i : I // i ∈ s} ⊕ Unit) → F) n
      ((stageAlgEquiv (F := F) s).symm.mapMatrix Q) :=
    munnIsZPD_pi_field _
  exact (munnIsZPD_map_algEquiv (stageAlgEquiv (F := F) s).symm Q).mpr hdom


/-! ## Monotonicity and the range of stages in `B_I^∞` -/

lemma stageSubalgebra_mono {I F : Type*} [Field F] [DecidableEq I]
    {s t : Finset I} (hst : s ≤ t) :
    stageSubalgebra (F := F) s ≤ stageSubalgebra (F := F) t := by
  intro f hf
  rw [stageSubalgebra, mem_range_stageAlgHom_iff] at hf ⊢
  rcases hf with ⟨a, ha⟩
  refine ⟨a, fun i hit => ha i ?_⟩
  intro his
  exact hit (hst his)

lemma exists_stage_of_eventuallyConstant {I F : Type*} [Field F] [DecidableEq I]
    (f : eventuallyConstant I F) :
    ∃ s : Finset I, (f : I → F) ∈ stageSubalgebra (F := F) s := by
  classical
  rcases f.2 with ⟨S, hS, a, ha⟩
  let s : Finset I := hS.toFinset
  refine ⟨s, ?_⟩
  rw [stageSubalgebra, mem_range_stageAlgHom_iff]
  refine ⟨a, fun i hi => ha i ?_⟩
  intro hiS
  exact hi ((Set.Finite.mem_toFinset hS).mpr hiS)

/-! ## Ambient directed union theorems -/

/-- Inclusion of a matrix over a subalgebra into a larger subalgebra. -/
def inclMatrix {E F : Type*} [Field F] [Ring E] [Algebra F E]
    {C B : Subalgebra F E} (h : C ≤ B) (n : ℕ)
    (X : Matrix (Fin n) (Fin n) C) : Matrix (Fin n) (Fin n) B :=
  fun i j => Subalgebra.inclusion h (X i j)

/-- The linear map underlying `inclMatrix`. -/
def inclMatrixLin {E F : Type*} [Field F] [Ring E] [Algebra F E]
    {C B : Subalgebra F E} (h : C ≤ B) (n : ℕ) :
    Matrix (Fin n) (Fin n) C →ₗ[F] Matrix (Fin n) (Fin n) B :=
  { toFun := inclMatrix h n
    map_add' := by
      intro X Y
      ext i j
      simp only [inclMatrix, Matrix.add_apply, map_add]
    map_smul' := by
      intro c X
      ext i j
      simp only [inclMatrix, Matrix.smul_apply, map_smul, RingHom.id_apply] }

@[simp]
lemma inclMatrixLin_apply {E F : Type*} [Field F] [Ring E] [Algebra F E]
    {C B : Subalgebra F E} (h : C ≤ B) (n : ℕ)
    (X : Matrix (Fin n) (Fin n) C) :
    inclMatrixLin (F := F) h n X = inclMatrix h n X := rfl

lemma inclMatrixLin_injective {E F : Type*} [Field F] [Ring E] [Algebra F E]
    {C B : Subalgebra F E} (h : C ≤ B) (n : ℕ) :
    Function.Injective (inclMatrixLin (F := F) h n) := by
  intro X Y hXY
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  have hval := congrFun (congrFun hXY i) j
  simpa [inclMatrix] using congrArg (fun z : B => (z : E)) hval

lemma inclMatrix_mul {E F : Type*} [Field F] [Ring E] [Algebra F E]
    {C B : Subalgebra F E} (h : C ≤ B) {n : ℕ}
    (X P Y : Matrix (Fin n) (Fin n) C) :
    inclMatrix h n (X * P * Y) =
      inclMatrix h n X * inclMatrix h n P * inclMatrix h n Y := by
  ext i j
  simp only [inclMatrix, Matrix.mul_apply, map_mul, map_sum]

lemma inclMatrix_liftMatrix_eq {E F : Type*} [Field F] [Ring E] [Algebra F E]
    {ι : Type*} (C : ι → Subalgebra F E) (B : Subalgebra F E)
    (hCB : ∀ α, C α ≤ B)
    {α β : ι} (h : C α ≤ C β) (n : ℕ)
    (X : Matrix (Fin n) (Fin n) (C α)) :
    inclMatrix (hCB β) n (liftMatrix C h n X) =
      inclMatrix (hCB α) n X := by
  ext i j
  simp only [inclMatrix, liftMatrix, Subalgebra.coe_inclusion]

/-- Collecting a finite set of elements of a subalgebra into one stage (ambient version). -/
lemma exists_stage_finset_ambient {ι E F : Type*} [Field F] [Ring E] [Algebra F E]
    [Preorder ι] [IsDirectedOrder ι]
    (B : Subalgebra F E) (C : ι → Subalgebra F E)
    (hmono : ∀ {α β : ι}, α ≤ β → C α ≤ C β)
    (hunion : ∀ b : B, ∃ α, (b : E) ∈ C α)
    (S : Finset B) (α0 : ι) :
    ∃ β, α0 ≤ β ∧ ∀ b ∈ S, (b : E) ∈ C β := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨α0, le_rfl, by simp⟩
  | insert b S hb ih =>
    obtain ⟨β0, hα0β0, hS⟩ := ih
    obtain ⟨γ, hbγ⟩ := hunion b
    obtain ⟨β, hγβ, hβ0β⟩ := exists_ge_ge γ β0
    refine ⟨β, le_trans hα0β0 hβ0β, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hmono hγβ hbγ
    · exact hmono hβ0β (hS x hxS)

lemma exists_stage_matrix_ambient {ι E F : Type*} [Field F] [Ring E] [Algebra F E]
    [Preorder ι] [IsDirectedOrder ι]
    (B : Subalgebra F E) (C : ι → Subalgebra F E)
    (hmono : ∀ {α β : ι}, α ≤ β → C α ≤ C β)
    (hunion : ∀ b : B, ∃ α, (b : E) ∈ C α)
    {n : ℕ} (X : Matrix (Fin n) (Fin n) B) (α0 : ι) :
    ∃ β, α0 ≤ β ∧ ∀ i j : Fin n, (X i j : E) ∈ C β := by
  classical
  obtain ⟨β, hα0β, hβ⟩ :=
    exists_stage_finset_ambient B C hmono hunion (matrixEntries n X) α0
  exact ⟨β, hα0β, fun i j => hβ (X i j) (matrixEntries_mem X i j)⟩

lemma exists_stage_pairs_ambient {ι E F : Type*} [Field F] [Ring E] [Algebra F E]
    [Preorder ι] [IsDirectedOrder ι]
    (B : Subalgebra F E) (C : ι → Subalgebra F E)
    (hmono : ∀ {α β : ι}, α ≤ β → C α ≤ C β)
    (hunion : ∀ b : B, ∃ α, (b : E) ∈ C α)
    {n : ℕ} (S : Finset (Matrix (Fin n) (Fin n) B × Matrix (Fin n) (Fin n) B))
    (α0 : ι) :
    ∃ β, α0 ≤ β ∧ ∀ p ∈ S,
      (∀ i j : Fin n, (p.1 i j : E) ∈ C β) ∧
        (∀ i j : Fin n, (p.2 i j : E) ∈ C β) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨α0, le_rfl, by simp⟩
  | insert p S hp ih =>
    obtain ⟨β1, hα0β1, hS⟩ := ih
    obtain ⟨β2, hβ1β2, hp1⟩ := exists_stage_matrix_ambient B C hmono hunion p.1 β1
    obtain ⟨β3, hβ2β3, hp2⟩ := exists_stage_matrix_ambient B C hmono hunion p.2 β2
    refine ⟨β3, le_trans hα0β1 (le_trans hβ1β2 hβ2β3), ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact ⟨fun i j => hmono hβ2β3 (hp1 i j), hp2⟩
    · have hq := hS q hqS
      exact ⟨fun i j => hmono hβ2β3 (hmono hβ1β2 (hq.1 i j)),
        fun i j => hmono hβ2β3 (hmono hβ1β2 (hq.2 i j))⟩

/-- Part (i) of Theorem `thm:directed-unions` in ambient-subalgebra form. -/
theorem isZPDAlgebra_of_directed_union_ambient {ι E F : Type*} [Field F] [Ring E]
    [Algebra F E] [Preorder ι] [IsDirectedOrder ι]
    (B : Subalgebra F E) (C : ι → Subalgebra F E)
    (hCB : ∀ α, C α ≤ B)
    (hmono : ∀ {α β : ι}, α ≤ β → C α ≤ C β)
    (hunion : ∀ b : B, ∃ α, (b : E) ∈ C α)
    (hC : ∀ α, Research.Zpd.IsZPDAlgebra (K := F) (A := C α)) :
    Research.Zpd.IsZPDAlgebra (K := F) (A := B) := by
  intro φ hφzero
  have hrestrict : ∀ α, ∃ τ : C α →ₗ[F] F,
      ∀ x y : C α,
        φ (Subalgebra.inclusion (hCB α) x) (Subalgebra.inclusion (hCB α) y) = τ (x * y) := by
    intro α
    let φC : C α →ₗ[F] C α →ₗ[F] F :=
      LinearMap.mk₂ F (fun x y =>
        φ (Subalgebra.inclusion (hCB α) x) (Subalgebra.inclusion (hCB α) y))
        (by intro x₁ x₂ y; simp only [map_add, LinearMap.add_apply])
        (by intro c x y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
        (by intro x y₁ y₂; simp only [map_add, LinearMap.add_apply])
        (by intro c x y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    have hφCzero : ∀ x y : C α, x * y = 0 → φC x y = 0 := by
      intro x y hxy
      apply hφzero
      have hxyB : Subalgebra.inclusion (hCB α) x * Subalgebra.inclusion (hCB α) y = 0 := by
        rw [← map_mul, hxy, map_zero]
      simpa [Research.Zpd.mulBilin] using hxyB
    obtain ⟨τ, hτ⟩ := hC α φC hφCzero
    refine ⟨τ, ?_⟩
    intro x y
    simpa [φC, Research.Zpd.mulBilin] using hτ x y
  choose τ hτ using hrestrict
  have hτone : ∀ α (z : C α), τ α z = φ (Subalgebra.inclusion (hCB α) z) 1 := by
    intro α z
    have h := hτ α z 1
    rw [mul_one, map_one] at h
    exact h.symm
  let τglobal : B →ₗ[F] F :=
    { toFun := fun z => φ z 1
      map_add' := by intro z w; simp only [map_add, LinearMap.add_apply]
      map_smul' := by
        intro c z
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
  refine ⟨τglobal, ?_⟩
  intro x y
  obtain ⟨αx, hx⟩ := hunion x
  obtain ⟨αy, hy⟩ := hunion y
  obtain ⟨α, hαx, hαy⟩ := exists_ge_ge αx αy
  have hxα : (x : E) ∈ C α := hmono hαx hx
  have hyα : (y : E) ∈ C α := hmono hαy hy
  let xα : C α := ⟨(x : E), hxα⟩
  let yα : C α := ⟨(y : E), hyα⟩
  have hinclx : Subalgebra.inclusion (hCB α) xα = x := by
    apply Subtype.ext; rfl
  have hincly : Subalgebra.inclusion (hCB α) yα = y := by
    apply Subtype.ext; rfl
  calc φ x y = τ α (xα * yα) := by
        simpa [hinclx, hincly] using hτ α xα yα
    _ = φ (Subalgebra.inclusion (hCB α) (xα * yα)) 1 := hτone α (xα * yα)
    _ = τglobal (x * y) := by
      change φ (Subalgebra.inclusion (hCB α) (xα * yα)) 1 = φ (x * y) 1
      have hxyincl : Subalgebra.inclusion (hCB α) (xα * yα) = x * y := by
        rw [map_mul, hinclx, hincly]
      rw [hxyincl]

/-- Part (ii) of Theorem `thm:directed-unions` in ambient-subalgebra form. -/
theorem munnIsZPD_of_directed_union_ambient {ι E F : Type*} [Field F] [Ring E]
    [Algebra F E] [Preorder ι] [IsDirectedOrder ι]
    (B : Subalgebra F E) (C : ι → Subalgebra F E)
    (hCB : ∀ α, C α ≤ B)
    (hmono : ∀ {α β : ι}, α ≤ β → C α ≤ C β)
    (hunion : ∀ b : B, ∃ α, (b : E) ∈ C α)
    {n : ℕ} {α0 : ι}
    (P : Matrix (Fin n) (Fin n) (C α0))
    (hC : ∀ α (hα : α0 ≤ α),
      MunnIsZPD (F := F) (C α) n (liftMatrix C (hmono hα) n P)) :
    MunnIsZPD (F := F) B n (inclMatrix (hCB α0) n P) := by
  let PB : Matrix (Fin n) (Fin n) B := inclMatrix (hCB α0) n P
  let μB : Matrix (Fin n) (Fin n) B →ₗ[F] Matrix (Fin n) (Fin n) B →ₗ[F]
      Matrix (Fin n) (Fin n) B := munnBilin (F := F) B n PB
  rw [MunnIsZPD, Research.Zpd.isZPD_iff_ker_eq]
  refine le_antisymm ?_ (Research.Zpd.Z2_le_ker_tensorMul μB)
  intro T hT
  rw [LinearMap.mem_ker] at hT
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset T
  obtain ⟨β, hα0β, hβ⟩ := exists_stage_pairs_ambient B C hmono hunion S α0
  let Pβ : Matrix (Fin n) (Fin n) (C β) := liftMatrix C (hmono hα0β) n P
  let μβ : Matrix (Fin n) (Fin n) (C β) →ₗ[F] Matrix (Fin n) (Fin n) (C β) →ₗ[F]
      Matrix (Fin n) (Fin n) (C β) := munnBilin (F := F) (C β) n Pβ
  let e : Matrix (Fin n) (Fin n) (C β) →ₗ[F] Matrix (Fin n) (Fin n) B :=
    inclMatrixLin (hCB β) n
  have he_inj : Function.Injective e := inclMatrixLin_injective (hCB β) n
  have he_mul : ∀ X Y : Matrix (Fin n) (Fin n) (C β),
      e (μβ X Y) = μB (e X) (e Y) := by
    intro X Y
    change inclMatrix (hCB β) n (X * Pβ * Y) =
      inclMatrix (hCB β) n X * inclMatrix (hCB α0) n P *
        inclMatrix (hCB β) n Y
    rw [inclMatrix_mul]
    have hP : inclMatrix (hCB β) n Pβ = inclMatrix (hCB α0) n P :=
      inclMatrix_liftMatrix_eq C B hCB (hmono hα0β) n P
    rw [hP, Matrix.mul_assoc]
  let Tβ : Matrix (Fin n) (Fin n) (C β) ⊗[F] Matrix (Fin n) (Fin n) (C β) :=
    ∑ p : {x // x ∈ S},
      (fun i j : Fin n => (⟨((p.1.1 i j : B) : E), (hβ p.1 p.2).1 i j⟩ : C β)) ⊗ₜ[F]
      (fun i j : Fin n => (⟨((p.1.2 i j : B) : E), (hβ p.1 p.2).2 i j⟩ : C β))
  have hmapT : TensorProduct.map e e Tβ = T := by
    have h1 : TensorProduct.map e e Tβ =
        ∑ p : {x // x ∈ S},
          inclMatrix (hCB β) n
            (fun i j : Fin n => (⟨((p.1.1 i j : B) : E), (hβ p.1 p.2).1 i j⟩ : C β)) ⊗ₜ[F]
          inclMatrix (hCB β) n
            (fun i j : Fin n => (⟨((p.1.2 i j : B) : E), (hβ p.1 p.2).2 i j⟩ : C β)) := by
      simp only [Tβ, map_sum, TensorProduct.map_tmul]
      rfl
    rw [h1]
    have h2 : (∑ p : {x // x ∈ S},
          inclMatrix (hCB β) n
            (fun i j : Fin n => (⟨((p.1.1 i j : B) : E), (hβ p.1 p.2).1 i j⟩ : C β)) ⊗ₜ[F]
          inclMatrix (hCB β) n
            (fun i j : Fin n => (⟨((p.1.2 i j : B) : E), (hβ p.1 p.2).2 i j⟩ : C β))) =
        ∑ p : {x // x ∈ S}, p.1.1 ⊗ₜ[F] p.1.2 := by
      apply Finset.sum_congr rfl
      intro p _
      congr 1 <;> ext i j <;> rfl
    rw [h2]
    exact (Finset.sum_coe_sort S (fun i : _ × _ => i.1 ⊗ₜ[F] i.2)).trans hS.symm
  have he_tensor : ∀ W : Matrix (Fin n) (Fin n) (C β) ⊗[F]
      Matrix (Fin n) (Fin n) (C β),
      Research.Zpd.tensorMul μB (TensorProduct.map e e W) =
        e (Research.Zpd.tensorMul μβ W) := by
    intro W
    induction W using TensorProduct.induction_on with
    | zero => simp
    | tmul X Y =>
        simp only [TensorProduct.map_tmul, Research.Zpd.tensorMul_tmul]
        exact (he_mul X Y).symm
    | add W₁ W₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
  have hTβker : Research.Zpd.tensorMul μβ Tβ = 0 := by
    apply he_inj
    have h0 : e (Research.Zpd.tensorMul μβ Tβ) = 0 := by
      rw [← he_tensor Tβ, hmapT]
      exact hT
    simpa using h0
  have hTβZ2 : Tβ ∈ Research.Zpd.Z2 μβ := by
    have hzpdβ := hC β hα0β
    have hker := (Research.Zpd.isZPD_iff_ker_eq μβ).mp hzpdβ
    rw [← hker]
    exact LinearMap.mem_ker.mpr hTβker
  have hZ2map : ∀ W ∈ Research.Zpd.Z2 μβ, TensorProduct.map e e W ∈ Research.Zpd.Z2 μB := by
    intro W hW
    rw [Research.Zpd.Z2] at hW ⊢
    induction hW using Submodule.span_induction with
    | mem t ht =>
        rcases ht with ⟨X, Y, hXY, rfl⟩
        have hXY' : μB (e X) (e Y) = 0 := by
          rw [← he_mul X Y, hXY]
          simp only [map_zero]
        rw [TensorProduct.map_tmul]
        exact Research.Zpd.tmul_mem_Z2 hXY'
    | zero => simp
    | add x y hx hy ihx ihy =>
        rw [map_add]
        exact Submodule.add_mem _ ihx ihy
    | smul c x hx ihx =>
        rw [map_smul]
        exact Submodule.smul_mem _ c ihx
  rw [← hmapT]
  exact hZ2map Tβ hTβZ2

/-! ## The eventually constant function algebra and its Munn algebras -/

/-- Corollary `cor:eventually-constant`: every Munn algebra over the algebra of
eventually constant functions on an infinite set is zpd. -/
theorem eventuallyConstant_munnIsZPD {I F : Type*} [Field F] [Infinite I] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (eventuallyConstant I F)) :
    MunnIsZPD (F := F) (eventuallyConstant I F) n P := by
  classical
  let B : Subalgebra F (I → F) := eventuallyConstant I F
  let C : Finset I → Subalgebra F (I → F) := fun s => stageSubalgebra (F := F) s
  have hCB : ∀ s : Finset I, C s ≤ B := fun s => stageSubalgebra_le_eventuallyConstant s
  have hmono : ∀ {s t : Finset I}, s ≤ t → C s ≤ C t :=
    fun hst => stageSubalgebra_mono hst
  have hunion : ∀ b : B, ∃ s : Finset I, (b : I → F) ∈ C s :=
    fun b => exists_stage_of_eventuallyConstant b
  obtain ⟨α0, -, hPmem⟩ := exists_stage_matrix_ambient B C hmono hunion P ∅
  let P0 : Matrix (Fin n) (Fin n) (C α0) := fun i j => ⟨(P i j : I → F), hPmem i j⟩
  have hres := munnIsZPD_of_directed_union_ambient B C hCB hmono hunion P0
    (fun α _ => stageSubalgebra_munnIsZPD (F := F) α _)
  have hcoeeq : inclMatrix (hCB α0) n P0 = P := by
    ext i j
    rfl
  rw [hcoeeq] at hres
  exact hres

/-- The algebra of eventually constant functions on an infinite set is zpd. -/
theorem eventuallyConstant_isZPDAlgebra {I F : Type*} [Field F] [Infinite I] :
    Research.Zpd.IsZPDAlgebra (K := F) (A := eventuallyConstant I F) := by
  classical
  let B : Subalgebra F (I → F) := eventuallyConstant I F
  let C : Finset I → Subalgebra F (I → F) := fun s => stageSubalgebra (F := F) s
  have hCB : ∀ s : Finset I, C s ≤ B := fun s => stageSubalgebra_le_eventuallyConstant s
  have hmono : ∀ {s t : Finset I}, s ≤ t → C s ≤ C t :=
    fun hst => stageSubalgebra_mono hst
  have hunion : ∀ b : B, ∃ s : Finset I, (b : I → F) ∈ C s :=
    fun b => exists_stage_of_eventuallyConstant b
  exact isZPDAlgebra_of_directed_union_ambient B C hCB hmono hunion
    (fun s => stageSubalgebra_isZPDAlgebra (F := F) s)

/-- The algebra of eventually constant functions on an infinite set is infinite-dimensional. -/
theorem eventuallyConstant_not_finiteDimensional {I F : Type*} [Field F] [Infinite I] :
    ¬ FiniteDimensional F (eventuallyConstant I F) := by
  classical
  intro hfin
  haveI : Module.Finite F (eventuallyConstant I F) := hfin
  let emb : ℕ ↪ I := Infinite.natEmbedding I
  let v : ℕ → eventuallyConstant I F := fun m =>
    ⟨Pi.single (emb m) (1 : F), by
      refine ⟨{emb m}, Set.finite_singleton _, 0, ?_⟩
      intro x hx
      have hxm : x ≠ emb m := fun h => hx (Set.mem_singleton_iff.mpr h)
      simp [Pi.single_eq_of_ne hxm]⟩
  have hli : LinearIndependent F v := by
    rw [linearIndependent_iff']
    intro s g hsum n hn
    have hpoint := congrArg (fun z : eventuallyConstant I F => (z : I → F) (emb n)) hsum
    have hpoint' : (∑ i ∈ s, g i * (if i = n then (1 : F) else 0)) = 0 := by
      simpa [v, Pi.single_apply, emb.injective.eq_iff, smul_eq_mul] using hpoint
    have hsingle : (∑ i ∈ s, g i * (if i = n then (1 : F) else 0)) = g n := by
      rw [Finset.sum_eq_single n]
      · simp only [if_true, mul_one]
      · intro i _ hin; simp [hin]
      · intro hn'; exact absurd hn hn'
    rw [hsingle] at hpoint'
    exact hpoint'
  have hFin : Finite ℕ := LinearIndependent.finite hli
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ) hFin


/-! ## General sandwich forms and a factor-through criterion for Munn zpd -/

/-- The sandwich `F`-bilinear form `F_P(x,y) = ∑_{j,k} (x_j * P_{jk}) * y_k`. -/
def sandwichForm {B : Type*} [Ring B] [Algebra F B] (n : ℕ)
    (P : Matrix (Fin n) (Fin n) B) :
    (Fin n → B) →ₗ[F] (Fin n → B) →ₗ[F] B :=
  LinearMap.mk₂ F (fun x y => ∑ j, ∑ k, (x j * P j k) * y k)
    (by
      intro x₁ x₂ y
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply, Algebra.smul_def, mul_assoc, Finset.mul_sum])
    (by
      intro x y₁ y₂
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply, Algebra.smul_def, Algebra.commutes, mul_assoc,
        Finset.sum_mul])

@[simp]
lemma sandwichForm_apply {B : Type*} [Ring B] [Algebra F B] (n : ℕ)
    (P : Matrix (Fin n) (Fin n) B) (x y : Fin n → B) :
    sandwichForm (F := F) n P x y = ∑ j, ∑ k, (x j * P j k) * y k := rfl

/-- Generic row matrix over `B`. -/
def rowMatB {B : Type*} [Zero B] {n : ℕ} (i : Fin n) (u : Fin n → B) :
    Matrix (Fin n) (Fin n) B :=
  fun a b => if a = i then u b else 0

/-- Generic column matrix over `B`. -/
def colMatB {B : Type*} [Zero B] {n : ℕ} (l : Fin n) (v : Fin n → B) :
    Matrix (Fin n) (Fin n) B :=
  fun a b => if b = l then v a else 0

lemma rowMatB_add {B : Type*} [AddZeroClass B] {n : ℕ} (i : Fin n)
    (u v : Fin n → B) :
    rowMatB i (u + v) = rowMatB i u + rowMatB i v := by
  ext a b
  by_cases h : a = i <;> simp [rowMatB, h]

lemma rowMatB_smul {B F : Type*} [Field F] [Ring B] [Algebra F B] {n : ℕ} (i : Fin n)
    (c : F) (u : Fin n → B) :
    rowMatB i (c • u) = c • rowMatB i u := by
  ext a b
  by_cases h : a = i <;> simp [rowMatB, h]

lemma colMatB_add {B : Type*} [AddZeroClass B] {n : ℕ} (l : Fin n)
    (u v : Fin n → B) :
    colMatB l (u + v) = colMatB l u + colMatB l v := by
  ext a b
  by_cases h : b = l <;> simp [colMatB, h]

lemma colMatB_smul {B F : Type*} [Field F] [Ring B] [Algebra F B] {n : ℕ} (l : Fin n)
    (c : F) (v : Fin n → B) :
    colMatB l (c • v) = c • colMatB l v := by
  ext a b
  by_cases h : b = l <;> simp [colMatB, h]

lemma sum_rowMatB {B : Type*} [Ring B] {n : ℕ} (X : Matrix (Fin n) (Fin n) B) :
    ∑ i, rowMatB i (fun j => X i j) = X := by
  ext a b
  simp only [Matrix.sum_apply, rowMatB]
  rw [Finset.sum_eq_single a]
  · simp only [if_true]
  · intro i _ hia
    have hai : ¬ a = i := fun h => hia h.symm
    simp [hai]
  · intro ha; exact absurd (Finset.mem_univ a) ha

lemma sum_colMatB {B : Type*} [Ring B] {n : ℕ} (Y : Matrix (Fin n) (Fin n) B) :
    ∑ l, colMatB l (fun k => Y k l) = Y := by
  ext a b
  simp only [Matrix.sum_apply, colMatB]
  rw [Finset.sum_eq_single b]
  · simp only [if_true]
  · intro l _ hlb
    have hbl : ¬ b = l := fun h => hlb h.symm
    simp [hbl]
  · intro hb; exact absurd (Finset.mem_univ b) hb

lemma rowMatB_mul_P_mul_colMatB_apply {B : Type*} [Ring B] [Algebra F B] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) B) (i l : Fin n) (u v : Fin n → B) (a b : Fin n) :
    (rowMatB i u * P * colMatB l v) a b =
      if a = i ∧ b = l then sandwichForm (F := F) n P u v else 0 := by
  by_cases hai : a = i
  · by_cases hbl : b = l
    · subst hai; subst hbl
      simp only [if_true, and_self]
      rw [sandwichForm_apply]
      simp only [Matrix.mul_apply, rowMatB, colMatB, if_true]
      calc (∑ k : Fin n, (∑ j : Fin n, u j * P j k) * v k)
          = ∑ k : Fin n, ∑ j : Fin n, (u j * P j k) * v k := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.sum_mul]
        _ = ∑ j : Fin n, ∑ k : Fin n, (u j * P j k) * v k := Finset.sum_comm
    · have hnot : ¬ (a = i ∧ b = l) := fun h => hbl h.2
      simp only [hnot, if_false]
      simp only [Matrix.mul_apply, rowMatB, colMatB, hai, hbl, if_true, if_false,
        zero_mul, mul_zero, Finset.sum_const_zero]
  · have hnot : ¬ (a = i ∧ b = l) := fun h => hai h.1
    simp only [hnot, if_false]
    simp only [Matrix.mul_apply, rowMatB, colMatB, hai, if_false, zero_mul, mul_zero,
      Finset.sum_const_zero]

lemma sandwichForm_row_col {B : Type*} [Ring B] [Algebra F B]
    (P X Y : Matrix (Fin n) (Fin n) B) (i l : Fin n) :
    sandwichForm (F := F) n P (fun j => X i j) (fun k => Y k l) = (X * P * Y) i l := by
  rw [sandwichForm_apply]
  simp only [Matrix.mul_apply]
  calc (∑ j : Fin n, ∑ k : Fin n, (X i j * P j k) * Y k l)
      = ∑ k : Fin n, ∑ j : Fin n, (X i j * P j k) * Y k l := Finset.sum_comm
    _ = ∑ k : Fin n, (∑ j : Fin n, X i j * P j k) * Y k l := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]

/-- If every bilinear form on `B^n` vanishing on the zero set of `F_P` factors through
`F_P`, then the Munn algebra `M(B,P)` is zpd. -/
theorem munnIsZPD_of_factor {B : Type*} [Ring B] [Algebra F B] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) B)
    (hfac : ∀ ψ : (Fin n → B) →ₗ[F] (Fin n → B) →ₗ[F] F,
      (∀ x y : Fin n → B, sandwichForm (F := F) n P x y = 0 → ψ x y = 0) →
      ∃ τ : B →ₗ[F] F,
        ∀ x y : Fin n → B, ψ x y = τ (sandwichForm (F := F) n P x y)) :
    MunnIsZPD (F := F) B n P := by
  intro φ hφzero
  let ψ : ∀ i l : Fin n, (Fin n → B) →ₗ[F] (Fin n → B) →ₗ[F] F := fun i l =>
    LinearMap.mk₂ F (fun u v => φ (rowMatB i u) (colMatB l v))
      (by intro u₁ u₂ v; simp only [rowMatB_add, map_add, LinearMap.add_apply])
      (by intro c u v; simp only [rowMatB_smul, map_smul, LinearMap.smul_apply,
            smul_eq_mul])
      (by intro u v₁ v₂; simp only [colMatB_add, map_add, LinearMap.add_apply])
      (by intro c u v; simp only [colMatB_smul, map_smul, LinearMap.smul_apply,
            smul_eq_mul])
  have hψzero : ∀ i l (u v : Fin n → B),
      sandwichForm (F := F) n P u v = 0 → ψ i l u v = 0 := by
    intro i l u v huv
    apply hφzero
    ext a b
    simp only [munnBilin_apply, Matrix.zero_apply]
    rw [rowMatB_mul_P_mul_colMatB_apply (F := F) P i l u v a b]
    simp [huv]
  choose τi hτi using fun i l => hfac (ψ i l) (hψzero i l)
  let τ : Matrix (Fin n) (Fin n) B →ₗ[F] F :=
    { toFun := fun Z => ∑ i, ∑ l, τi i l (Z i l)
      map_add' := by
        intro Z W
        simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a Z
        simp only [Matrix.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum] }
  refine ⟨τ, ?_⟩
  intro X Y
  have hX := sum_rowMatB X
  have hY := sum_colMatB Y
  have hφXY : φ X Y = ∑ i, ∑ l,
      ψ i l (fun j => X i j) (fun k => Y k l) := by
    conv_lhs => rw [← hX, ← hY]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    simp only [ψ, LinearMap.mk₂_apply, rowMatB, colMatB]
  rw [hφXY]
  have hterm : ∀ i l : Fin n,
      ψ i l (fun j => X i j) (fun k => Y k l) =
        τi i l (sandwichForm (F := F) n P (fun j => X i j) (fun k => Y k l)) := by
    intro i l
    exact hτi i l _ _
  simp_rw [hterm]
  change ∑ i, ∑ l, τi i l (sandwichForm (F := F) n P (fun j => X i j) (fun k => Y k l)) =
    ∑ i, ∑ l, τi i l ((X * P * Y) i l)
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by
    rw [sandwichForm_row_col]))]


/-! ## Sigma-indexed Munn algebras -/

/-- The bilinear map of the Munn algebra on `σ × σ` matrices. -/
def munnBilinSigma {B : Type*} [Ring B] [Algebra F B] (σ : Type*)
    [Fintype σ] [DecidableEq σ] (P : Matrix σ σ B) :
    Matrix σ σ B →ₗ[F] Matrix σ σ B →ₗ[F] Matrix σ σ B :=
  LinearMap.mk₂ F (fun X Y => X * P * Y)
    (fun X₁ X₂ Y => by simp only [add_mul])
    (fun c X Y => by simp only [smul_mul_assoc])
    (fun X Y₁ Y₂ => by simp only [mul_add])
    (fun c X Y => by simp only [mul_smul_comm])

@[simp]
lemma munnBilinSigma_apply {B : Type*} [Ring B] [Algebra F B] (σ : Type*)
    [Fintype σ] [DecidableEq σ] (P : Matrix σ σ B) (X Y : Matrix σ σ B) :
    munnBilinSigma (F := F) σ P X Y = X * P * Y := rfl

/-- A Munn algebra on `σ × σ` matrices is zpd. -/
def MunnIsZPDSigma {B : Type*} [Ring B] [Algebra F B] (σ : Type*)
    [Fintype σ] [DecidableEq σ] (P : Matrix σ σ B) : Prop :=
  Research.Zpd.IsZPD (munnBilinSigma (F := F) σ P)

/-- The sandwich form on `σ`-indexed row and column vectors. -/
def sandwichFormSigma {B : Type*} [Ring B] [Algebra F B] (σ : Type*)
    [Fintype σ] [DecidableEq σ] (P : Matrix σ σ B) :
    (σ → B) →ₗ[F] (σ → B) →ₗ[F] B :=
  LinearMap.mk₂ F (fun x y => ∑ j, ∑ k, (x j * P j k) * y k)
    (by
      intro x₁ x₂ y
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply, Algebra.smul_def, mul_assoc, Finset.mul_sum])
    (by
      intro x y₁ y₂
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply, Algebra.smul_def, Algebra.commutes, mul_assoc,
        Finset.sum_mul])

@[simp]
lemma sandwichFormSigma_apply {B : Type*} [Ring B] [Algebra F B] (σ : Type*)
    [Fintype σ] [DecidableEq σ] (P : Matrix σ σ B) (x y : σ → B) :
    sandwichFormSigma (F := F) σ P x y = ∑ j, ∑ k, (x j * P j k) * y k := rfl

def rowMatS {B : Type*} [Zero B] {σ : Type*} [DecidableEq σ] (i : σ) (u : σ → B) : Matrix σ σ B :=
  fun a b => if a = i then u b else 0

def colMatS {B : Type*} [Zero B] {σ : Type*} [DecidableEq σ] (l : σ) (v : σ → B) : Matrix σ σ B :=
  fun a b => if b = l then v a else 0

lemma rowMatS_add {B : Type*} [AddZeroClass B] {σ : Type*} [DecidableEq σ] (i : σ) (u v : σ → B) :
    rowMatS i (u + v) = rowMatS i u + rowMatS i v := by
  ext a b
  by_cases h : a = i <;> simp [rowMatS, h]

lemma rowMatS_smul {B F : Type*} [Field F] [Ring B] [Algebra F B] {σ : Type*} [DecidableEq σ] (i : σ)
    (c : F) (u : σ → B) :
    rowMatS i (c • u) = c • rowMatS i u := by
  ext a b
  by_cases h : a = i <;> simp [rowMatS, h]

lemma colMatS_add {B : Type*} [AddZeroClass B] {σ : Type*} [DecidableEq σ] (l : σ) (u v : σ → B) :
    colMatS l (u + v) = colMatS l u + colMatS l v := by
  ext a b
  by_cases h : b = l <;> simp [colMatS, h]

lemma colMatS_smul {B F : Type*} [Field F] [Ring B] [Algebra F B] {σ : Type*} [DecidableEq σ] (l : σ)
    (c : F) (v : σ → B) :
    colMatS l (c • v) = c • colMatS l v := by
  ext a b
  by_cases h : b = l <;> simp [colMatS, h]

lemma sum_rowMatS {B : Type*} [Ring B] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (X : Matrix σ σ B) :
    ∑ i, rowMatS i (fun j => X i j) = X := by
  ext a b
  simp only [Matrix.sum_apply, rowMatS]
  rw [Finset.sum_eq_single a]
  · simp only [if_true]
  · intro i _ hia
    have hai : ¬ a = i := fun h => hia h.symm
    simp [hai]
  · intro ha; exact absurd (Finset.mem_univ a) ha

lemma sum_colMatS {B : Type*} [Ring B] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Y : Matrix σ σ B) :
    ∑ l, colMatS l (fun k => Y k l) = Y := by
  ext a b
  simp only [Matrix.sum_apply, colMatS]
  rw [Finset.sum_eq_single b]
  · simp only [if_true]
  · intro l _ hlb
    have hbl : ¬ b = l := fun h => hlb h.symm
    simp [hbl]
  · intro hb; exact absurd (Finset.mem_univ b) hb

lemma rowMatS_mul_P_mul_colMatS_apply {B : Type*} [Ring B] [Algebra F B]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : Matrix σ σ B) (i l : σ) (u v : σ → B) (a b : σ) :
    (rowMatS i u * P * colMatS l v) a b =
      if a = i ∧ b = l then sandwichFormSigma (F := F) σ P u v else 0 := by
  by_cases hai : a = i
  · by_cases hbl : b = l
    · subst hai; subst hbl
      simp only [if_true, and_self]
      rw [sandwichFormSigma_apply]
      simp only [Matrix.mul_apply, rowMatS, colMatS, if_true]
      calc (∑ k : σ, (∑ j : σ, u j * P j k) * v k)
          = ∑ k : σ, ∑ j : σ, (u j * P j k) * v k := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.sum_mul]
        _ = ∑ j : σ, ∑ k : σ, (u j * P j k) * v k := Finset.sum_comm
    · have hnot : ¬ (a = i ∧ b = l) := fun h => hbl h.2
      simp only [hnot, if_false]
      simp only [Matrix.mul_apply, rowMatS, colMatS, hai, hbl, if_true, if_false,
        zero_mul, mul_zero, Finset.sum_const_zero]
  · have hnot : ¬ (a = i ∧ b = l) := fun h => hai h.1
    simp only [hnot, if_false]
    simp only [Matrix.mul_apply, rowMatS, colMatS, hai, if_false, zero_mul, mul_zero,
      Finset.sum_const_zero]

lemma sandwichFormSigma_row_col {B : Type*} [Ring B] [Algebra F B]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P X Y : Matrix σ σ B) (i l : σ) :
    sandwichFormSigma (F := F) σ P (fun j => X i j) (fun k => Y k l) = (X * P * Y) i l := by
  rw [sandwichFormSigma_apply]
  simp only [Matrix.mul_apply]
  calc (∑ j : σ, ∑ k : σ, (X i j * P j k) * Y k l)
      = ∑ k : σ, ∑ j : σ, (X i j * P j k) * Y k l := Finset.sum_comm
    _ = ∑ k : σ, (∑ j : σ, X i j * P j k) * Y k l := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]

/-- Factor-through criterion on `σ × σ` matrices. -/
theorem munnIsZPDSigma_of_factor {B : Type*} [Ring B] [Algebra F B]
    {σ : Type*} [Fintype σ] [DecidableEq σ] (P : Matrix σ σ B)
    (hfac : ∀ ψ : (σ → B) →ₗ[F] (σ → B) →ₗ[F] F,
      (∀ x y : σ → B, sandwichFormSigma (F := F) σ P x y = 0 → ψ x y = 0) →
      ∃ τ : B →ₗ[F] F,
        ∀ x y : σ → B, ψ x y = τ (sandwichFormSigma (F := F) σ P x y)) :
    MunnIsZPDSigma (F := F) σ P := by
  intro φ hφzero
  let ψ : ∀ i l : σ, (σ → B) →ₗ[F] (σ → B) →ₗ[F] F := fun i l =>
    LinearMap.mk₂ F (fun u v => φ (rowMatS i u) (colMatS l v))
      (by intro u₁ u₂ v; simp only [rowMatS_add, map_add, LinearMap.add_apply])
      (by intro c u v; simp only [rowMatS_smul, map_smul, LinearMap.smul_apply,
            smul_eq_mul])
      (by intro u v₁ v₂; simp only [colMatS_add, map_add, LinearMap.add_apply])
      (by intro c u v; simp only [colMatS_smul, map_smul, LinearMap.smul_apply,
            smul_eq_mul])
  have hψzero : ∀ i l (u v : σ → B),
      sandwichFormSigma (F := F) σ P u v = 0 → ψ i l u v = 0 := by
    intro i l u v huv
    apply hφzero
    ext a b
    simp only [munnBilinSigma_apply, Matrix.zero_apply]
    rw [rowMatS_mul_P_mul_colMatS_apply (F := F) P i l u v a b]
    simp [huv]
  choose τi hτi using fun i l => hfac (ψ i l) (hψzero i l)
  let τ : Matrix σ σ B →ₗ[F] F :=
    { toFun := fun Z => ∑ i, ∑ l, τi i l (Z i l)
      map_add' := by
        intro Z W
        simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a Z
        simp only [Matrix.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum] }
  refine ⟨τ, ?_⟩
  intro X Y
  have hX := sum_rowMatS X
  have hY := sum_colMatS Y
  have hφXY : φ X Y = ∑ i, ∑ l,
      ψ i l (fun j => X i j) (fun k => Y k l) := by
    conv_lhs => rw [← hX, ← hY]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    simp only [ψ, LinearMap.mk₂_apply]
  rw [hφXY]
  have hterm : ∀ i l : σ,
      ψ i l (fun j => X i j) (fun k => Y k l) =
        τi i l (sandwichFormSigma (F := F) σ P (fun j => X i j) (fun k => Y k l)) := by
    intro i l
    exact hτi i l _ _
  simp_rw [hterm]
  change ∑ i, ∑ l, τi i l (sandwichFormSigma (F := F) σ P (fun j => X i j) (fun k => Y k l)) =
    ∑ i, ∑ l, τi i l ((X * P * Y) i l)
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by
    rw [sandwichFormSigma_row_col]))]


/-! ## Generalized hyperbolic factorization over a division algebra -/

section DivisionAlgebraHyperbolic

variable {D : Type*} [DivisionRing D] [Algebra F D]

/-- Pointwise left multiplication by `d` on `D^N`. -/
def leftScaleD {N : ℕ} (d : D) (x : Fin N → D) : Fin N → D :=
  fun i => d * x i

/-- Pointwise right multiplication by `d` on `D^N`. -/
def rightScaleD {N : ℕ} (d : D) (y : Fin N → D) : Fin N → D :=
  fun i => y i * d

lemma sandwichForm_leftScale {N : ℕ} (Q : Matrix (Fin N) (Fin N) D) (d : D)
    (x y : Fin N → D) :
    sandwichForm (F := F) N Q (leftScaleD d x) y =
      d * sandwichForm (F := F) N Q x y := by
  rw [sandwichForm_apply, sandwichForm_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [leftScaleD, mul_assoc]

lemma sandwichForm_rightScale {N : ℕ} (Q : Matrix (Fin N) (Fin N) D) (d : D)
    (x y : Fin N → D) :
    sandwichForm (F := F) N Q x (rightScaleD d y) =
      sandwichForm (F := F) N Q x y * d := by
  rw [sandwichForm_apply, sandwichForm_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [rightScaleD, mul_assoc]

lemma sandwichForm_single_single {N : ℕ} (Q : Matrix (Fin N) (Fin N) D)
    (i j : Fin N) (c d : D) :
    sandwichForm (F := F) N Q (Pi.single i c) (Pi.single j d) =
      (c * Q i j) * d := by
  rw [sandwichForm_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]
    · intro y _ hyj
      simp [Pi.single_eq_of_ne hyj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro x _ hxi
    apply Finset.sum_eq_zero
    intro y _
    simp [Pi.single_eq_of_ne hxi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Generalized hyperbolic lemma: for a nonzero balanced `F`-bilinear map
`q : D^N × D^N → D`, the sum of at least two copies satisfies the factor-through
property, even when `q` itself has rank one. -/
theorem hyperbolic_factor_sum {N k : ℕ} (hk : 2 ≤ k)
    (Q : Matrix (Fin N) (Fin N) D)
    (hQ : ∃ a0 b0 : Fin N → D, sandwichForm (F := F) N Q a0 b0 = 1) :
    ∀ ψ : (Fin k → (Fin N → D)) →ₗ[F] (Fin k → (Fin N → D)) →ₗ[F] F,
      (∀ x y, (∑ s : Fin k, sandwichForm (F := F) N Q (x s) (y s)) = 0 → ψ x y = 0) →
      ∃ τ : D →ₗ[F] F, ∀ x y,
        ψ x y = τ (∑ s : Fin k, sandwichForm (F := F) N Q (x s) (y s)) := by
  intro ψ hψ
  rcases hQ with ⟨a0, b0, hunit⟩
  haveI : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 1) hk)⟩
  haveI : Nontrivial (Fin k) := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    rw [Fintype.card_fin]
    exact lt_of_lt_of_le (Nat.lt_succ_self 1) hk
  let s0 : Fin k := ⟨0, lt_of_lt_of_le (Nat.succ_pos 1) hk⟩
  -- The matrix coefficient bilinear forms of ψ.
  let β : Fin k → Fin k → (Fin N → D) →ₗ[F] (Fin N → D) →ₗ[F] F := fun s t =>
    LinearMap.mk₂ F (fun u v => ψ (Pi.single s u) (Pi.single t v))
      (by intro u₁ u₂ v; simp only [Pi.single_add, map_add, LinearMap.add_apply])
      (by intro c u v; simp only [Pi.single_smul, map_smul, LinearMap.smul_apply,
            smul_eq_mul])
      (by intro u v₁ v₂; simp only [Pi.single_add, map_add, LinearMap.add_apply])
      (by intro c u v; simp only [Pi.single_smul, map_smul, LinearMap.smul_apply,
            smul_eq_mul])
  let γ : Fin k → (Fin N → D) →ₗ[F] (Fin N → D) →ₗ[F] F := fun s => β s s
  have h_expand : ∀ x y : Fin k → (Fin N → D),
      ψ x y = ∑ s : Fin k, ∑ t : Fin k, β s t (x s) (y t) := by
    intro x y
    have hx : ∑ s, Pi.single s (x s) = x := Finset.univ_sum_single x
    have hy : ∑ t, Pi.single t (y t) = y := Finset.univ_sum_single y
    conv_lhs => rw [← hx, ← hy]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rfl
  have hoff : ∀ s t : Fin k, s ≠ t → ∀ u v : Fin N → D,
      β s t u v = 0 := by
    intro s t hst u v
    have hzero : (∑ r : Fin k,
        sandwichForm (F := F) N Q ((Pi.single s u : Fin k → (Fin N → D)) r)
          ((Pi.single t v : Fin k → (Fin N → D)) r)) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      by_cases hrs : r = s
      · subst hrs
        have hrt : r ≠ t := hst
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hrt, map_zero]
      · by_cases hrt : r = t
        · subst hrt
          simp only [Pi.single_eq_of_ne hrs, map_zero, LinearMap.zero_apply]
        · simp only [Pi.single_eq_of_ne hrs, Pi.single_eq_of_ne hrt, map_zero,
            LinearMap.zero_apply]
    have hψ0 := hψ _ _ hzero
    simpa [β] using hψ0
  have hrel : ∀ {s t : Fin k}, s ≠ t → ∀ u v w z : Fin N → D,
      sandwichForm (F := F) N Q u v + sandwichForm (F := F) N Q w z = 0 →
      γ s u v + γ t w z = 0 := by
    intro s t hst u v w z hsum
    let x : Fin k → (Fin N → D) := Pi.single s u + Pi.single t w
    let y : Fin k → (Fin N → D) := Pi.single s v + Pi.single t z
    have hx_s : x s = u := by
      simp only [x, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hst, add_zero]
    have hx_t : x t = w := by
      simp only [x, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hst),
        zero_add]
    have hy_s : y s = v := by
      simp only [y, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hst, add_zero]
    have hy_t : y t = z := by
      simp only [y, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hst),
        zero_add]
    have hzero : (∑ r : Fin k,
        sandwichForm (F := F) N Q (x r) (y r)) = 0 := by
      have hsum_eval : (∑ r : Fin k,
          sandwichForm (F := F) N Q (x r) (y r)) =
          sandwichForm (F := F) N Q u v + sandwichForm (F := F) N Q w z := by
        rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin k))
          (fun r => sandwichForm (F := F) N Q (x r) (y r)) (Finset.mem_univ s)]
        rw [hx_s, hy_s]
        congr 1
        have hsingle := Finset.sum_eq_single (s := (Finset.univ : Finset (Fin k)).erase s)
          (f := fun r => sandwichForm (F := F) N Q (x r) (y r)) t
          (by
            intro r hr hrt
            have hrs : r ≠ s := (Finset.mem_erase.mp hr).1
            have hxr : x r = 0 := by
              simp only [x, Pi.add_apply, Pi.single_eq_of_ne hrs,
                Pi.single_eq_of_ne hrt, add_zero]
            rw [hxr]
            simp only [map_zero, LinearMap.zero_apply])
          (by
            intro ht'
            have hmem : t ∈ (Finset.univ : Finset (Fin k)).erase s :=
              Finset.mem_erase.mpr ⟨Ne.symm hst, Finset.mem_univ t⟩
            exact absurd hmem ht')
        rw [hsingle, hx_t, hy_t]
      rw [hsum_eval]
      exact hsum
    have hψeval : ψ x y = γ s u v + γ t w z := by
      have h1 : ψ x y =
          ψ (Pi.single s u) (Pi.single s v) + ψ (Pi.single s u) (Pi.single t z) +
            ψ (Pi.single t w) (Pi.single s v) + ψ (Pi.single t w) (Pi.single t z) := by
        simp only [x, y, map_add, LinearMap.add_apply]
        abel
      rw [h1]
      have hst0 : ψ (Pi.single s u) (Pi.single t z) = 0 := hoff s t hst u z
      have hts0 : ψ (Pi.single t w) (Pi.single s v) = 0 :=
        hoff t s (Ne.symm hst) w v
      rw [hst0, hts0]
      simp only [zero_add, add_zero]
      simp only [γ, β]
      rfl
    have hψ0 := hψ x y hzero
    rw [hψeval] at hψ0
    exact hψ0
  -- The canonical scaling map `d ↦ d • a0`.
  let leftMap : D →ₗ[F] (Fin N → D) :=
    { toFun := fun d => leftScaleD d a0
      map_add' := by
        intro d e
        funext i
        simp only [leftScaleD, Pi.add_apply, add_mul]
      map_smul' := by
        intro c d
        funext i
        simp only [leftScaleD, Pi.smul_apply, Algebra.smul_def, mul_assoc,
          RingHom.id_apply] }
  let qCanon : D → D := fun d => sandwichForm (F := F) N Q (leftScaleD d a0) b0
  have hqCanon : ∀ d, qCanon d = d := by
    intro d
    simp only [qCanon, sandwichForm_leftScale, hunit, mul_one]
  have hqCanonInv : ∀ d, sandwichForm (F := F) N Q (leftScaleD (-d) a0) b0 = -d := by
    intro d
    simp only [sandwichForm_leftScale, hunit, mul_one]
  -- Dependence in the first coordinate, linked to any other coordinate.
  have hdep0 : ∀ u v : Fin N → D,
      γ s0 u v = γ s0 (leftScaleD (sandwichForm (F := F) N Q u v) a0) b0 := by
    intro u v
    let d : D := sandwichForm (F := F) N Q u v
    obtain ⟨t, ht⟩ := exists_ne s0
    have hst : s0 ≠ t := Ne.symm ht
    have hq1 : sandwichForm (F := F) N Q (leftScaleD (-d) a0) b0 = -d := by
      simp only [sandwichForm_leftScale, hunit, mul_one]
    have hq2 : sandwichForm (F := F) N Q (leftScaleD d a0) b0 = d := by
      simp only [sandwichForm_leftScale, hunit, mul_one]
    have hsum1 : sandwichForm (F := F) N Q u v +
        sandwichForm (F := F) N Q (leftScaleD (-d) a0) b0 = 0 := by
      rw [show sandwichForm (F := F) N Q u v = d from rfl, hq1]
      exact add_neg_cancel d
    have hr1 : γ s0 u v + γ t (leftScaleD (-d) a0) b0 = 0 :=
      hrel hst u v (leftScaleD (-d) a0) b0 hsum1
    have hsum2 : sandwichForm (F := F) N Q (leftScaleD (-d) a0) b0 +
        sandwichForm (F := F) N Q (leftScaleD d a0) b0 = 0 := by
      rw [hq1, hq2]
      exact neg_add_cancel d
    have hr2 : γ t (leftScaleD (-d) a0) b0 + γ s0 (leftScaleD d a0) b0 = 0 :=
      hrel ht (leftScaleD (-d) a0) b0 (leftScaleD d a0) b0 hsum2
    linear_combination hr1 - hr2
  -- The functional induced on `D` by the canonical pair `(d a0, b0)`.
  let τlin : D →ₗ[F] ((Fin N → D) →ₗ[F] F) := (β s0 s0).comp leftMap
  let τ : D →ₗ[F] F :=
    { toFun := fun d => τlin d b0
      map_add' := by
        intro d e
        simp only [τlin, LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' := by
        intro c d
        simp only [τlin, LinearMap.comp_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, RingHom.id_apply] }
  have hτeval : ∀ d : D, τ d = γ s0 (leftScaleD d a0) b0 := by
    intro d
    rfl
  have hγs : ∀ s : Fin k, ∀ u v : Fin N → D,
      γ s u v = τ (sandwichForm (F := F) N Q u v) := by
    intro s u v
    let d : D := sandwichForm (F := F) N Q u v
    by_cases hs : s = s0
    · subst hs
      rw [hdep0 u v]
      change γ s0 (leftScaleD d a0) b0 = τ d
      exact (hτeval d).symm
    · have hq1 : sandwichForm (F := F) N Q (leftScaleD (-d) a0) b0 = -d := by
        simp only [sandwichForm_leftScale, hunit, mul_one]
      have hsum : sandwichForm (F := F) N Q u v +
          sandwichForm (F := F) N Q (leftScaleD (-d) a0) b0 = 0 := by
        rw [show sandwichForm (F := F) N Q u v = d from rfl, hq1]
        exact add_neg_cancel d
      have hr : γ s u v + γ s0 (leftScaleD (-d) a0) b0 = 0 :=
        hrel hs u v (leftScaleD (-d) a0) b0 hsum
      rw [← hτeval (-d)] at hr
      have hτneg : τ (-d) = -τ d := map_neg τ d
      rw [hτneg] at hr
      change γ s u v = τ d
      linear_combination hr
  refine ⟨τ, ?_⟩
  intro x y
  rw [h_expand x y]
  have hdiag : (∑ s : Fin k, ∑ t : Fin k, β s t (x s) (y t)) =
      ∑ s : Fin k, γ s (x s) (y s) := by
    apply Finset.sum_congr rfl
    intro s _
    have hinner := Finset.sum_eq_single
      (s := (Finset.univ : Finset (Fin k)))
      (f := fun t => β s t (x s) (y t)) s
      (by intro t _ hts; exact hoff s t (Ne.symm hts) (x s) (y t))
      (by intro hs; exact absurd (Finset.mem_univ s) hs)
    rw [hinner]
  rw [hdiag]
  simp_rw [hγs]
  exact (map_sum τ (fun s => sandwichForm (F := F) N Q (x s) (y s))
    (Finset.univ : Finset (Fin k))).symm

end DivisionAlgebraHyperbolic


/-! ## Block copies of a sandwich matrix -/

/-- The `k`-fold block diagonal copy of a matrix `Q`. -/
def blockCopy {D : Type*} [Zero D] (k N : ℕ) (Q : Matrix (Fin N) (Fin N) D) :
    Matrix (Fin k × Fin N) (Fin k × Fin N) D :=
  fun p q => if p.1 = q.1 then Q p.2 q.2 else 0

lemma sandwichFormSigma_blockCopy {D : Type*} [DivisionRing D] [Algebra F D]
    (k N : ℕ) (Q : Matrix (Fin N) (Fin N) D)
    (x y : Fin k × Fin N → D) :
    sandwichFormSigma (F := F) (Fin k × Fin N) (blockCopy k N Q) x y =
      ∑ s : Fin k,
        sandwichForm (F := F) N Q (fun i => x (s, i)) (fun j => y (s, j)) := by
  rw [sandwichFormSigma_apply]
  simp only [Fintype.sum_prod_type, blockCopy]
  apply Finset.sum_congr rfl
  intro a _
  rw [sandwichForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hsum_b : (∑ b : Fin k, ∑ j : Fin N,
      (x (a, i) * (if a = b then Q i j else 0)) * y (b, j)) =
      ∑ j : Fin N, (x (a, i) * Q i j) * y (a, j) := by
    rw [Finset.sum_eq_single a]
    · simp only [if_true]
    · intro b _ hba
      apply Finset.sum_eq_zero
      intro j _
      have hne : a ≠ b := fun h => hba h.symm
      simp [hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hsum_b]

/-- Every block diagonal copy with at least two blocks has reduced zpd Munn algebra. -/
theorem munnIsZPDSigma_blockCopy {D : Type*} [DivisionRing D] [Algebra F D]
    {k N : ℕ} (hk : 2 ≤ k) (Q : Matrix (Fin N) (Fin N) D) :
    MunnIsZPDSigma (F := F) (Fin k × Fin N) (blockCopy k N Q) := by
  classical
  by_cases hQzero : Q = 0
  · subst hQzero
    apply munnIsZPDSigma_of_factor
    intro ψ hψ
    refine ⟨0, ?_⟩
    intro x y
    have hsb : sandwichFormSigma (F := F) (Fin k × Fin N) (blockCopy k N 0) x y = 0 := by
      rw [sandwichFormSigma_blockCopy]
      simp [sandwichForm_apply]
    rw [hsb]
    have h0 := hψ x y hsb
    simpa using h0
  · have hex : ∃ i j : Fin N, Q i j ≠ 0 := by
      by_contra h
      push_neg at h
      apply hQzero
      ext i j
      exact h i j
    obtain ⟨i, j, hij⟩ := hex
    let a0 : Fin N → D := Pi.single i (Q i j)⁻¹
    let b0 : Fin N → D := Pi.single j (1 : D)
    have hunit : sandwichForm (F := F) N Q a0 b0 = 1 := by
      simp only [a0, b0, sandwichForm_single_single]
      rw [inv_mul_cancel₀ hij, one_mul]
    apply munnIsZPDSigma_of_factor
    intro ψ hψ
    let e : (Fin k × Fin N → D) ≃ₗ[F] (Fin k → (Fin N → D)) :=
      LinearEquiv.curry F D (Fin k) (Fin N)
    let ψc : (Fin k → (Fin N → D)) →ₗ[F]
        (Fin k → (Fin N → D)) →ₗ[F] F :=
      LinearMap.mk₂ F (fun X Y => ψ (e.symm X) (e.symm Y))
        (by intro X₁ X₂ Y; simp only [map_add, LinearMap.add_apply])
        (by intro c X Y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
        (by intro X Y₁ Y₂; simp only [map_add, LinearMap.add_apply])
        (by intro c X Y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    have hψc : ∀ X Y : Fin k → (Fin N → D),
        (∑ s : Fin k, sandwichForm (F := F) N Q (X s) (Y s)) = 0 →
        ψc X Y = 0 := by
      intro X Y hsum
      have hzero : sandwichFormSigma (F := F) (Fin k × Fin N)
          (blockCopy k N Q) (e.symm X) (e.symm Y) = 0 := by
        rw [sandwichFormSigma_blockCopy]
        simpa [e, LinearEquiv.curry] using hsum
      have h0 := hψ (e.symm X) (e.symm Y) hzero
      simpa [ψc, e, LinearEquiv.curry] using h0
    obtain ⟨τ, hτ⟩ :=
      hyperbolic_factor_sum (F := F) hk Q ⟨a0, b0, hunit⟩ ψc hψc
    refine ⟨τ, ?_⟩
    intro x y
    have hxy := hτ (e x) (e y)
    have hleft : ψc (e x) (e y) = ψ x y := by
      simp [ψc, e, LinearEquiv.curry]
    have hright : (∑ s : Fin k,
        sandwichForm (F := F) N Q (e x s) (e y s)) =
        sandwichFormSigma (F := F) (Fin k × Fin N) (blockCopy k N Q) x y := by
      rw [sandwichFormSigma_blockCopy]
      simp [e, LinearEquiv.curry]
    rw [← hleft, hxy, hright]


/-! ## The directed system of amplified matrix algebras -/

/-- Index type of size `r^{m+1}`. -/
def Idx (r : ℕ) : ℕ → Type
  | 0 => Fin r
  | m + 1 => Fin r × Idx r m

instance Idx.fintype (r : ℕ) : (m : ℕ) → Fintype (Idx r m)
  | 0 => inferInstanceAs (Fintype (Fin r))
  | m + 1 =>
      letI := Idx.fintype r m
      inferInstanceAs (Fintype (Fin r × Idx r m))

instance Idx.decidableEq (r : ℕ) : (m : ℕ) → DecidableEq (Idx r m)
  | 0 => inferInstanceAs (DecidableEq (Fin r))
  | m + 1 =>
      letI := Idx.decidableEq r m
      inferInstanceAs (DecidableEq (Fin r × Idx r m))

/-- The `m`-th amplified matrix algebra `M_{r^{m+1}}(D)`. -/
abbrev AmpStage (r : ℕ) (D : Type*) [Ring D] (m : ℕ) :=
  Matrix (Idx r m) (Idx r m) D

/-- The unital block-diagonal embedding of `M_κ(D)` into `M_{r × κ}(D)`. -/
def blockEmbed {D : Type*} [Zero D] (r : ℕ) {κ : Type*} (A : Matrix κ κ D) :
    Matrix (Fin r × κ) (Fin r × κ) D :=
  fun p q => if p.1 = q.1 then A p.2 q.2 else 0

lemma blockEmbed_injective {D : Type*} [Zero D] (r : ℕ) [NeZero r] {κ : Type*}
    {A B : Matrix κ κ D} (h : blockEmbed r A = blockEmbed r B) : A = B := by
  ext i j
  have hval := congrFun (congrFun h ((0 : Fin r), i)) ((0 : Fin r), j)
  simpa [blockEmbed] using hval

lemma blockEmbed_mul_apply {D : Type*} [Ring D] (r : ℕ) {κ : Type*}
    [Fintype κ] (A B : Matrix κ κ D) (p q : Fin r × κ) :
    blockEmbed r (A * B) p q = (blockEmbed r A * blockEmbed r B) p q := by
  rcases p with ⟨a, i⟩
  rcases q with ⟨b, j⟩
  by_cases hab : a = b
  · subst hab
    simp only [blockEmbed, if_true, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp only [if_true]
    · intro c _ hca
      apply Finset.sum_eq_zero
      intro k _
      have hne : a ≠ c := fun h => hca h.symm
      simp [hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [blockEmbed, hab, if_false, Matrix.mul_apply, Fintype.sum_prod_type]
    symm
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro k _
    by_cases hca : a = c
    · have hcb : c ≠ b := fun h => hab (hca.trans h)
      simp [hca, hcb]
    · simp [hca]

/-- The block-diagonal embedding as an `F`-algebra homomorphism. -/
noncomputable def blockEmbedAlgHom {D : Type*} [Ring D] [Algebra F D] (r : ℕ)
    {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Matrix κ κ D →ₐ[F] Matrix (Fin r × κ) (Fin r × κ) D where
  toFun := blockEmbed r
  map_one' := by
    ext p q
    rcases p with ⟨a, i⟩
    rcases q with ⟨b, j⟩
    by_cases hab : a = b
    · subst hab
      simp [blockEmbed, Matrix.one_apply]
    · have hne : (a, i) ≠ (b, j) := fun h => hab (congrArg Prod.fst h)
      simp [blockEmbed, Matrix.one_apply, hab, hne]
  map_mul' := by
    intro A B
    ext p q
    exact blockEmbed_mul_apply r A B p q
  map_zero' := by
    ext p q
    by_cases hab : p.1 = q.1 <;> simp [blockEmbed, hab]
  map_add' := by
    intro A B
    ext p q
    by_cases hab : p.1 = q.1 <;> simp [blockEmbed, hab]
  map_smul' := by
    intro c A
    ext p q
    by_cases hab : p.1 = q.1 <;> simp [blockEmbed, hab]
  commutes' := by
    intro c
    ext p q
    rcases p with ⟨a, i⟩
    rcases q with ⟨b, j⟩
    change blockEmbed r (algebraMap F (Matrix κ κ D) c) (a, i) (b, j) =
      algebraMap F (Matrix (Fin r × κ) (Fin r × κ) D) c (a, i) (b, j)
    rw [show algebraMap F (Matrix κ κ D) c = Matrix.scalar κ (algebraMap F D c) from rfl,
      show algebraMap F (Matrix (Fin r × κ) (Fin r × κ) D) c =
        Matrix.scalar (Fin r × κ) (algebraMap F D c) from rfl]
    by_cases hab : a = b
    · subst hab
      simp [blockEmbed, Matrix.scalar_apply, Matrix.diagonal_apply]
    · simp [blockEmbed, hab, Matrix.scalar_apply, Matrix.diagonal_apply]

lemma blockEmbedAlgHom_injective {D : Type*} [Ring D] [Algebra F D] (r : ℕ) [NeZero r]
    {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Function.Injective (blockEmbedAlgHom (F := F) (D := D) r (κ := κ)) := by
  intro A B hAB
  exact blockEmbed_injective r hAB

/-- One step of the directed system: `M_{r^{m+1}}(D) ↪ M_{r^{m+2}}(D)`. -/
noncomputable def ampStep {D : Type*} [Ring D] [Algebra F D] (r m : ℕ) :
    AmpStage r D m →ₐ[F] AmpStage r D (m + 1) :=
  blockEmbedAlgHom (F := F) r (κ := Idx r m)

lemma ampStep_injective {D : Type*} [Ring D] [Algebra F D] (r m : ℕ) [NeZero r] :
    Function.Injective (ampStep (F := F) (D := D) r m) :=
  blockEmbedAlgHom_injective r

lemma ampStep_apply {D : Type*} [Ring D] [Algebra F D] (r k : ℕ)
    (A : AmpStage r D k) (p q : Fin r × Idx r k) :
    ampStep (F := F) (D := D) r k A p q =
      if p.1 = q.1 then A p.2 q.2 else 0 := rfl

/-- Iterated transitions in the directed system. -/
noncomputable def ampTrans {D : Type*} [Ring D] [Algebra F D] (r : ℕ) (m : ℕ) :
    ∀ n, m ≤ n → (AmpStage r D m →ₐ[F] AmpStage r D n) :=
  fun n h =>
    Nat.leRecOn (motive := fun n => AmpStage r D m →ₐ[F] AmpStage r D n)
      h
      (fun {k} (g : AmpStage r D m →ₐ[F] AmpStage r D k) =>
        (ampStep (F := F) (D := D) r k).comp g)
      (AlgHom.id F (AmpStage r D m))

lemma ampTrans_proof_irrel {D : Type*} [Ring D] [Algebra F D] (r : ℕ) {m n : ℕ}
    (h₁ h₂ : m ≤ n) :
    ampTrans (F := F) (D := D) r m n h₁ = ampTrans (F := F) (D := D) r m n h₂ := by
  unfold ampTrans
  rw [Subsingleton.elim h₁ h₂]

lemma ampTrans_self {D : Type*} [Ring D] [Algebra F D] (r m : ℕ) :
    ampTrans (F := F) (D := D) r m m le_rfl = AlgHom.id F (AmpStage r D m) := by
  unfold ampTrans
  rw [Nat.leRecOn_self]

lemma ampTrans_succ {D : Type*} [Ring D] [Algebra F D] (r : ℕ) {m k : ℕ}
    (h : m ≤ k) :
    ampTrans (F := F) (D := D) r m (k + 1) (Nat.le_succ_of_le h) =
      (ampStep (F := F) (D := D) r k).comp (ampTrans (F := F) (D := D) r m k h) := by
  unfold ampTrans
  rw [Nat.leRecOn_succ h]

lemma ampTrans_comp {D : Type*} [Ring D] [Algebra F D] (r : ℕ) {m n : ℕ}
    (hmn : m ≤ n) :
    ∀ {k : ℕ} (hnk : n ≤ k),
      (ampTrans (F := F) (D := D) r n k hnk).comp
        (ampTrans (F := F) (D := D) r m n hmn) =
      ampTrans (F := F) (D := D) r m k (le_trans hmn hnk) := by
  intro k hnk
  induction k, hnk using Nat.le_induction with
  | base =>
      rw [ampTrans_self, AlgHom.id_comp]
  | succ k hnk ih =>
      have h1 : m ≤ k + 1 := le_trans hmn (Nat.le_succ_of_le hnk)
      rw [ampTrans_proof_irrel (F := F) (D := D) r h1 (Nat.le_succ_of_le (le_trans hmn hnk))]
      rw [ampTrans_succ (F := F) (D := D) (r := r) (m := m) (k := k) (h := le_trans hmn hnk)]
      rw [ampTrans_succ (F := F) (D := D) (r := r) (m := n) (k := k) (h := hnk)]
      rw [AlgHom.comp_assoc, ih]

lemma ampTrans_injective {D : Type*} [Ring D] [Algebra F D] (r : ℕ) [NeZero r] {m n : ℕ}
    (h : m ≤ n) : Function.Injective (ampTrans (F := F) (D := D) r m n h) := by
  induction n, h using Nat.le_induction with
  | base =>
      rw [ampTrans_self]
      exact Function.injective_id
  | succ k hnk ih =>
      rw [ampTrans_succ (F := F) (D := D) (r := r) (m := m) (k := k) (h := hnk)]
      exact (ampStep_injective (F := F) (D := D) r k).comp ih

instance ampDirectedSystem {D : Type*} [Ring D] [Algebra F D] (r : ℕ) :
    DirectedSystem (fun m : ℕ => AmpStage r D m)
      (fun m n h => ampTrans (F := F) (D := D) r m n h) where
  map_self := by
    intro i x
    simp only [ampTrans_self, AlgHom.id_apply]
  map_map := by
    intro k j i hij hjk x
    have h := ampTrans_comp (F := F) (D := D) r hij hjk
    have hx := congrArg (fun g : AmpStage r D i →ₐ[F] AmpStage r D k => g x) h
    simpa [AlgHom.comp_apply] using hx

/-- The amplified colimit algebra `B^amp`. -/
abbrev AmpAlgebra (r : ℕ) (D : Type*) (F : Type*) [Field F] [Ring D] [Algebra F D] :=
  _root_.DirectLimit (fun m : ℕ => AmpStage r D m)
    (fun m n h => ampTrans (F := F) (D := D) r m n h)

/-- Canonical embedding of stage `m` into the colimit. -/
noncomputable def ampOf {D : Type*} [Ring D] [Algebra F D] (r m : ℕ) :
    AmpStage r D m →ₐ[F] AmpAlgebra r D F :=
  DirectLimit.Algebra.of (R := F) (G := fun m : ℕ => AmpStage r D m)
    (f := fun m n h => ampTrans (F := F) (D := D) r m n h) m

lemma ampOf_injective {D : Type*} [Ring D] [Algebra F D] (r m : ℕ) [NeZero r] :
    Function.Injective (ampOf (F := F) (D := D) r m) := by
  intro x y hxy
  apply DirectLimit.mk_injective (f := fun m n h => ampTrans (F := F) (D := D) r m n h)
    (fun i j hij => ampTrans_injective (F := F) (D := D) r hij) m
  exact hxy


/-! ## Block expansion and reindexing for Munn algebras -/

/-- Reindexing a Munn algebra along an equivalence of index sets. -/
lemma munnIsZPDSigma_reindex {B : Type*} [Ring B] [Algebra F B]
    {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (e : σ ≃ τ) (P : Matrix σ σ B) :
    MunnIsZPDSigma (F := F) σ P ↔
      MunnIsZPDSigma (F := F) τ (fun i j => P (e.symm i) (e.symm j)) := by
  let eA : Matrix σ σ B ≃ₐ[F] Matrix τ τ B := Matrix.reindexAlgEquiv F B e
  apply isZPD_iff_linearEquiv eA.toLinearEquiv
  intro X Y
  change eA (X * P * Y) = eA X * eA P * eA Y
  simp only [map_mul]

/-- Expanding an `n × n` matrix of `κ × κ` matrices into an `(n × κ) × (n × κ)` matrix. -/
def expandMatrix {D : Type*} {κ : Type*} {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (Matrix κ κ D)) :
    Matrix (Fin n × κ) (Fin n × κ) D :=
  fun p q => X p.1 q.1 p.2 q.2

/-- Collapsing an `(n × κ) × (n × κ)` matrix into an `n × n` matrix of `κ × κ` matrices. -/
def collapseMatrix {D : Type*} {κ : Type*} {n : ℕ}
    (Y : Matrix (Fin n × κ) (Fin n × κ) D) :
    Matrix (Fin n) (Fin n) (Matrix κ κ D) :=
  fun i j a b => Y (i, a) (j, b)

noncomputable def expandMatrixLin {D : Type*} [Ring D] [Algebra F D]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ) :
    Matrix (Fin n) (Fin n) (Matrix κ κ D) →ₗ[F]
      Matrix (Fin n × κ) (Fin n × κ) D :=
  { toFun := expandMatrix
    map_add' := by
      intro X Y
      ext p q
      simp only [expandMatrix, Matrix.add_apply]
    map_smul' := by
      intro c X
      ext p q
      simp only [expandMatrix, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
        RingHom.id_apply] }

noncomputable def collapseMatrixLin {D : Type*} [Ring D] [Algebra F D]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ) :
    Matrix (Fin n × κ) (Fin n × κ) D →ₗ[F]
      Matrix (Fin n) (Fin n) (Matrix κ κ D) :=
  { toFun := collapseMatrix
    map_add' := by
      intro X Y
      ext i j a b
      simp only [collapseMatrix, Matrix.add_apply]
    map_smul' := by
      intro c X
      ext i j a b
      simp only [collapseMatrix, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply] }

noncomputable def expandMatrixEquiv {D : Type*} [Ring D] [Algebra F D]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ) :
    Matrix (Fin n) (Fin n) (Matrix κ κ D) ≃ₗ[F]
      Matrix (Fin n × κ) (Fin n × κ) D :=
  LinearEquiv.ofLinear (expandMatrixLin (F := F) n) (collapseMatrixLin (F := F) n)
    (by ext Y p q; rfl)
    (by ext X i k a b; rfl)

@[simp]
lemma expandMatrixEquiv_apply {D : Type*} [Ring D] [Algebra F D]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ)
    (X : Matrix (Fin n) (Fin n) (Matrix κ κ D)) :
    expandMatrixEquiv (F := F) n X = expandMatrix X := rfl

lemma expandMatrix_munn {D : Type*} [Ring D] [Algebra F D]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ)
    (P X Y : Matrix (Fin n) (Fin n) (Matrix κ κ D)) :
    expandMatrix (munnBilin (F := F) (Matrix κ κ D) n P X Y) =
      munnBilinSigma (F := F) (Fin n × κ) (expandMatrix P) (expandMatrix X)
        (expandMatrix Y) := by
  ext p q
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  simp only [expandMatrix, munnBilin_apply, munnBilinSigma_apply, Matrix.mul_apply,
    Matrix.sum_apply, Fintype.sum_prod_type]


lemma munnIsZPD_blockExpand_iff {D : Type*} [Ring D] [Algebra F D]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix κ κ D)) :
    MunnIsZPD (F := F) (Matrix κ κ D) n P ↔
      MunnIsZPDSigma (F := F) (Fin n × κ) (expandMatrix P) := by
  let e := expandMatrixEquiv (F := F) (D := D) (κ := κ) n
  exact isZPD_iff_linearEquiv e (fun X Y => expandMatrix_munn n P X Y)

/-- A lifted Munn algebra on a successor stage is zpd: after block expansion it is
a block-diagonal copy of the previous stage matrix, hence covered by the generalized
hyperbolic lemma. -/
theorem stageMunnIsZPD_step {D : Type*} [DivisionRing D] [Algebra F D]
    {r : ℕ} (hr : 2 ≤ r) (k : ℕ) {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) (AmpStage r D k)) :
    MunnIsZPD (F := F) (AmpStage r D (k + 1)) n
      (fun i j => ampStep (F := F) (D := D) r k (Q i j)) := by
  classical
  let κ : Type := Idx r k
  let N : ℕ := Fintype.card (Fin n × κ)
  let e : (Fin n × κ) ≃ Fin N := Fintype.equivFin (Fin n × κ)
  let Qexp : Matrix (Fin n × κ) (Fin n × κ) D := expandMatrix Q
  let Qfin : Matrix (Fin N) (Fin N) D := fun p q => Qexp (e.symm p) (e.symm q)
  let lifted : Matrix (Fin n) (Fin n) (AmpStage r D (k + 1)) :=
    fun i j => ampStep (F := F) (D := D) r k (Q i j)
  let E : (Fin n × Idx r (k + 1)) ≃ (Fin r × Fin N) :=
    { toFun := fun p => (p.2.1, e (p.1, p.2.2))
      invFun := fun q => ((e.symm q.2).1, (q.1, (e.symm q.2).2))
      left_inv := by
        intro p
        apply Prod.ext
        · simp only [Prod.fst, e.symm_apply_apply]
        · apply Prod.ext
          · simp only [Prod.snd, Prod.fst]
          · simp only [Prod.snd, e.symm_apply_apply]
      right_inv := by
        intro q
        apply Prod.ext
        · simp only [Prod.fst, e.apply_symm_apply]
        · simp only [Prod.snd, e.apply_symm_apply] }
  have hE_symm : ∀ (a : Fin r) (p : Fin N),
      E.symm (a, p) = ((e.symm p).1, (a, (e.symm p).2)) := by
    intro a p
    rfl
  have hEq : (fun i j : Fin r × Fin N =>
      expandMatrix lifted (E.symm i) (E.symm j)) = blockCopy r N Qfin := by
    ext p q
    rcases p with ⟨a, p'⟩
    rcases q with ⟨b, q'⟩
    rw [hE_symm a p', hE_symm b q']
    simp only [expandMatrix, lifted, ampStep_apply, blockEmbed, blockCopy, Qfin, Qexp]
  have hblock : MunnIsZPDSigma (F := F) (Fin r × Fin N) (blockCopy r N Qfin) :=
    munnIsZPDSigma_blockCopy (F := F) hr Qfin
  have hsig : MunnIsZPDSigma (F := F) (Fin n × Idx r (k + 1))
      (expandMatrix lifted) := by
    have hiff := munnIsZPDSigma_reindex (F := F) (B := D) E (expandMatrix lifted)
    apply hiff.mpr
    rw [hEq]
    exact hblock
  exact (munnIsZPD_blockExpand_iff (F := F) (D := D) (κ := Idx r (k + 1)) (n := n)
    lifted).mpr hsig


/-! ## Matrix algebras over division rings are generated by idempotents -/

section MatrixIdempotentGeneral

variable {D : Type*} [Ring D] [Algebra F D]

/-- Matrix unit with entry `a` at `(i,j)` and zero elsewhere (general finite index type). -/
def matUnitG {σ : Type*} [DecidableEq σ] [Zero D] (i j : σ) (a : D) : Matrix σ σ D :=
  fun k l => if k = i ∧ l = j then a else 0

lemma matUnitG_mul {σ : Type*} [Fintype σ] [DecidableEq σ] (i j k l : σ) (a b : D) :
    matUnitG i j a * matUnitG k l b =
      if j = k then matUnitG i l (a * b) else 0 := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [matUnitG]
  by_cases hjk : j = k
  · rw [if_pos hjk]
    subst hjk
    rw [Finset.sum_eq_single j]
    · by_cases hx : x = i <;> by_cases hy : y = l <;>
        simp [matUnitG, hx, hy]
    · intro m _ hm
      have h : ¬ (x = i ∧ m = j) := fun h => hm h.2
      simp [h]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [if_neg hjk, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hmj : m = j
    · have hmk : ¬ (m = k ∧ y = l) := fun h => hjk (hmj ▸ h.1)
      simp [hmk]
    · have hfirst : ¬ (x = i ∧ m = j) := fun h => hmj h.2
      simp [hfirst]

lemma matUnitG_diag_sq {σ : Type*} [Fintype σ] [DecidableEq σ] (i : σ) :
    matUnitG i i (1 : D) * matUnitG i i (1 : D) = matUnitG i i 1 := by
  rw [matUnitG_mul, if_pos rfl, mul_one]

lemma matUnitG_mul_diag_left {σ : Type*} [Fintype σ] [DecidableEq σ] (i j : σ) (a : D) :
    matUnitG i i (1 : D) * matUnitG i j a = matUnitG i j a := by
  rw [matUnitG_mul, if_pos rfl, one_mul]

lemma matUnitG_mul_diag_right_ne {σ : Type*} [Fintype σ] [DecidableEq σ]
    {i j : σ} (hij : i ≠ j) (a : D) :
    matUnitG i j a * matUnitG i i (1 : D) = 0 := by
  rw [matUnitG_mul, if_neg (fun h : j = i => hij h.symm)]

lemma matUnitG_sq_ne {σ : Type*} [Fintype σ] [DecidableEq σ]
    {i j : σ} (hij : i ≠ j) (a b : D) :
    matUnitG i j a * matUnitG i j b = 0 := by
  rw [matUnitG_mul, if_neg (fun h : j = i => hij h.symm)]

lemma matUnitG_idem_off {σ : Type*} [Fintype σ] [DecidableEq σ]
    {i j : σ} (hij : i ≠ j) (a : D) :
    IsIdempotentElem (matUnitG i i (1 : D) + matUnitG i j a) := by
  change (matUnitG i i 1 + matUnitG i j a) * (matUnitG i i 1 + matUnitG i j a) =
    matUnitG i i 1 + matUnitG i j a
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  rw [matUnitG_diag_sq, matUnitG_mul_diag_left, matUnitG_mul_diag_right_ne hij,
    matUnitG_sq_ne hij]
  abel

lemma matUnitG_mul_off_diag_eq_diag {σ : Type*} [Fintype σ] [DecidableEq σ]
    {i j : σ} (hij : i ≠ j) (a : D) :
    matUnitG i j a * matUnitG j i (1 : D) = matUnitG i i a := by
  rw [matUnitG_mul, if_pos rfl, mul_one]

lemma matUnitG_sum_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    (X : Matrix σ σ D) :
    (∑ i : σ, ∑ j : σ, matUnitG i j (X i j)) = X := by
  ext k l
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, matUnitG]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single l]
    · simp only [and_self, if_true]
    · intro l' _ hl'
      have h : l ≠ l' := Ne.symm hl'
      simp [matUnitG, h]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  · intro k' _ hk'
    apply Finset.sum_eq_zero
    intro l' _
    have h : k ≠ k' := Ne.symm hk'
    simp [matUnitG, h]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- A matrix algebra of size at least two over a unital algebra is generated by
idempotents (general finite index type). -/
theorem matrix_generatedByIdempotents_gen {σ : Type*} [Fintype σ] [DecidableEq σ]
    [Nontrivial σ] :
    GeneratedByIdempotents (K := F) (A := Matrix σ σ D) := by
  classical
  let S : Subalgebra F (Matrix σ σ D) :=
    Algebra.adjoin F {e : Matrix σ σ D | IsIdempotentElem e}
  have hdiag_idem : ∀ i : σ, matUnitG i i (1 : D) ∈ S := by
    intro i
    exact Algebra.subset_adjoin (by
      change IsIdempotentElem (matUnitG i i (1 : D))
      rw [IsIdempotentElem]
      exact matUnitG_diag_sq i)
  have hoff_mem : ∀ (i j : σ) (a : D), i ≠ j → matUnitG i j a ∈ S := by
    intro i j a hij
    have hsum : matUnitG i i (1 : D) + matUnitG i j a ∈ S := by
      exact Algebra.subset_adjoin (by
        change IsIdempotentElem (matUnitG i i (1 : D) + matUnitG i j a)
        exact matUnitG_idem_off hij a)
    have hsub := S.sub_mem hsum (hdiag_idem i)
    have heq : (matUnitG i i (1 : D) + matUnitG i j a) - matUnitG i i (1 : D) =
        matUnitG i j a := by
      rw [add_sub_cancel_left]
    rwa [heq] at hsub
  have hdiag_all : ∀ (i : σ) (a : D), matUnitG i i a ∈ S := by
    intro i a
    obtain ⟨j, hji⟩ := exists_ne (i : σ)
    have hij : i ≠ j := hji.symm
    have hprod := S.mul_mem (hoff_mem i j a hij) (hoff_mem j i (1 : D) hji)
    rw [matUnitG_mul_off_diag_eq_diag hij a] at hprod
    exact hprod
  have hunits : ∀ (i j : σ) (a : D), matUnitG i j a ∈ S := by
    intro i j a
    by_cases hij : i = j
    · subst hij
      exact hdiag_all i a
    · exact hoff_mem i j a hij
  apply eq_top_iff.mpr
  intro X _hX
  change X ∈ S
  rw [← matUnitG_sum_eq X]
  apply S.sum_mem
  intro i _
  apply S.sum_mem
  intro j _
  exact hunits i j (X i j)

theorem matrix_isZPDAlgebra_gen {σ : Type*} [Fintype σ] [DecidableEq σ]
    [Nontrivial σ] :
    Research.Zpd.IsZPDAlgebra (K := F) (A := Matrix σ σ D) :=
  Research.Zpd.isZPD_of_generatedByIdempotents
    (matrix_generatedByIdempotents_gen (F := F) (D := D))

end MatrixIdempotentGeneral


/-! ## Cardinality and nontriviality of the index types -/

lemma cardIdx (r : ℕ) : ∀ m : ℕ, Fintype.card (Idx r m) = r ^ (m + 1)
  | 0 => by
      change Fintype.card (Fin r) = r ^ (0 + 1)
      rw [Fintype.card_fin, pow_one]
  | m + 1 => by
      change Fintype.card (Fin r × Idx r m) = r ^ (m + 1 + 1)
      rw [Fintype.card_prod, Fintype.card_fin, cardIdx r m]
      ring

lemma nontrivial_Idx {r : ℕ} (hr : 2 ≤ r) (m : ℕ) : Nontrivial (Idx r m) := by
  rw [← Fintype.one_lt_card_iff_nontrivial, cardIdx]
  have hr1 : 1 < r := lt_of_lt_of_le (Nat.lt_succ_self 1) hr
  exact Nat.one_lt_pow (Nat.succ_ne_zero m) hr1

lemma nonempty_Idx {r : ℕ} (hr : 2 ≤ r) (m : ℕ) : Nonempty (Idx r m) := by
  haveI : Nontrivial (Idx r m) := nontrivial_Idx hr m
  exact ⟨Classical.choice (inferInstance : Nonempty (Idx r m))⟩

/-! ## Stage subalgebras of the amplified colimit -/

/-- The `m`-th stage as a subalgebra of the amplified colimit. -/
noncomputable def ampStageSub {D : Type*} [Ring D] [Algebra F D] (r m : ℕ) :
    Subalgebra F (AmpAlgebra r D F) :=
  (ampOf (F := F) (D := D) r m).range

lemma ampOf_ampTrans {D : Type*} [Ring D] [Algebra F D] (r : ℕ) {m n : ℕ}
    (h : m ≤ n) (x : AmpStage r D m) :
    ampOf (F := F) (D := D) r n (ampTrans (F := F) (D := D) r m n h x) =
      ampOf (F := F) (D := D) r m x :=
  DirectLimit.Algebra.of_f (R := F) (G := fun m : ℕ => AmpStage r D m)
    (f := fun m n h => ampTrans (F := F) (D := D) r m n h) h x

lemma ampStageSub_mono {D : Type*} [Ring D] [Algebra F D] (r : ℕ) {m n : ℕ}
    (h : m ≤ n) : ampStageSub (F := F) (D := D) r m ≤ ampStageSub (F := F) (D := D) r n := by
  intro y hy
  rcases hy with ⟨x, rfl⟩
  exact ⟨ampTrans (F := F) (D := D) r m n h x, ampOf_ampTrans (F := F) (D := D) r h x⟩

lemma ampStageSub_union {D : Type*} [Ring D] [Algebra F D] (r : ℕ)
    (y : AmpAlgebra r D F) :
    ∃ m : ℕ, y ∈ ampStageSub (F := F) (D := D) r m := by
  obtain ⟨m, x, hx⟩ := DirectLimit.exists_eq_mk
    (f := fun m n h => ampTrans (F := F) (D := D) r m n h) y
  exact ⟨m, x, hx.symm⟩

noncomputable def ampStageEquiv {D : Type*} [Ring D] [Algebra F D] {r : ℕ}
    (hr : 2 ≤ r) (m : ℕ) :
    AmpStage r D m ≃ₐ[F] ampStageSub (F := F) (D := D) r m := by
  haveI : NeZero r := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 1) hr)⟩
  exact AlgEquiv.ofInjective (ampOf (F := F) (D := D) r m)
    (ampOf_injective (F := F) (D := D) r m)

lemma ampStageSub_isZPDAlgebra {D : Type*} [Ring D] [Algebra F D] {r : ℕ}
    (hr : 2 ≤ r) (m : ℕ) :
    Research.Zpd.IsZPDAlgebra (K := F) (A := ampStageSub (F := F) (D := D) r m) := by
  haveI : NeZero r := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 1) hr)⟩
  haveI : Nontrivial (Idx r m) := nontrivial_Idx hr m
  have hstage : Research.Zpd.IsZPDAlgebra (K := F) (A := AmpStage r D m) :=
    matrix_isZPDAlgebra_gen (F := F) (D := D)
  change Research.Zpd.IsZPD (Research.Zpd.mulBilin (K := F) (A := AmpStage r D m)) at hstage
  have he : ∀ x y : AmpStage r D m,
      (ampStageEquiv (F := F) (D := D) hr m) (Research.Zpd.mulBilin (K := F) x y) =
        Research.Zpd.mulBilin (K := F)
          ((ampStageEquiv (F := F) (D := D) hr m) x)
          ((ampStageEquiv (F := F) (D := D) hr m) y) := by
    intro x y
    exact map_mul (ampStageEquiv (F := F) (D := D) hr m) x y
  exact (isZPD_iff_linearEquiv
    (ampStageEquiv (F := F) (D := D) hr m).toLinearEquiv he).mp hstage

/-- Stage zpd of a lifted matrix, transferred to the range subalgebra. -/
lemma ampStageSub_munnIsZPD_step {D : Type*} [DivisionRing D] [Algebra F D]
    {r : ℕ} (hr : 2 ≤ r) (k : ℕ) {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) (AmpStage r D k)) :
    MunnIsZPD (F := F) (ampStageSub (F := F) (D := D) r (k + 1)) n
      ((ampStageEquiv (F := F) (D := D) hr (k + 1)).mapMatrix
        (fun i j => ampStep (F := F) (D := D) r k (Q i j))) := by
  haveI : NeZero r := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 1) hr)⟩
  exact (munnIsZPD_map_algEquiv (ampStageEquiv (F := F) (D := D) hr (k + 1)) _).mp
    (stageMunnIsZPD_step (F := F) hr k Q)

/-- Lifting a block-copy matrix through all later stages preserves zpd. -/
lemma ampStageSub_munnIsZPD_lift {D : Type*} [DivisionRing D] [Algebra F D]
    {r : ℕ} (hr : 2 ≤ r) (m0 : ℕ) {n : ℕ}
    (Q0 : Matrix (Fin n) (Fin n) (AmpStage r D m0)) :
    ∀ {α : ℕ} (hα : m0 + 1 ≤ α),
      MunnIsZPD (F := F) (ampStageSub (F := F) (D := D) r α) n
        (liftMatrix (F := F) (ampStageSub (F := F) (D := D) r)
          (ampStageSub_mono (F := F) (D := D) r hα) n
          ((ampStageEquiv (F := F) (D := D) hr (m0 + 1)).mapMatrix
            (fun i j => ampStep (F := F) (D := D) r m0 (Q0 i j)))) := by
  intro α hα
  haveI : NeZero r := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 1) hr)⟩
  have hαpos : α ≠ 0 := by
    intro h0; subst h0
    exact absurd hα (Nat.not_le.mpr (Nat.succ_pos m0))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hαpos
  have hk_le : m0 ≤ k := Nat.le_of_succ_le_succ hα
  let Qlift : Matrix (Fin n) (Fin n) (AmpStage r D (k + 1)) :=
    fun i j => ampTrans (F := F) (D := D) r (m0 + 1) (k + 1) hα
      (ampStep (F := F) (D := D) r m0 (Q0 i j))
  have hmatrix_eq : liftMatrix (F := F) (ampStageSub (F := F) (D := D) r)
      (ampStageSub_mono (F := F) (D := D) r hα) n
      ((ampStageEquiv (F := F) (D := D) hr (m0 + 1)).mapMatrix
        (fun i j => ampStep (F := F) (D := D) r m0 (Q0 i j))) =
      (ampStageEquiv (F := F) (D := D) hr (k + 1)).mapMatrix Qlift := by
    ext i j
    simp only [liftMatrix, AlgEquiv.mapMatrix_apply, Matrix.map_apply,
      Subalgebra.coe_inclusion]
    exact (ampOf_ampTrans (F := F) (D := D) r hα _).symm
  rw [hmatrix_eq]
  have hstage : MunnIsZPD (F := F) (AmpStage r D (k + 1)) n Qlift := by
    by_cases hkm : k = m0
    · subst k
      have hQeq : Qlift = fun i j => ampStep (F := F) (D := D) r m0 (Q0 i j) := by
        apply Matrix.ext
        intro i j
        apply Matrix.ext
        intro p q
        change ampTrans (F := F) (D := D) r (m0 + 1) (m0 + 1) hα
          (ampStep (F := F) (D := D) r m0 (Q0 i j)) p q =
            ampStep (F := F) (D := D) r m0 (Q0 i j) p q
        rw [ampTrans_proof_irrel (F := F) (D := D) r hα le_rfl, ampTrans_self]
        rfl
      rw [hQeq]
      exact stageMunnIsZPD_step (F := F) hr m0 Q0
    · have hk_ge : m0 + 1 ≤ k := by
        have hle : m0 ≤ k := Nat.succ_le_succ_iff.mp hα
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle (Ne.symm hkm))
      let Qpre : Matrix (Fin n) (Fin n) (AmpStage r D k) :=
        fun i j => ampTrans (F := F) (D := D) r (m0 + 1) k hk_ge
          (ampStep (F := F) (D := D) r m0 (Q0 i j))
      have hQeq : Qlift = fun i j => ampStep (F := F) (D := D) r k (Qpre i j) := by
        apply Matrix.ext
        intro i j
        apply Matrix.ext
        intro p q
        change ampTrans (F := F) (D := D) r (m0 + 1) (k + 1) hα
          (ampStep (F := F) (D := D) r m0 (Q0 i j)) p q =
            ampStep (F := F) (D := D) r k
              (ampTrans (F := F) (D := D) r (m0 + 1) k hk_ge
                (ampStep (F := F) (D := D) r m0 (Q0 i j))) p q
        rw [ampTrans_proof_irrel (F := F) (D := D) r hα
          (Nat.le_succ_of_le hk_ge)]
        rw [ampTrans_succ (F := F) (D := D) (r := r) (m := m0 + 1) (k := k)
          (h := hk_ge)]
        rfl
      rw [hQeq]
      exact stageMunnIsZPD_step (F := F) hr k Qpre
  exact (munnIsZPD_map_algEquiv (ampStageEquiv (F := F) (D := D) hr (k + 1))
    Qlift).mp hstage

/-- Theorem `thm:amplified-colimit`, Munn-zpd part: every Munn algebra over the
amplified colimit is zpd. -/
theorem ampAlgebra_munnIsZPD {D : Type*} [DivisionRing D] [Algebra F D]
    {r : ℕ} (hr : 2 ≤ r) {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (AmpAlgebra r D F)) :
    MunnIsZPD (F := F) (AmpAlgebra r D F) n P := by
  classical
  haveI : NeZero r := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 1) hr)⟩
  let C : ℕ → Subalgebra F (AmpAlgebra r D F) :=
    fun m => ampStageSub (F := F) (D := D) r m
  have hmono : ∀ {m n : ℕ}, m ≤ n → C m ≤ C n :=
    fun h => ampStageSub_mono (F := F) (D := D) r h
  have hunion : ∀ y : AmpAlgebra r D F, ∃ m, y ∈ C m :=
    fun y => ampStageSub_union (F := F) (D := D) r y
  obtain ⟨m0, -, hPmem⟩ := exists_stage_matrix (F := F) C hmono hunion P 0
  have hex : ∀ i j : Fin n, ∃ x : AmpStage r D m0,
      ampOf (F := F) (D := D) r m0 x = P i j := by
    intro i j
    have hmem : P i j ∈ (ampOf (F := F) (D := D) r m0).range := hPmem i j
    exact hmem
  let Q0 : Matrix (Fin n) (Fin n) (AmpStage r D m0) :=
    fun i j => Classical.choose (hex i j)
  have hQ0 : ∀ i j, ampOf (F := F) (D := D) r m0 (Q0 i j) = P i j :=
    fun i j => Classical.choose_spec (hex i j)
  let α0 : ℕ := m0 + 1
  let P0 : Matrix (Fin n) (Fin n) (C α0) :=
    (ampStageEquiv (F := F) (D := D) hr α0).mapMatrix
      (fun i j => ampStep (F := F) (D := D) r m0 (Q0 i j))
  have hC : ∀ α (hα : α0 ≤ α),
      MunnIsZPD (F := F) (C α) n (liftMatrix (F := F) C (hmono hα) n P0) := by
    intro α hα
    exact ampStageSub_munnIsZPD_lift (F := F) (D := D) hr m0 Q0 hα
  have hres := munnIsZPD_of_directed_union (F := F) C hmono hunion P0 hC
  have hcoeeq : coerceMatrix (F := F) (C α0) n P0 = P := by
    ext i j
    change ampOf (F := F) (D := D) r (m0 + 1)
      (ampStep (F := F) (D := D) r m0 (Q0 i j)) = P i j
    have hstep : ampTrans (F := F) (D := D) r m0 (m0 + 1) (Nat.le_succ m0) =
        ampStep (F := F) (D := D) r m0 := by
      rw [ampTrans_succ (F := F) (D := D) (r := r) (m := m0) (k := m0)
        (h := le_rfl), ampTrans_self, AlgHom.comp_id]
    rw [← hstep, ampOf_ampTrans (F := F) (D := D) r (Nat.le_succ m0) (Q0 i j)]
    exact hQ0 i j
  rw [hcoeeq] at hres
  exact hres

/-- Theorem `thm:directed-unions`(i) applied to the amplified stages: the
amplified colimit is zpd as an algebra. -/
theorem ampAlgebra_isZPDAlgebra {D : Type*} [DivisionRing D] [Algebra F D]
    {r : ℕ} (hr : 2 ≤ r) :
    Research.Zpd.IsZPDAlgebra (K := F) (A := AmpAlgebra r D F) := by
  classical
  let C : ℕ → Subalgebra F (AmpAlgebra r D F) :=
    fun m => ampStageSub (F := F) (D := D) r m
  have hmono : ∀ {m n : ℕ}, m ≤ n → C m ≤ C n :=
    fun h => ampStageSub_mono (F := F) (D := D) r h
  have hunion : ∀ y : AmpAlgebra r D F, ∃ m, y ∈ C m :=
    fun y => ampStageSub_union (F := F) (D := D) r y
  exact isZPDAlgebra_of_directed_union (F := F) C hmono hunion
    (fun m => ampStageSub_isZPDAlgebra (F := F) (D := D) hr m)

/-! ## Infinite-dimensionality and simplicity of the amplified colimit -/

theorem ampAlgebra_not_finiteDimensional {D : Type*} [DivisionRing D] [Algebra F D]
    {r : ℕ} (hr : 2 ≤ r) :
    ¬ FiniteDimensional F (AmpAlgebra r D F) := by
  classical
  intro hfin
  haveI : Module.Finite F (AmpAlgebra r D F) := hfin
  haveI : NeZero r := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 1) hr)⟩
  let N : ℕ := Module.finrank F (AmpAlgebra r D F)
  let m : ℕ := N
  have hcard_gt : N < Fintype.card (Idx r m) := by
    rw [cardIdx]
    have h2le : 2 ^ (m + 1) ≤ r ^ (m + 1) :=
      Nat.pow_le_pow_left hr (m + 1)
    have hNlt : N < 2 ^ (m + 1) := by
      have hlt := Nat.lt_two_pow_self (n := m)
      have hstep : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_succ m)
      exact lt_of_lt_of_le hlt (le_trans (le_refl _) hstep)
    exact lt_of_lt_of_le hNlt h2le
  obtain ⟨d, hd⟩ := exists_ne (0 : D)
  let u : Idx r m → Matrix (Idx r m) (Idx r m) D :=
    fun i => matUnitG i i d
  have hli_stage : LinearIndependent F u := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hpoint : (∑ j ∈ s, g j • u j) i i = 0 := by
      have h := congrFun (congrFun hsum i) i
      simpa using h
    have heval : (∑ j ∈ s, g j • u j) i i = g i • d := by
      simp only [u, Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, matUnitG]
      rw [Finset.sum_eq_single i]
      · simp only [and_self, if_true]
      · intro j _ hji
        have hne : i ≠ j := Ne.symm hji
        simp [matUnitG, hne]
      · intro hi'; exact absurd hi hi'
    rw [heval] at hpoint
    have hsmul : algebraMap F D (g i) * d = 0 := by
      simpa [Algebra.smul_def] using hpoint
    rcases mul_eq_zero.mp hsmul with h0 | hd0
    · have hginj : algebraMap F D (g i) = algebraMap F D 0 := by simpa using h0
      exact RingHom.injective (algebraMap F D) hginj
    · exact absurd hd0 hd
  let v : Idx r m → AmpAlgebra r D F := fun i => ampOf (F := F) (D := D) r m (u i)
  have hli_v : LinearIndependent F v := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hsum_stage : (∑ j ∈ s, g j • u j) = 0 := by
      apply ampOf_injective (F := F) (D := D) r m
      simpa [v, map_sum, map_smul] using hsum
    exact (linearIndependent_iff'.mp hli_stage) s g hsum_stage i hi
  have hle := LinearIndependent.fintype_card_le_finrank hli_v
  exact (not_lt_of_ge hle) hcard_gt

theorem ampAlgebra_isSimpleRing {D : Type*} [DivisionRing D] [Algebra F D]
    {r : ℕ} (hr : 2 ≤ r) :
    IsSimpleRing (AmpAlgebra r D F) := by
  classical
  haveI : NeZero r := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 1) hr)⟩
  haveI : Nontrivial (AmpAlgebra r D F) := by
    haveI : Nonempty (Idx r 0) := nonempty_Idx hr 0
    let i0 : Idx r 0 := Classical.choice (inferInstance : Nonempty (Idx r 0))
    let M : AmpStage r D 0 := matUnitG i0 i0 (1 : D)
    have hM0 : M ≠ 0 := by
      intro h0
      have hval := congrFun (congrFun h0 i0) i0
      simp [M, matUnitG] at hval
    refine ⟨ampOf (F := F) (D := D) r 0 M, 0, ?_⟩
    intro hzero
    apply hM0
    apply ampOf_injective (F := F) (D := D) r 0
    simpa using hzero
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    have hxex : ∃ x : AmpAlgebra r D F, x ∈ I ∧ x ≠ 0 := by
      by_contra h
      have hall : ∀ x, x ∈ I → x = 0 := by
        intro x hx
        by_contra hx0
        exact h ⟨x, hx, hx0⟩
      apply hI
      apply le_antisymm ?_ bot_le
      intro x hx
      rw [TwoSidedIdeal.mem_bot]
      exact hall x hx
    obtain ⟨x, hxI, hx0⟩ := hxex
    obtain ⟨m, a, hxa⟩ := DirectLimit.exists_eq_mk
      (f := fun m n h => ampTrans (F := F) (D := D) r m n h) x
    have hx_eq : ampOf (F := F) (D := D) r m a = x := hxa.symm
    have ha0 : a ≠ 0 := by
      intro ha
      apply hx0
      rw [← hx_eq, ha, map_zero]
    haveI : Nonempty (Idx r m) := nonempty_Idx hr m
    haveI : IsSimpleRing (AmpStage r D m) := IsSimpleRing.matrix (Idx r m) D
    let J : TwoSidedIdeal (AmpStage r D m) :=
      TwoSidedIdeal.comap (ampOf (F := F) (D := D) r m).toRingHom I
    have haJ : a ∈ J := by
      rw [TwoSidedIdeal.mem_comap]
      change ampOf (F := F) (D := D) r m a ∈ I
      rw [hx_eq]
      exact hxI
    have h1J : (1 : AmpStage r D m) ∈ J :=
      IsSimpleRing.one_mem_of_ne_zero_mem J ha0 haJ
    have h1I : (1 : AmpAlgebra r D F) ∈ I := by
      rw [TwoSidedIdeal.mem_comap] at h1J
      simpa using h1J
    exact TwoSidedIdeal.eq_top I h1I

end Zpd.BlockH
