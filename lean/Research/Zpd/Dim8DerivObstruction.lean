import Research.Zpd.Dim8NonSplit
import Research.Zpd.Dim8Derivation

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

namespace Zpd.BB22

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

/-- If `K/F` is a separable field extension, its `F`-subalgebra center
`Subalgebra.center F K` is separable over `F`. -/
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
  exact IsSeparable.of_algHom (x := x) F incl
    (Algebra.IsSeparable.isSeparable F x.1)

/-- If `K/F` is a finite separable field extension and `n ≥ 1`, then the
matrix algebra `M_n(K)` is a separable algebra in the paper's sense. -/
theorem isSeparableAlgebra_matrix_of_isSeparable {F : Type u} {K : Type v}
    [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] {n : ℕ} (hn : 0 < n) :
    ZpdPaper.IsSeparableAlgebra F (Matrix (Fin n) (Fin n) K) := by
  classical
  have hcenter : Algebra.IsSeparable F (Subalgebra.center F K) :=
    center_isSeparable (F := F) (K := K)
  refine ⟨ULift.{u} (Fin 1), inferInstance, fun _ => n, fun _ => K,
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => hcenter,
    fun _ => ⟨Nat.pos_iff_ne_zero.mp hn⟩, ?_⟩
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


end Zpd.BB22
