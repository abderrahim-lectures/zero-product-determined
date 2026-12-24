import Research.Zpd.Foundation

/-!
# Concrete ZPD algebra models

This file records a small catalogue of explicit algebras and proves their
zero-product-determined and two-sided zero-product-determined properties.
The lemmas are independent of the classification machinery in the paper:
matrix algebras `M₂(R)` and the dual-number matrix algebra
`D₈ = M₂(F[ε]/(ε²))` are handled directly from matrix units and idempotents.
-/

open scoped TensorProduct
open LinearMap Matrix

set_option linter.unusedSectionVars false

namespace Zpd.Models

/-! ## Explicit idempotent generation for `M₂(R)` -/

section MatrixTwo

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- Matrix unit `Eᵢⱼ(r)` in `M₂(R)`. -/
def matE (i j : Fin 2) (r : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.single i j r

@[simp]
lemma matE_apply (i j : Fin 2) (r : R) (i' j' : Fin 2) :
    matE i j r i' j' = if i = i' ∧ j = j' then r else 0 :=
  Matrix.single_apply i j r i' j'

lemma matE_mul_matE (i j k l : Fin 2) (r s : R) :
    matE i j r * matE k l s = if j = k then matE i l (r * s) else 0 := by
  ext m n
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    fin_cases m <;> fin_cases n <;>
    simp [matE_apply, Matrix.mul_apply, Fin.sum_univ_two]

lemma matE_mul_E00 (i j : Fin 2) (r : R) :
    matE i j r * matE 0 0 1 = if j = 0 then matE i 0 r else 0 := by
  simpa using matE_mul_matE i j 0 0 r 1

@[simp] lemma E00_idem : IsIdempotentElem (matE 0 0 (1 : R)) := by
  rw [IsIdempotentElem, matE_mul_matE]
  simp

@[simp] lemma E00_add_E01_idem (r : R) :
    IsIdempotentElem (matE 0 0 1 + matE 0 1 r) := by
  rw [IsIdempotentElem]
  rw [mul_add, add_mul, add_mul]
  simp [matE_mul_matE, add_assoc]

@[simp] lemma E00_add_E10_idem (r : R) :
    IsIdempotentElem (matE 0 0 1 + matE 1 0 r) := by
  rw [IsIdempotentElem]
  rw [mul_add, add_mul, add_mul]
  simp [matE_mul_matE, add_assoc]

/-- Every matrix algebra `M₂(R)` over a commutative ring `R` that is an
`K`-algebra is generated, as a `K`-algebra, by its idempotents. -/
theorem matrix2_generatedByIdempotents :
    GeneratedByIdempotents (K := K) (A := Matrix (Fin 2) (Fin 2) R) := by
  rw [GeneratedByIdempotents]
  apply le_antisymm le_top
  let S : Subalgebra K (Matrix (Fin 2) (Fin 2) R) :=
    Algebra.adjoin K {e : Matrix (Fin 2) (Fin 2) R | IsIdempotentElem e}
  have hE00 : matE (0 : Fin 2) 0 (1 : R) ∈ S :=
    Algebra.subset_adjoin E00_idem
  have hE01r : ∀ r : R, matE 0 1 r ∈ S := by
    intro r
    have h : matE 0 0 (1 : R) + matE 0 1 r ∈ S :=
      Algebra.subset_adjoin (E00_add_E01_idem (R := R) r)
    have hs := Subalgebra.sub_mem S h hE00
    simpa using hs
  have hE10r : ∀ r : R, matE 1 0 r ∈ S := by
    intro r
    have h : matE 0 0 (1 : R) + matE 1 0 r ∈ S :=
      Algebra.subset_adjoin (E00_add_E10_idem (R := R) r)
    have hs := Subalgebra.sub_mem S h hE00
    simpa using hs
  have hE01_one : matE (0 : Fin 2) 1 (1 : R) ∈ S := hE01r 1
  have hE10_one : matE (1 : Fin 2) 0 (1 : R) ∈ S := hE10r 1
  have hE11_one : matE (1 : Fin 2) 1 (1 : R) ∈ S := by
    have := mul_mem hE10_one hE01_one
    rw [matE_mul_matE] at this
    simpa using this
  have hE00r : ∀ r : R, matE 0 0 r ∈ S := by
    intro r
    have := mul_mem (hE01r r) hE10_one
    rw [matE_mul_matE] at this
    simpa using this
  have hE11r : ∀ r : R, matE 1 1 r ∈ S := by
    intro r
    have := mul_mem (hE10r r) hE01_one
    rw [matE_mul_matE] at this
    simpa using this
  intro M hM
  have hMmem : M ∈ S := by
    have hdecomp : M = ∑ i : Fin 2, ∑ j : Fin 2, matE i j (M i j) := by
      ext m n
      fin_cases m <;> fin_cases n <;>
        simp [matE_apply, Matrix.sum_apply, Finset.sum_apply, Fin.sum_univ_two]
    rw [hdecomp]
    refine S.sum_mem ?_
    intro i _
    refine S.sum_mem ?_
    intro j _
    fin_cases i <;> fin_cases j
    · exact hE00r _
    · exact hE01r _
    · exact hE10r _
    · exact hE11r _
  exact hMmem

/-- `M₂(R)` is zpd for every commutative `K`-algebra `R`. -/
theorem matrix2_isZPDAlgebra :
    IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) R) :=
  isZPD_of_generatedByIdempotents (K := K) (A := Matrix (Fin 2) (Fin 2) R)
    matrix2_generatedByIdempotents

end MatrixTwo

end Zpd.Models

namespace Zpd.Models

/-! ## The concrete eight-dimensional algebra `D₈ = M₂(F[ε]/(ε²))` -/

section DualMatrix

variable (K : Type*) [Field K]

/-- `D₈ = M₂(F[ε]/(ε²))`. -/
abbrev D8 : Type _ := Matrix (Fin 2) (Fin 2) (DualNumber K)

/-- `D₈` is zpd over every field. -/
theorem D8_isZPDAlgebra :
    IsZPDAlgebra (K := K) (A := D8 K) :=
  matrix2_isZPDAlgebra (K := K) (R := DualNumber K)

/-- The constant (`ε`-free) part of a matrix over the dual numbers. -/
noncomputable def d8Fst (X : D8 K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => TrivSqZeroExt.fst (X i j)

/-- The `ε`-part of a matrix over the dual numbers. -/
noncomputable def d8Snd (X : D8 K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => TrivSqZeroExt.snd (X i j)

@[simp] lemma d8Fst_apply (X : D8 K) (i j : Fin 2) :
    d8Fst K X i j = TrivSqZeroExt.fst (X i j) := rfl

@[simp] lemma d8Snd_apply (X : D8 K) (i j : Fin 2) :
    d8Snd K X i j = TrivSqZeroExt.snd (X i j) := rfl

lemma d8Fst_add (X Y : D8 K) : d8Fst K (X + Y) = d8Fst K X + d8Fst K Y := by
  ext i j; simp [d8Fst]

lemma d8Snd_add (X Y : D8 K) : d8Snd K (X + Y) = d8Snd K X + d8Snd K Y := by
  ext i j; simp [d8Snd]

lemma d8Fst_smul (c : K) (X : D8 K) : d8Fst K (c • X) = c • d8Fst K X := by
  ext i j; simp [d8Fst]

lemma d8Snd_smul (c : K) (X : D8 K) : d8Snd K (c • X) = c • d8Snd K X := by
  ext i j; simp [d8Snd]

lemma d8Fst_mul (X Y : D8 K) : d8Fst K (X * Y) = d8Fst K X * d8Fst K Y := by
  ext i j
  simp [d8Fst, Matrix.mul_apply, TrivSqZeroExt.fst_mul]

lemma d8Fst_zero : d8Fst K (0 : D8 K) = 0 := by
  ext i j; simp [d8Fst]

lemma d8Snd_zero : d8Snd K (0 : D8 K) = 0 := by
  ext i j; simp [d8Snd]

lemma d8Snd_mul (X Y : D8 K) :
    d8Snd K (X * Y) = d8Fst K X * d8Snd K Y + d8Snd K X * d8Fst K Y := by
  ext i j
  simp [d8Snd, Matrix.mul_apply, TrivSqZeroExt.snd_mul, mul_add, add_mul,
    Finset.sum_add_distrib]
  ring

/-- The separating bilinear form `Φ_D(X,Y) = tr(X₀ Y₁)` on `D₈`. -/
noncomputable def d8Form : D8 K →ₗ[K] D8 K →ₗ[K] K :=
  LinearMap.mk₂ K (fun X Y : D8 K => Matrix.trace (d8Fst K X * d8Snd K Y))
    (by intro X Y Z; simp [d8Fst_add, Matrix.add_mul, Matrix.trace_add])
    (by intro c X Y; simp [d8Fst_smul, Matrix.smul_mul, Matrix.trace_smul])
    (by intro X Y Z; simp [d8Snd_add, Matrix.mul_add, Matrix.trace_add])
    (by intro c X Y; simp [d8Snd_smul, Matrix.mul_smul, Matrix.trace_smul])

@[simp]
lemma d8Form_apply (X Y : D8 K) :
    d8Form K X Y = Matrix.trace (d8Fst K X * d8Snd K Y) := rfl

/-- Rank-one 2×2 matrix identity over an arbitrary field:
for `det A = 0`, `A Y A = tr(A Y) • A`. -/
lemma two_by_two_det_zero_mul_self_apply
    (A Y : Matrix (Fin 2) (Fin 2) K) (hdet : A.det = 0) :
    A * Y * A = (Matrix.trace (A * Y)) • A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] at hdet ⊢
  · linear_combination -Y 1 1 * hdet
  · linear_combination Y 0 1 * hdet
  · linear_combination Y 1 0 * hdet
  · linear_combination -Y 0 0 * hdet

/-- The key trace lemma behind the defect of `D₈`: if `A B = B A = 0` and
`A D + C B = 0`, then `tr(A D) = 0` over every field. -/
lemma trace_mul_eq_zero_of_zero_mul_relations
    (A B C D : Matrix (Fin 2) (Fin 2) K)
    (hAB : A * B = 0) (hBA : B * A = 0) (hAD : A * D + C * B = 0) :
    Matrix.trace (A * D) = 0 := by
  by_cases hA0 : A = 0
  · simp [hA0]
  by_cases hdet : A.det = 0
  · have hid := two_by_two_det_zero_mul_self_apply K A D hdet
    have hADA : A * D * A = 0 := by
      have h0 : (A * D + C * B) * A = 0 := by rw [hAD, zero_mul]
      simpa [Matrix.add_mul, Matrix.mul_assoc, hBA] using h0
    have hscalar : (Matrix.trace (A * D)) • A = 0 := by
      rw [← hid, hADA]
    obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra h
      push_neg at h
      apply hA0
      ext i j
      exact h i j
    have hentry := congr_fun (congr_fun hscalar i) j
    have hmul : Matrix.trace (A * D) * A i j = 0 := by
      simpa [Matrix.smul_apply, smul_eq_mul] using hentry
    have htr : Matrix.trace (A * D) = 0 := (mul_eq_zero.mp hmul).resolve_right hij
    exact htr
  · have hdet_ne : A.det ≠ 0 := hdet
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hlinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
    have hrinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
    have hB : B = 0 := by
      have h := congrArg (fun M => A⁻¹ * M) hAB
      rw [Matrix.mul_zero, ← Matrix.mul_assoc, hlinv, one_mul] at h
      exact h
    have hD : D = 0 := by
      have hAD' : A * D = 0 := by simpa [hB] using hAD
      have h := congrArg (fun M => A⁻¹ * M) hAD'
      rw [Matrix.mul_zero, ← Matrix.mul_assoc, hlinv, one_mul] at h
      exact h
    simp [hD]

/-- `Φ_D` vanishes on every two-sided zero-product pair of `D₈`. -/
lemma d8Form_eq_zero_of_twoSidedZero {X Y : D8 K}
    (hXY : X * Y = 0) (hYX : Y * X = 0) : d8Form K X Y = 0 := by
  have hXY_fst : d8Fst K X * d8Fst K Y = 0 := by
    rw [← d8Fst_mul, hXY]; exact d8Fst_zero K
  have hXY_snd : d8Fst K X * d8Snd K Y + d8Snd K X * d8Fst K Y = 0 := by
    rw [← d8Snd_mul, hXY]; exact d8Snd_zero K
  have hYX_fst : d8Fst K Y * d8Fst K X = 0 := by
    rw [← d8Fst_mul, hYX]; exact d8Fst_zero K
  have htr := trace_mul_eq_zero_of_zero_mul_relations K
    (d8Fst K X) (d8Fst K Y) (d8Snd K X) (d8Snd K Y)
    hXY_fst hYX_fst hXY_snd
  simpa [d8Form_apply] using htr

/-- `D₈` is *not* two-sided zpd over any field: the form `tr(X₀Y₁)` separates
the kernel tensor `E₁₁ ⊗ εE₁₁ - εE₁₁ ⊗ E₁₁` from two-sided zero products. -/
theorem D8_not_isTwoSidedZPDAlgebra :
    ¬ IsTwoSidedZPDAlgebra (K := K) (A := D8 K) := by
  intro h
  -- `E₁₁` and `εE₁₁` as matrices over the dual numbers.
  let E : Matrix (Fin 2) (Fin 2) K := matE 0 0 1
  let E1 : D8 K := matE 0 0 (1 : DualNumber K)
  let epsE : D8 K := matE 0 0 (DualNumber.eps : DualNumber K)
  have hzeroCond : ∀ X Y : D8 K, X * Y = 0 → Y * X = 0 → d8Form K X Y = 0 :=
    fun X Y hXY hYX => d8Form_eq_zero_of_twoSidedZero K hXY hYX
  obtain ⟨τ₁, τ₂, hτ⟩ := h (d8Form K) hzeroCond
  have hprod1 : E1 * epsE = epsE * E1 := by
    simp only [E1, epsE, matE_mul_matE]
    simp
  have hsame : τ₁ (E1 * epsE) + τ₂ (epsE * E1) =
      τ₁ (epsE * E1) + τ₂ (E1 * epsE) := by
    rw [hprod1]
  have h1 : d8Form K E1 epsE = 1 := by
    simp [d8Form_apply, d8Fst, d8Snd, E1, epsE, matE_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.trace, DualNumber]
  have h2 : d8Form K epsE E1 = 0 := by
    simp [d8Form_apply, d8Fst, d8Snd, E1, epsE, matE_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.trace, DualNumber]
  have hrep1 := hτ E1 epsE
  have hrep2 := hτ epsE E1
  rw [h1] at hrep1
  rw [h2] at hrep2
  have h10 : (1 : K) = 0 := by
    calc (1 : K) = τ₁ (E1 * epsE) + τ₂ (epsE * E1) := hrep1
      _ = τ₁ (epsE * E1) + τ₂ (E1 * epsE) := hsame
      _ = 0 := hrep2.symm
  exact one_ne_zero h10

end DualMatrix

section D8Witness

variable (K : Type*) [Field K]

/-- The linear functional on `D₈ ⊗ D₈` induced by `d8Form`. -/
noncomputable def d8TensorForm : D8 K ⊗[K] D8 K →ₗ[K] K :=
  TensorProduct.lift (d8Form K)

@[simp]
lemma d8TensorForm_tmul (X Y : D8 K) :
    d8TensorForm K (X ⊗ₜ[K] Y) = d8Form K X Y := rfl

/-- Explicit witness `t_D = E₁₁ ⊗ εE₁₁ - εE₁₁ ⊗ E₁₁`: it is killed by `T_A`
but is not in `W₀(A)`. -/
theorem D8_witness_ker_not_W0 :
    let E1 : D8 K := matE 0 0 (1 : DualNumber K)
    let epsE : D8 K := matE 0 0 (DualNumber.eps : DualNumber K)
    let tD := E1 ⊗ₜ[K] epsE - epsE ⊗ₜ[K] E1
    twoSidedMulMap (K := K) (A := D8 K) tD = 0 ∧
      tD ∉ Z2TwoSided (K := K) (A := D8 K) := by
  intro E1 epsE tD
  have hprod : E1 * epsE = epsE * E1 := by
    simp only [E1, epsE, matE_mul_matE]
    simp
  constructor
  · simp [tD, twoSidedMulMap_tmul, hprod]
  · intro ht
    have hkill : ∀ z ∈ Z2TwoSided (K := K) (A := D8 K), d8TensorForm K z = 0 := by
      intro z hz
      refine Submodule.span_induction ?hgen ?hzero ?hadd ?hsmul hz
      · rintro t ⟨x, y, hxy, hyx, rfl⟩
        simp [d8TensorForm, d8Form_eq_zero_of_twoSidedZero K hxy hyx]
      · simp
      · intro a b ha hb iha ihb
        simp [map_add, iha, ihb]
      · intro c a ha iha
        simp [map_smul, iha]
    have hzero := hkill tD ht
    have hval : d8TensorForm K tD = 1 := by
      have h1 : d8Form K E1 epsE = 1 := by
        simp [d8Form_apply, d8Fst, d8Snd, E1, epsE, matE_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.trace, DualNumber]
      have h2 : d8Form K epsE E1 = 0 := by
        simp [d8Form_apply, d8Fst, d8Snd, E1, epsE, matE_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.trace, DualNumber]
      simp [tD, d8TensorForm, h1, h2]
    rw [hval] at hzero
    exact one_ne_zero hzero

end D8Witness

end Zpd.Models
