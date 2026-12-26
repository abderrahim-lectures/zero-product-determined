import Research.Zpd.BalancedTensorRing

/-!
# Paper wrapper examples: `zpd-balanced-tensor-ring.tex`

This module formalizes Example `ex:matrix-fail` of
*Noncommutative Rings Satisfying the Balanced Tensor Identity*: the three
explicit failures of the ℤ-balanced tensor identity
`ab ⊗_ℤ c = a ⊗_ℤ bc` for `T₃(𝔽₂)`, `M₂(𝔽₂)` and `𝔽₂ × 𝔽₂`.

Nonvanishing of the displayed pure tensors is proved in `R ⊗[ℤ] R` itself
(not merely after changing scalars to `𝔽₂`) by exhibiting an explicit
ℤ-bilinear pairing through which the tensor is checked.  The pairing is
obtained from two additive coordinate functionals `f, g : R →+ ZMod 2` and
lifted to the ℤ-tensor by `BalancedTensorRing.liftBiadd`.
-/

open scoped TensorProduct

namespace Zpd
namespace PaperBalancedTensorRing

open Zpd.BalancedTensorRing

/-! ## Pure-tensor nonvanishing via ℤ-bilinear pairings -/

/-- The biadditive pairing `(x, y) ↦ f x * g y` as a curried additive hom. -/
def mulPair {R : Type*} [NonUnitalRing R]
    (f g : R →+ ZMod 2) : R →+ R →+ ZMod 2 where
  toFun x :=
    { toFun := fun y => f x * g y
      map_zero' := by rw [map_zero, mul_zero]
      map_add' := by intro y₁ y₂; rw [map_add, mul_add] }
  map_zero' := by
    ext y
    change f 0 * g y = 0
    rw [map_zero, zero_mul]
  map_add' := by
    intro x₁ x₂
    ext y
    simp [add_mul]

/-- If a biadditive pairing is nonzero on `(x, y)`, then `x ⊗_ℤ y ≠ 0`. -/
lemma tmul_ne_zero_of_biadd {R M : Type*} [NonUnitalRing R] [AddCommGroup M]
    (φ : R →+ R →+ M) {x y : R} (h : φ x y ≠ 0) :
    x ⊗ₜ[ℤ] y ≠ 0 := by
  intro hzero
  have h' := congrArg (BalancedTensorRing.liftBiadd (R := R) φ) hzero
  simp only [map_zero] at h'
  have heval : BalancedTensorRing.liftBiadd (R := R) φ (x ⊗ₜ[ℤ] y) = φ x y :=
    BalancedTensorRing.liftBiadd_tmul φ x y
  rw [heval] at h'
  exact h h'

/-- Nonzero pure ℤ-tensor from two additive functionals with nonzero product. -/
lemma tmul_ne_zero_of_pairing {R : Type*} [NonUnitalRing R]
    (f g : R →+ ZMod 2) {x y : R} (h : f x * g y ≠ 0) :
    x ⊗ₜ[ℤ] y ≠ 0 :=
  tmul_ne_zero_of_biadd (mulPair f g) h

/-- The `(i, j)` matrix entry as an additive hom into `ZMod 2`. -/
def matrixEntryHom {n : Type*} (i j : n) :
    Matrix n n (ZMod 2) →+ ZMod 2 where
  toFun A := A i j
  map_zero' := rfl
  map_add' := by intro A B; rfl

@[simp] lemma matrixEntryHom_apply {n : Type*} (i j : n)
    (A : Matrix n n (ZMod 2)) :
    matrixEntryHom i j A = A i j := rfl

/-! ## The field `𝔽₂` and `M₂(𝔽₂)` -/

/-- The two-element field, represented by `ZMod 2`. -/
abbrev F2 := ZMod 2

/-- `M₂(𝔽₂)`. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) F2

/-- The `(i, j)` matrix unit of `M₂(𝔽₂)`. -/
def mat2Unit (i j : Fin 2) : Mat2 :=
  fun k l => if k = i ∧ l = j then 1 else 0

lemma mat2Unit_mul_E01_E11 : mat2Unit 0 1 * mat2Unit 1 1 = mat2Unit 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, mat2Unit]

lemma mat2Unit_mul_E11_E00 : mat2Unit 1 1 * mat2Unit 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, mat2Unit]

/-- `E₁₂ ⊗_ℤ E₁₁ ≠ 0` in `M₂(𝔽₂) ⊗_ℤ M₂(𝔽₂)`. -/
lemma mat2Unit_0_1_tmul_0_0_ne_zero :
    mat2Unit 0 1 ⊗ₜ[ℤ] mat2Unit 0 0 ≠ 0 := by
  have hx : (matrixEntryHom (n := Fin 2) 0 1) (mat2Unit 0 1) = 1 := by
    change mat2Unit 0 1 0 1 = 1
    simp [mat2Unit]
  have hy : (matrixEntryHom (n := Fin 2) 0 0) (mat2Unit 0 0) = 1 := by
    change mat2Unit 0 0 0 0 = 1
    simp [mat2Unit]
  refine tmul_ne_zero_of_pairing (matrixEntryHom (n := Fin 2) 0 1)
    (matrixEntryHom (n := Fin 2) 0 0) ?_
  rw [hx, hy]
  norm_num -- explicit-proof-exempt: finite arithmetic in ZMod 2

/-- Example `ex:matrix-fail` (middle clause): `M₂(𝔽₂)` fails the
ℤ-balanced tensor identity with `a = E₁₂`, `b = E₂₂`, `c = E₁₁`.
Indeed `ab = E₁₂`, `bc = 0`, and `E₁₂ ⊗_ℤ E₁₁ ≠ 0`. -/
theorem matrix_fail_M2 :
    ¬ (∀ a b c : Mat2, (a * b) ⊗ₜ[ℤ] c = a ⊗ₜ[ℤ] (b * c)) := by
  intro hbal
  have h := hbal (mat2Unit 0 1) (mat2Unit 1 1) (mat2Unit 0 0)
  rw [mat2Unit_mul_E01_E11, mat2Unit_mul_E11_E00, TensorProduct.tmul_zero] at h
  have hx : (matrixEntryHom (n := Fin 2) 0 1) (mat2Unit 0 1) = 1 := by
    change mat2Unit 0 1 0 1 = 1
    simp [mat2Unit]
  have hy : (matrixEntryHom (n := Fin 2) 0 0) (mat2Unit 0 0) = 1 := by
    change mat2Unit 0 0 0 0 = 1
    simp [mat2Unit]
  refine tmul_ne_zero_of_pairing (matrixEntryHom (n := Fin 2) 0 1)
    (matrixEntryHom (n := Fin 2) 0 0) ?_ h
  rw [hx, hy]
  norm_num -- explicit-proof-exempt: finite arithmetic in ZMod 2

/-! ## The strictly upper triangular algebra `T₃(𝔽₂)` -/

/-- `M₃(𝔽₂)`. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) F2

/-- The strictly upper triangular `3 × 3` matrix algebra over `𝔽₂`. -/
abbrev T3 : NonUnitalSubring Mat3 where
  carrier := {A | A.IsStrictlyUpperTriangular}
  add_mem' := by
    intro A B hA hB
    exact Matrix.StrictBlockTriangular.add hA hB
  zero_mem' := Matrix.StrictBlockTriangular.zero
  mul_mem' := by
    intro A B hA hB
    exact Matrix.StrictBlockTriangular.mul hA hB
  neg_mem' := by
    intro A hA
    exact Matrix.StrictBlockTriangular.neg hA

/-- Raw `(i, j)` matrix unit in `M₃(𝔽₂)`. -/
def mat3Raw (i j : Fin 3) : Mat3 :=
  fun k l => if k = i ∧ l = j then 1 else 0

lemma mat3Raw_strict_upper {i j : Fin 3} (hij : i < j) :
    (mat3Raw i j).IsStrictlyUpperTriangular := by
  intro k l hkl
  have hne : ¬ (k = i ∧ l = j) := by
    rintro ⟨rfl, rfl⟩
    exact (not_lt_of_ge hkl) hij
  simp [mat3Raw, hne]

/-- The matrix unit `E_{ij}` as an element of `T₃(𝔽₂)`. -/
def t3Unit (i j : Fin 3) (h : i < j) : T3 :=
  ⟨mat3Raw i j, mat3Raw_strict_upper h⟩

def T3_01 : T3 := t3Unit 0 1 (by norm_num)
def T3_12 : T3 := t3Unit 1 2 (by norm_num)
def T3_02 : T3 := t3Unit 0 2 (by norm_num)

/-- The `(i, j)` matrix entry as an additive hom on `T₃(𝔽₂)`. -/
def t3EntryHom (i j : Fin 3) : T3 →+ ZMod 2 where
  toFun A := (A : Mat3) i j
  map_zero' := rfl
  map_add' := by intro A B; rfl

lemma T3_01_mul_12 : T3_01 * T3_12 = T3_02 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T3_01, T3_12, T3_02, t3Unit, Matrix.mul_apply, mat3Raw]

lemma T3_12_mul_01 : T3_12 * T3_01 = 0 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T3_01, T3_12, t3Unit, Matrix.mul_apply, mat3Raw]

/-- `E₁₃ ⊗_ℤ E₁₂ ≠ 0` in `T₃(𝔽₂) ⊗_ℤ T₃(𝔽₂)`. -/
lemma T3_02_tmul_T3_01_ne_zero :
    T3_02 ⊗ₜ[ℤ] T3_01 ≠ 0 := by
  have hx : (t3EntryHom 0 2) T3_02 = 1 := by
    change (T3_02 : Mat3) 0 2 = 1
    simp [T3_02, t3Unit, mat3Raw]
  have hy : (t3EntryHom 0 1) T3_01 = 1 := by
    change (T3_01 : Mat3) 0 1 = 1
    simp [T3_01, t3Unit, mat3Raw]
  refine tmul_ne_zero_of_pairing (t3EntryHom 0 2) (t3EntryHom 0 1) ?_
  rw [hx, hy]
  norm_num -- explicit-proof-exempt: finite arithmetic in ZMod 2

/-- Example `ex:matrix-fail` (first clause): `T₃(𝔽₂)` fails the
ℤ-balanced tensor identity with `a = E₁₂`, `b = E₂₃`, `c = E₁₂`.
Indeed `ab = E₁₃`, `bc = 0`, and `E₁₃ ⊗_ℤ E₁₂ ≠ 0`. -/
theorem matrix_fail_T3 :
    ¬ (∀ a b c : T3, (a * b) ⊗ₜ[ℤ] c = a ⊗ₜ[ℤ] (b * c)) := by
  intro hbal
  have h := hbal T3_01 T3_12 T3_01
  rw [T3_01_mul_12, T3_12_mul_01, TensorProduct.tmul_zero] at h
  have hx : (t3EntryHom 0 2) T3_02 = 1 := by
    change (T3_02 : Mat3) 0 2 = 1
    simp [T3_02, t3Unit, mat3Raw]
  have hy : (t3EntryHom 0 1) T3_01 = 1 := by
    change (T3_01 : Mat3) 0 1 = 1
    simp [T3_01, t3Unit, mat3Raw]
  refine tmul_ne_zero_of_pairing (t3EntryHom 0 2) (t3EntryHom 0 1) ?_ h
  rw [hx, hy]
  norm_num -- explicit-proof-exempt: finite arithmetic in ZMod 2

/-! ## The commutative field algebra `𝔽₂ × 𝔽₂` -/

/-- The product ring `𝔽₂ × 𝔽₂`. -/
abbrev ProdF2 := F2 × F2

def prodFst : ProdF2 →+ F2 where
  toFun x := x.1
  map_zero' := rfl
  map_add' := by intro x y; rfl

def prodSnd : ProdF2 →+ F2 where
  toFun x := x.2
  map_zero' := rfl
  map_add' := by intro x y; rfl

/-- `(1,0) ⊗_ℤ (0,1) ≠ 0` in `(𝔽₂ × 𝔽₂) ⊗_ℤ (𝔽₂ × 𝔽₂)`. -/
lemma prodF2_oneZero_tmul_zeroOne_ne_zero :
    ((1, 0) : ProdF2) ⊗ₜ[ℤ] ((0, 1) : ProdF2) ≠ 0 := by
  refine tmul_ne_zero_of_pairing prodFst prodSnd ?_
  simp [prodFst, prodSnd]

/-- Example `ex:matrix-fail` (third clause): the commutative algebra
`𝔽₂ × 𝔽₂` fails (1.1) with `a = b = (1, 0)`, `c = (0, 1)`:
`ab ⊗ c = (1, 0) ⊗ (0, 1) ≠ 0` while `a ⊗ bc = 0`. -/
theorem matrix_fail_F2xF2 :
    ¬ (∀ a b c : ProdF2, (a * b) ⊗ₜ[ℤ] c = a ⊗ₜ[ℤ] (b * c)) := by
  intro hbal
  have h := hbal ((1, 0) : ProdF2) ((1, 0) : ProdF2) ((0, 1) : ProdF2)
  have hbc : ((1, 0) : ProdF2) * ((0, 1) : ProdF2) = 0 := by
    ext <;> simp
  have hab : ((1, 0) : ProdF2) * ((1, 0) : ProdF2) = (1, 0) := by
    ext <;> simp
  rw [hab, hbc, TensorProduct.tmul_zero] at h
  refine tmul_ne_zero_of_pairing prodFst prodSnd ?_ h
  simp [prodFst, prodSnd]

/-! ## Paper-facing names for the three failures -/

/-- Example `ex:matrix-fail`, clause (a): `T₃(𝔽₂)` fails (1.1). -/
theorem paper_ex_matrix_fail_t3 : ¬ BalancedTensorIdentity T3 :=
  matrix_fail_T3

/-- Example `ex:matrix-fail`, clause (b): `M₂(𝔽₂)` fails (1.1). -/
theorem paper_ex_matrix_fail_m2 : ¬ BalancedTensorIdentity Mat2 :=
  matrix_fail_M2

/-- Example `ex:matrix-fail`, clause (c): `𝔽₂ × 𝔽₂` fails (1.1). -/
theorem paper_ex_matrix_fail_prod : ¬ BalancedTensorIdentity ProdF2 :=
  matrix_fail_F2xF2

/-- Example `ex:matrix-fail`: all three failures of (1.1). -/
theorem paper_ex_matrix_fail :
    (¬ BalancedTensorIdentity T3) ∧
      (¬ BalancedTensorIdentity Mat2) ∧
      (¬ BalancedTensorIdentity ProdF2) :=
  ⟨paper_ex_matrix_fail_t3, paper_ex_matrix_fail_m2, paper_ex_matrix_fail_prod⟩

end PaperBalancedTensorRing
end Zpd
