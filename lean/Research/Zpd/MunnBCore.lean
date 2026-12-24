import Research.Zpd.MunnBilinear

open Research.Zpd

/-!
# Munn algebra core definitions and the row/column reduction (Block B)

For a field `F`, a unital associative `F`-algebra `B`, a natural number `n`
and a sandwich matrix `P : Matrix (Fin n) (Fin n) B`, this file defines:

* `munnBilin P`, the bilinear Munn multiplication `X * Y = X P Y` on
  `Mat B n = M_n(B)`;
* `FPBilin P`, the reduced bilinear sandwich map
  `F_P(x,y) = ∑_{j,k} x_j P_{j k} y_k` on `Vec B n = B^n`;
* row and column matrices `rowMatLin`, `colMatLin` and the entry identity
  `munn_entry`;
* the reduction theorem `isZPDBilin_munn_iff`:
  `IsZPDBilin (munnBilin P) ↔ IsZPDBilin (FPBilin P)`.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd
namespace MunnB

section MunnSetup

variable {F : Type*} [Field F]
variable {B : Type*} [Ring B] [Algebra F B]
variable {n : ℕ}

/-- The space of `n × n` matrices over `B`, the underlying type of the Munn
algebra `M(B,P)`. -/
abbrev Mat (B : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) B

/-- The row-vector space `B^n`, the argument space of the reduced sandwich
map `F_P`. -/
abbrev Vec (B : Type*) (n : ℕ) := Fin n → B

/-- The `i`-th row of a matrix `X`, as an element of `Vec B n`. -/
def row (X : Mat B n) (i : Fin n) : Vec B n := fun j => X i j

/-- The `l`-th column of a matrix `Y`, as an element of `Vec B n`. -/
def col (Y : Mat B n) (l : Fin n) : Vec B n := fun k => Y k l

/-- The matrix supported in row `i` with row equal to `x`. -/
def rowMat (i : Fin n) (x : Vec B n) : Mat B n :=
  fun a b => if a = i then x b else 0

/-- The matrix supported in column `l` with column equal to `y`. -/
def colMat (l : Fin n) (y : Vec B n) : Mat B n :=
  fun a b => if b = l then y a else 0

/-- `row_i` as an `F`-linear map `M_n(B) → B^n`. -/
def rowLin (i : Fin n) : Mat B n →ₗ[F] Vec B n where
  toFun X := row X i
  map_add' X Y := by
    funext j
    simp only [row, Matrix.add_apply, Pi.add_apply]
  map_smul' c X := by
    funext j
    simp only [row, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

/-- `col_l` as an `F`-linear map `M_n(B) → B^n`. -/
def colLin (l : Fin n) : Mat B n →ₗ[F] Vec B n where
  toFun Y := col Y l
  map_add' X Y := by
    funext j
    simp only [col, Matrix.add_apply, Pi.add_apply]
  map_smul' c X := by
    funext j
    simp only [col, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

/-- The matrix with row `i` equal to `x` and all other rows zero, as an
`F`-linear map `B^n → M_n(B)`. -/
def rowMatLin (i : Fin n) : Vec B n →ₗ[F] Mat B n where
  toFun x := rowMat i x
  map_add' x y := by
    ext a b
    by_cases ha : a = i <;>
      simp only [rowMat, Matrix.add_apply, Pi.add_apply, ha, ite_true, ite_false,
        add_zero, zero_add]
  map_smul' c x := by
    ext a b
    by_cases ha : a = i <;>
      simp only [rowMat, Matrix.smul_apply, Pi.smul_apply, ha, ite_true, ite_false,
        smul_zero, RingHom.id_apply]

/-- The matrix with column `l` equal to `y` and all other columns zero, as an
`F`-linear map `B^n → M_n(B)`. -/
def colMatLin (l : Fin n) : Vec B n →ₗ[F] Mat B n where
  toFun y := colMat l y
  map_add' x y := by
    ext a b
    by_cases hb : b = l <;>
      simp only [colMat, Matrix.add_apply, Pi.add_apply, hb, ite_true, ite_false,
        add_zero, zero_add]
  map_smul' c x := by
    ext a b
    by_cases hb : b = l <;>
      simp only [colMat, Matrix.smul_apply, Pi.smul_apply, hb, ite_true, ite_false,
        smul_zero, RingHom.id_apply]

/-- The Munn multiplication `X ↦ Y ↦ X P Y` on `M_n(B)` as an `F`-bilinear
map. -/
def munnBilin (P : Mat B n) : Mat B n →ₗ[F] Mat B n →ₗ[F] Mat B n :=
  LinearMap.mk₂ F (fun X Y => X * P * Y)
    (fun X₁ X₂ Y => by
      simp only [Matrix.add_mul])
    (fun c X Y => by
      simp only [Matrix.smul_mul, RingHom.id_apply])
    (fun X Y₁ Y₂ => by
      simp only [Matrix.mul_add])
    (fun c X Y => by
      simp only [Matrix.mul_smul, RingHom.id_apply])

/-- The reduced sandwich map `F_P(x,y) = ∑_{j,k} x_j P_{j k} y_k` as an
`F`-bilinear map `B^n × B^n → B`. -/
def FPBilin (P : Mat B n) : Vec B n →ₗ[F] Vec B n →ₗ[F] B :=
  LinearMap.mk₂ F (fun x y => ∑ j : Fin n, ∑ k : Fin n, x j * P j k * y k)
    (fun x₁ x₂ y => by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, Algebra.smul_mul_assoc, Finset.smul_sum])
    (fun x y₁ y₂ => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, Algebra.mul_smul_comm, Finset.smul_sum])

/-- Evaluation of a matrix entry as an `F`-linear map. -/
def entryLin (i l : Fin n) : Mat B n →ₗ[F] B where
  toFun Z := Z i l
  map_add' Z W := by simp only [Matrix.add_apply]
  map_smul' c Z := by simp only [Matrix.smul_apply, RingHom.id_apply]

/-- `entryLin` evaluates the `(i,l)`-entry. -/
@[simp]
lemma entryLin_apply (i l : Fin n) (Z : Mat B n) : entryLin (F := F) i l Z = Z i l := rfl

/-- The Munn multiplication evaluated on matrices. -/
@[simp]
lemma munnBilin_apply (P X Y : Mat B n) :
    munnBilin (F := F) P X Y = X * P * Y := rfl

/-- The reduced sandwich map evaluated on vectors. -/
@[simp]
lemma FPBilin_apply (P : Mat B n) (x y : Vec B n) :
    FPBilin (F := F) P x y = ∑ j : Fin n, ∑ k : Fin n, x j * P j k * y k := rfl

/-- `FPBilin P` is additive in the first argument. -/
@[simp]
lemma FPBilin_add_left (P : Mat B n) (x₁ x₂ y : Vec B n) :
    FPBilin (F := F) P (x₁ + x₂) y = FPBilin (F := F) P x₁ y + FPBilin (F := F) P x₂ y := by
  simpa only [LinearMap.add_apply] using
    congrArg (fun L : Vec B n →ₗ[F] B => L y) ((FPBilin (F := F) P).map_add x₁ x₂)

/-- `FPBilin P` is additive in the second argument. -/
@[simp]
lemma FPBilin_add_right (P : Mat B n) (x y₁ y₂ : Vec B n) :
    FPBilin (F := F) P x (y₁ + y₂) = FPBilin (F := F) P x y₁ + FPBilin (F := F) P x y₂ :=
  map_add (FPBilin (F := F) P x) y₁ y₂

/-- `FPBilin P` is homogeneous in the first argument. -/
@[simp]
lemma FPBilin_smul_left (P : Mat B n) (c : F) (x y : Vec B n) :
    FPBilin (F := F) P (c • x) y = c • FPBilin (F := F) P x y := by
  simpa only [LinearMap.smul_apply] using
    congrArg (fun L : Vec B n →ₗ[F] B => L y) ((FPBilin (F := F) P).map_smul c x)

/-- `FPBilin P` is homogeneous in the second argument. -/
@[simp]
lemma FPBilin_smul_right (P : Mat B n) (c : F) (x y : Vec B n) :
    FPBilin (F := F) P x (c • y) = c • FPBilin (F := F) P x y :=
  map_smul (FPBilin (F := F) P x) c y

/-- `FPBilin P 0 y = 0`. -/
@[simp]
lemma FPBilin_zero_left (P : Mat B n) (y : Vec B n) : FPBilin (F := F) P 0 y = 0 := by
  have h : (0 : Vec B n) = (0 : F) • (0 : Vec B n) := (zero_smul F (0 : Vec B n)).symm
  rw [h, FPBilin_smul_left]
  simp only [smul_zero, map_zero, LinearMap.zero_apply]

/-- `FPBilin P x 0 = 0`. -/
@[simp]
lemma FPBilin_zero_right (P : Mat B n) (x : Vec B n) : FPBilin (F := F) P x 0 = 0 := by
  have h : (0 : Vec B n) = (0 : F) • (0 : Vec B n) := (zero_smul F (0 : Vec B n)).symm
  rw [h, FPBilin_smul_right]
  simp only [zero_smul]

/-- The row of the Munn product `X P Y` is computed by `F_P` from the row of
`X` and the column of `Y`. -/
lemma munn_entry (P X Y : Mat B n) (i l : Fin n) :
    (munnBilin (F := F) P X Y) i l = FPBilin (F := F) P (row X i) (col Y l) := by
  simp only [munnBilin_apply, FPBilin_apply, row, col, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Multiplying `rowMat i x` and `colMat l y` produces a scalar multiple of
the matrix unit `E_{i l}`. -/
lemma munn_rowMat_colMat (P : Mat B n) (i l : Fin n) (x y : Vec B n) :
    munnBilin (F := F) P (rowMat i x) (colMat l y) =
      FPBilin (F := F) P x y • Matrix.single i l (1 : B) := by
  ext a b
  rw [munn_entry]
  have hrow : row (rowMat i x) a = if a = i then x else 0 := by
    funext j
    simp only [row, rowMat]
    split_ifs <;> rfl
  have hcol : col (colMat l y) b = if b = l then y else 0 := by
    funext k
    simp only [col, colMat]
    split_ifs <;> rfl
  rw [hrow, hcol]
  by_cases ha : a = i <;> by_cases hb : b = l
  · -- diagonal active entry
    rw [ha, hb]
    simp only [ite_true, Matrix.smul_apply, Matrix.single_apply_same,
      smul_eq_mul, mul_one]
  · -- row active, column inactive
    rw [ha]
    have hlb : ¬ l = b := Ne.symm hb
    simp only [hb, ite_false, FPBilin_zero_right, smul_zero, Matrix.smul_apply,
      Matrix.single_apply, true_and, hlb, ite_false, mul_zero]
  · -- row inactive, column active
    rw [hb]
    have hia : ¬ i = a := Ne.symm ha
    simp only [ha, ite_false, FPBilin_zero_left, smul_zero, Matrix.smul_apply,
      Matrix.single_apply, and_true, hia, ite_false, mul_zero]
  · -- both inactive
    have hnot : ¬ (i = a ∧ l = b) := fun h => ha h.1.symm
    simp only [ha, hb, ite_false, FPBilin_zero_left, smul_zero, Matrix.smul_apply,
      Matrix.single_apply, hnot, ite_false, mul_zero]

/-- Decomposition of a matrix into its rows. -/
lemma sum_rowMat (X : Mat B n) : ∑ i : Fin n, rowMat i (row X i) = X := by
  ext a b
  simp only [Matrix.sum_apply, rowMat, row]
  rw [Finset.sum_eq_single a]
  · simp only [eq_self_iff_true, ite_true]
  · intro i _ hi
    rw [ite_eq_right (Ne.symm hi)]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Decomposition of a matrix into its columns. -/
lemma sum_colMat (Y : Mat B n) : ∑ l : Fin n, colMat l (col Y l) = Y := by
  ext a b
  simp only [Matrix.sum_apply, colMat, col]
  rw [Finset.sum_eq_single b]
  · simp only [eq_self_iff_true, ite_true]
  · intro l _ hl
    rw [ite_eq_right (Ne.symm hl)]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

/-- The row map recovers the original vector on `rowMat`. -/
lemma row_rowMat (i : Fin n) (x : Vec B n) : row (rowMat i x) i = x := by
  funext j
  simp only [row, rowMat, ite_true]

/-- The column map recovers the original vector on `colMat`. -/
lemma col_colMat (l : Fin n) (y : Vec B n) : col (colMat l y) l = y := by
  funext k
  simp only [col, colMat, ite_true]

/-- The Munn product is associative. -/
lemma munnBilin_assoc (P : Mat B n) (X Y Z : Mat B n) :
    munnBilin (F := F) P (munnBilin (F := F) P X Y) Z =
      munnBilin (F := F) P X (munnBilin (F := F) P Y Z) := by
  simp only [munnBilin_apply, Matrix.mul_assoc]

/-! ### The row/column reduction -/

/-- If `M(B,P)` is zero product determined in bilinear-form form, then so is
its reduced sandwich map `F_P`. -/
theorem isZPDBilin_FP_of_munn (P : Mat B n) (i₀ : Fin n)
    (h : IsZPDBilin (munnBilin (F := F) P)) : IsZPDBilin (FPBilin (F := F) P) := by
  intro ψ hψ
  -- Lift `ψ` to `φ(X,Y) = ψ(row_{i₀} X, col_{i₀} Y)`.
  let φ : Mat B n →ₗ[F] Mat B n →ₗ[F] F :=
    bilinComp ψ (rowLin (F := F) i₀) (colLin (F := F) i₀)
  have hφzero : ∀ X Y : Mat B n, munnBilin (F := F) P X Y = 0 → φ X Y = 0 := by
    intro X Y hXY
    have hentry : (munnBilin (F := F) P X Y) i₀ i₀ = 0 := by
      rw [hXY]
      simp only [Matrix.zero_apply]
    have hFP : FPBilin (F := F) P (row X i₀) (col Y i₀) = 0 := by
      rwa [← munn_entry P X Y i₀ i₀]
    change ψ (row X i₀) (col Y i₀) = 0
    exact hψ _ _ hFP
  obtain ⟨τ, hτ⟩ := h φ hφzero
  -- Compose `τ` with multiplication by the matrix unit `E_{i₀ i₀}`.
  let unitLin : B →ₗ[F] Mat B n := Matrix.singleLinearMap F i₀ i₀
  refine ⟨τ.comp unitLin, ?_⟩
  intro x y
  have h1 : ψ x y = φ (rowMat i₀ x) (colMat i₀ y) := by
    change ψ x y = ψ (row (rowMat i₀ x) i₀) (col (colMat i₀ y) i₀)
    rw [row_rowMat, col_colMat]
  have h2 : φ (rowMat i₀ x) (colMat i₀ y) =
      τ (munnBilin (F := F) P (rowMat i₀ x) (colMat i₀ y)) := hτ _ _
  have h3 : munnBilin (F := F) P (rowMat i₀ x) (colMat i₀ y) =
      FPBilin (F := F) P x y • Matrix.single i₀ i₀ (1 : B) :=
    munn_rowMat_colMat P i₀ i₀ x y
  have h4 : (τ.comp unitLin) (FPBilin (F := F) P x y) =
      τ (FPBilin (F := F) P x y • Matrix.single i₀ i₀ (1 : B)) := by
    simp only [LinearMap.comp_apply, unitLin, Matrix.singleLinearMap_apply,
      Matrix.smul_single, smul_eq_mul, mul_one]
  calc ψ x y = φ (rowMat i₀ x) (colMat i₀ y) := h1
    _ = τ (munnBilin (F := F) P (rowMat i₀ x) (colMat i₀ y)) := h2
    _ = τ (FPBilin (F := F) P x y • Matrix.single i₀ i₀ (1 : B)) := by rw [h3]
    _ = (τ.comp unitLin) (FPBilin (F := F) P x y) := h4.symm

/-- If the reduced sandwich map `F_P` is zero product determined, then so is
the Munn algebra `M(B,P)`. -/
theorem isZPDBilin_munn_of_FP (P : Mat B n)
    (h : IsZPDBilin (FPBilin (F := F) P)) : IsZPDBilin (munnBilin (F := F) P) := by
  intro φ hφ
  -- For every matrix entry `(i,l)`, the form
  -- `ψ_{i,l}(x,y) = φ(rowMat i x, colMat l y)` descends through `F_P`.
  have hfac : ∀ i l : Fin n, ∃ τ : B →ₗ[F] F,
      ∀ x y : Vec B n,
        φ (rowMat i x) (colMat l y) = τ (FPBilin (F := F) P x y) := by
    intro i l
    let ψ : Vec B n →ₗ[F] Vec B n →ₗ[F] F :=
      bilinComp φ (rowMatLin i) (colMatLin l)
    have hψzero : ∀ x y : Vec B n, FPBilin (F := F) P x y = 0 → ψ x y = 0 := by
      intro x y hxy
      have hzero : munnBilin (F := F) P (rowMat i x) (colMat l y) = 0 := by
        rw [munn_rowMat_colMat P i l x y, hxy, zero_smul]
      have := hφ _ _ hzero
      simpa only [ψ, bilinComp_apply, rowMatLin, colMatLin,
        LinearMap.coe_mk, AddHom.coe_mk] using this
    obtain ⟨τ, hτ⟩ := h ψ hψzero
    refine ⟨τ, ?_⟩
    intro x y
    simpa only [ψ, bilinComp_apply, rowMatLin, colMatLin,
      LinearMap.coe_mk, AddHom.coe_mk] using hτ x y
  choose τ hτ using hfac
  -- Assemble the linear functional `τ(Z) = ∑_{i,l} τ_{i,l}(Z_{i l})`.
  let τall : Mat B n →ₗ[F] F :=
    ∑ i : Fin n, ∑ l : Fin n, (τ i l).comp (entryLin i l)
  have hτall : ∀ Z : Mat B n, τall Z = ∑ i : Fin n, ∑ l : Fin n, τ i l (Z i l) := by
    intro Z
    simp only [τall, LinearMap.sum_apply, LinearMap.comp_apply, entryLin_apply]
  refine ⟨τall, ?_⟩
  intro X Y
  -- Expand `φ` over the row and column decompositions.
  have hdecomp : φ X Y =
      ∑ i : Fin n, ∑ l : Fin n, φ (rowMat i (row X i)) (colMat l (col Y l)) := by
    conv_lhs => rw [← sum_rowMat X, ← sum_colMat Y]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  rw [hdecomp, hτall]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [hτ i l, munn_entry]

/-- The row/column reduction of the paper (Theorem `thm:reduction` in
bilinear-form form): `M(B,P)` is zero product determined exactly when the
reduced sandwich map `F_P` is. -/
theorem isZPDBilin_munn_iff (P : Mat B n) (hn : 0 < n) :
    IsZPDBilin (munnBilin (F := F) P) ↔ IsZPDBilin (FPBilin (F := F) P) :=
  ⟨isZPDBilin_FP_of_munn (F := F) P ⟨0, hn⟩, isZPDBilin_munn_of_FP (F := F) P⟩

end MunnSetup

end MunnB
end Zpd
