import Research.Zpd.MunnBStructural

open Research.Zpd

/-!
# Single-entry sandwich matrices (`thm:single-entry`, Block B)

For `P = p E_{j₀ k₀}` we reduce the Munn criterion to the single bilinear
map `m_p(a,b) = a p b`.  For `p = 1_B` (a matrix unit) this gives the
equivalence of zpd/zpb for `M(B, E_{j₀ k₀})` and for `B`.
-/

open scoped TensorProduct
open LinearMap
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd
namespace MunnB

section SingleEntry

variable {F : Type*} [Field F]
variable {B : Type*} [Ring B] [Algebra F B]
variable {n : ℕ}

/-- The single-entry bilinear map `m_p(a,b) = a p b`. -/
def singleEntryBilin (p : B) : B →ₗ[F] B →ₗ[F] B :=
  LinearMap.mk₂ F (fun a b => a * p * b)
    (fun a₁ a₂ b => by simp only [add_mul])
    (fun c a b => by simp only [Algebra.smul_mul_assoc])
    (fun a b₁ b₂ => by simp only [mul_add])
    (fun c a b => by simp only [Algebra.mul_smul_comm])

/-- Evaluation of `singleEntryBilin`. -/
@[simp]
lemma singleEntryBilin_apply (p a b : B) :
    singleEntryBilin (F := F) p a b = a * p * b := rfl

/-- Evaluation at a coordinate as a linear map. -/
def evalCoord (j : Fin n) : (Fin n → B) →ₗ[F] B where
  toFun x := x j
  map_add' x y := by simp only [Pi.add_apply]
  map_smul' c x := by simp only [Pi.smul_apply, RingHom.id_apply]

/-- The coordinate vector with value `a` at coordinate `j`. -/
def singleVec (j : Fin n) : B →ₗ[F] (Fin n → B) where
  toFun a := fun i => if i = j then a else 0
  map_add' a b := by
    funext i
    by_cases hi : i = j <;>
      simp only [Pi.add_apply, hi, ite_true, ite_false, add_zero, zero_add]
  map_smul' c a := by
    funext i
    by_cases hi : i = j <;>
      simp only [Pi.smul_apply, hi, ite_true, ite_false, smul_zero,
        RingHom.id_apply]

/-- `singleVec` is a section of `evalCoord`. -/
lemma evalCoord_singleVec (j : Fin n) (a : B) :
    evalCoord (F := F) j (singleVec (F := F) j a) = a := by
  simp only [evalCoord, singleVec, LinearMap.coe_mk, AddHom.coe_mk, ite_true]

/-- The reduced sandwich map of a single-entry matrix is the single-entry
bilinear map `m_p`. -/
lemma FPBilin_singleEntry (j0 k0 : Fin n) (p : B) (x y : Fin n → B) :
    FPBilin (F := F) (B := B) (Matrix.single j0 k0 p) x y =
      singleEntryBilin (F := F) p (x j0) (y k0) := by
  rw [FPBilin_apply, singleEntryBilin_apply]
  -- Evaluate the inner sum over the second index.
  have hinner : ∀ j : Fin n,
      (∑ k : Fin n, x j * Matrix.single j0 k0 p j k * y k) =
        if j = j0 then x j * p * y k0 else 0 := by
    intro j
    by_cases hj : j = j0
    · rw [ite_eq_left hj]
      rw [Finset.sum_eq_single k0]
      · rw [Matrix.single_apply, ite_eq_left ⟨hj.symm, rfl⟩]
      · intro k _ hk0
        have hne : ¬ (j0 = j ∧ k0 = k) := fun h => hk0 h.2.symm
        rw [Matrix.single_apply, ite_eq_right hne, mul_zero, zero_mul]
      · intro hk
        exact absurd (Finset.mem_univ k0) hk
    · rw [ite_eq_right hj]
      apply Finset.sum_eq_zero
      intro k _
      have hne : ¬ (j0 = j ∧ k0 = k) := fun h => hj h.1.symm
      rw [Matrix.single_apply, ite_eq_right hne, mul_zero, zero_mul]
  simp only [hinner]
  rw [Finset.sum_eq_single j0]
  · simp only [ite_true]
  · intro j _ hj
    simp only [hj, ite_false]
  · intro hj
    exact absurd (Finset.mem_univ j0) hj

/-- The reduced criterion for a single-entry sandwich matrix. -/
lemma isZPDBilin_FPBilin_singleEntry (j0 k0 : Fin n) (p : B) :
    IsZPDBilin (FPBilin (F := F) (B := B) (Matrix.single j0 k0 p)) ↔
      IsZPDBilin (singleEntryBilin (F := F) p) := by
  refine isZPDBilin_comp_of_sections
    (V := Fin n → B) (X := B) (C := B)
    (evalCoord (F := F) j0) (evalCoord (F := F) k0)
    (singleVec (F := F) j0) (singleVec (F := F) k0)
    (fun a => evalCoord_singleVec j0 a) (fun a => evalCoord_singleVec k0 a)
    (FPBilin (F := F) (B := B) (Matrix.single j0 k0 p))
    (singleEntryBilin (F := F) p) ?_
  intro x y
  exact FPBilin_singleEntry j0 k0 p x y

/-- `thm:single-entry`, first part: for `P = p E_{j₀ k₀}`,
`M(B,P)` is zero product determined iff `ker m_p = Z₂(m_p)`. -/
theorem single_entry_zpd_iff (j0 k0 : Fin n) (p : B) :
    IsZPDBilin (munnBilin (F := F) (Matrix.single j0 k0 p)) ↔
      LinearMap.ker (tensorB (singleEntryBilin (F := F) p)) =
        Z2B (singleEntryBilin (F := F) p) := by
  have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le j0.val) j0.isLt
  rw [isZPDBilin_munn_iff (F := F) (Matrix.single j0 k0 p) hnpos,
    isZPDBilin_FPBilin_singleEntry j0 k0 p, isZPDBilin_iff_ker_eq]

/-- The single-entry map for `p = 1_B` is the multiplication map of `B`. -/
lemma singleEntryBilin_one_eq_mul :
    singleEntryBilin (F := F) (1 : B) = mulBilin (K := F) (A := B) := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  change a * 1 * b = a * b
  rw [mul_one]

/-- `IsZPDBilin` for the multiplication map is the ambient zpd predicate. -/
lemma isZPDBilin_mulBilin_iff :
    IsZPDBilin (mulBilin (K := F) (A := B)) ↔
      Research.Zpd.IsZPDAlgebra (K := F) (A := B) := Iff.rfl

/-- `thm:single-entry`, matrix-unit part: `M(B, E_{j₀ k₀})` is zero product
determined iff `B` is. -/
theorem single_entry_unit_zpd_iff (j0 k0 : Fin n) :
    IsZPDBilin (munnBilin (F := F) (Matrix.single j0 k0 (1 : B))) ↔
      Research.Zpd.IsZPDAlgebra (K := F) (A := B) := by
  rw [single_entry_zpd_iff j0 k0 (1 : B), singleEntryBilin_one_eq_mul,
    ← isZPDBilin_iff_ker_eq, isZPDBilin_mulBilin_iff]

/-- `IsZPBBilin` for the multiplication map is the ambient zero-product
balanced predicate. -/
lemma isZPBBilin_mulBilin_iff :
    IsZPBBilin (mulBilin (K := F) (A := B)) ↔
      Research.Zpd.IsZeroProductBalanced (K := F) (A := B) := Iff.rfl

/-! ### Zero-product balancedness for a matrix unit -/

/-- Projection of a tensor of matrices to the tensor of the `(i₀,j₀)` and
`(k₀,l₀)` entries. -/
def tensorEntryProj (i0 j0 k0 l0 : Fin n) :
    (Mat B n ⊗[F] Mat B n) →ₗ[F] (B ⊗[F] B) :=
  TensorProduct.map (entryLin (F := F) i0 j0) (entryLin (F := F) k0 l0)

/-- The entry projection sends `Z₂(M(B,E_{j₀ k₀}))` into `Z₂(B)`. -/
lemma tensorEntryProj_Z2B_le (j0 k0 i0 l0 : Fin n) :
    Submodule.map (tensorEntryProj (F := F) i0 j0 k0 l0)
        (Z2B (munnBilin (F := F) (Matrix.single j0 k0 (1 : B)))) ≤
      Z2B (mulBilin (K := F) (A := B)) := by
  rw [Z2B, Submodule.map_span, Submodule.span_le]
  rintro t ⟨u, hu, rfl⟩
  rcases hu with ⟨U, V, hUV, rfl⟩
  -- The product entry `(i0,l0)` is `U i0 j0 * V k0 l0`.
  have hzero : U i0 j0 * V k0 l0 = 0 := by
    have h0 : (munnBilin (F := F) (Matrix.single j0 k0 (1 : B)) U V) i0 l0 = 0 := by
      rw [hUV]
      simp only [Matrix.zero_apply]
    rw [munn_entry] at h0
    rw [FPBilin_singleEntry j0 k0 (1 : B) (row U i0) (col V l0)] at h0
    simpa only [singleEntryBilin_apply, mul_one, row, col] using h0
  -- Evaluate the projection on the pure tensor.
  have hval : tensorEntryProj (F := F) i0 j0 k0 l0 (U ⊗ₜ[F] V) =
      U i0 j0 ⊗ₜ[F] V k0 l0 := by
    simp only [tensorEntryProj, TensorProduct.map_tmul, entryLin_apply]
  rw [hval]
  exact tmul_mem_Z2B (f := mulBilin (K := F) (A := B)) hzero

/-- `thm:single-entry`, zero-product balancedness: if `B` is zero-product
balanced then every matrix unit Munn algebra `M(B,E_{j₀ k₀})` is. -/
theorem single_entry_unit_zpb_of_zpb (j0 k0 : Fin n)
    (hB : Research.Zpd.IsZeroProductBalanced (K := F) (A := B)) :
    IsZPBBilin (munnBilin (F := F) (Matrix.single j0 k0 (1 : B))) := by
  have hzpdB : Research.Zpd.IsZPDAlgebra (K := F) (A := B) :=
    Research.Zpd.isZPD_of_isZeroProductBalanced_of_unital (K := F) (A := B) hB
  have hzpdM : IsZPDBilin (munnBilin (F := F) (Matrix.single j0 k0 (1 : B))) :=
    (single_entry_unit_zpd_iff j0 k0).mpr hzpdB
  exact zpb_of_zpd (munnBilin_assoc _) hzpdM

/-- `thm:single-entry`, zero-product balancedness converse: if
`M(B,E_{j₀ k₀})` is zero-product balanced then `B` is. -/
theorem single_entry_unit_zpb_iff (j0 k0 : Fin n) :
    IsZPBBilin (munnBilin (F := F) (Matrix.single j0 k0 (1 : B))) ↔
      Research.Zpd.IsZeroProductBalanced (K := F) (A := B) := by
  constructor
  · intro hM
    rw [← isZPBBilin_mulBilin_iff]
    intro a b c
    -- Test the balanced identity on `X = a E_{j₀ j₀}`, `Y = b E_{k₀ j₀}`,
    -- `Z = c E_{k₀ k₀}`.
    let X : Mat B n := Matrix.single j0 j0 a
    let Y : Mat B n := Matrix.single k0 j0 b
    let Z : Mat B n := Matrix.single k0 k0 c
    have hmem : (munnBilin (F := F) (Matrix.single j0 k0 (1 : B)) X Y) ⊗ₜ[F] Z -
        X ⊗ₜ[F] (munnBilin (F := F) (Matrix.single j0 k0 (1 : B)) Y Z) ∈
        Z2B (munnBilin (F := F) (Matrix.single j0 k0 (1 : B))) :=
      hM X Y Z
    have hmapped : (tensorEntryProj (F := F) j0 j0 k0 k0)
        ((munnBilin (F := F) (Matrix.single j0 k0 (1 : B)) X Y) ⊗ₜ[F] Z -
          X ⊗ₜ[F] (munnBilin (F := F) (Matrix.single j0 k0 (1 : B)) Y Z)) ∈
        Z2B (mulBilin (K := F) (A := B)) :=
      tensorEntryProj_Z2B_le (F := F) j0 k0 j0 k0
        (Submodule.mem_map_of_mem
          (f := tensorEntryProj (F := F) j0 j0 k0 k0) hmem)
    -- Compute the projection of the associator tensor.
    have hXPY : munnBilin (F := F) (Matrix.single j0 k0 (1 : B)) X Y =
        Matrix.single j0 j0 (a * b) := by
      simp only [X, Y, munnBilin_apply, Matrix.single_mul_mul_single,
        Matrix.single_apply_same, mul_one]
    have hYPZ : munnBilin (F := F) (Matrix.single j0 k0 (1 : B)) Y Z =
        Matrix.single k0 k0 (b * c) := by
      simp only [Y, Z, munnBilin_apply, Matrix.single_mul_mul_single,
        Matrix.single_apply_same, mul_one]
    have hval : tensorEntryProj (F := F) j0 j0 k0 k0
        ((munnBilin (F := F) (Matrix.single j0 k0 (1 : B)) X Y) ⊗ₜ[F] Z -
          X ⊗ₜ[F] (munnBilin (F := F) (Matrix.single j0 k0 (1 : B)) Y Z)) =
        (a * b) ⊗ₜ[F] c - a ⊗ₜ[F] (b * c) := by
      rw [hXPY, hYPZ]
      simp only [tensorEntryProj, map_sub, TensorProduct.map_tmul, entryLin_apply,
        X, Z, Matrix.single_apply_same]
    rwa [hval] at hmapped
  · exact single_entry_unit_zpb_of_zpb j0 k0

end SingleEntry

end MunnB
end Zpd
