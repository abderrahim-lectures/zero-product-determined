import Research.Zpd.MunnZpb
import Research.Zpd.MunnWitness

open Research.Zpd

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace Zpd
namespace Munn

universe u v
variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}

lemma FP_mem_IdealOfP (P : Matrix (Fin n) (Fin n) B) (x y : V B n) :
    FP (F := F) P x y ∈ IdealOfP (F := F) P := by
  rw [FP_apply, IdealOfP]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro k _
  exact Submodule.subset_span ⟨x j, y k, j, k, rfl⟩

def singleVec (j : Fin n) (b : B) : V B n :=
  fun l => if l = j then b else 0

lemma FP_singleVec (P : Matrix (Fin n) (Fin n) B) (j k : Fin n) (b c : B) :
    FP (F := F) P (singleVec j b) (singleVec k c) = b * P j k * c := by
  rw [FP_apply]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp only [singleVec, ite_true]
    · intro l _ hl
      simp only [singleVec]
      rw [show (if l = k then c else 0) = 0 from ite_eq_right hl]
      simp only [mul_zero]
  · intro j' _ hj'
    apply Finset.sum_eq_zero
    intro l _
    simp only [singleVec]
    rw [show (if j' = j then b else 0) = 0 from ite_eq_right hj']
    simp only [zero_mul]

lemma range_tensorFP_eq_IdealOfP (P : Matrix (Fin n) (Fin n) B) :
    LinearMap.range (tensorFP (F := F) P) = IdealOfP (F := F) P := by
  apply le_antisymm
  · rintro z ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
    | tmul x y =>
        rw [tensorFP_tmul]
        exact FP_mem_IdealOfP P x y
    | add s u hs hu =>
        rw [map_add]
        exact Submodule.add_mem _ hs hu
  · rw [IdealOfP, Submodule.span_le]
    rintro z ⟨b, c, j, k, rfl⟩
    rw [SetLike.mem_coe]
    apply LinearMap.mem_range.mpr
    refine ⟨singleVec j b ⊗ₜ[F] singleVec k c, ?_⟩
    rw [tensorFP_tmul]
    exact FP_singleVec P j k b c

/-- The subspace `M_n(I(P))` of matrices whose entries lie in `I(P)`. -/
def matrixIdeal (P : Matrix (Fin n) (Fin n) B) :
    Submodule F (Matrix (Fin n) (Fin n) B) where
  carrier := {X | ∀ i l, X i l ∈ IdealOfP (F := F) P}
  zero_mem' := by
    intro i l
    rw [Matrix.zero_apply]
    exact Submodule.zero_mem _
  add_mem' := by
    intro X Y hX hY i l
    rw [Matrix.add_apply]
    exact Submodule.add_mem _ (hX i l) (hY i l)
  smul_mem' := by
    intro c X hX i l
    rw [Matrix.smul_apply]
    exact Submodule.smul_mem _ c (hX i l)

lemma sum_cellMat_eq (X : Matrix (Fin n) (Fin n) B) :
    (∑ i : Fin n, ∑ l : Fin n, cellMat i l (X i l)) = X := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, cellMat, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [ite_eq_left (show a = a ∧ b = b from ⟨rfl, rfl⟩)]
    · intro l _ hl
      rw [ite_eq_right (fun h : a = a ∧ b = l => hl h.2.symm)]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro l _
    rw [ite_eq_right (fun h : a = i ∧ b = l => hi h.1.symm)]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

lemma range_munnTensorMul_eq_matrixIdeal (P : Matrix (Fin n) (Fin n) B) :
    LinearMap.range (munnTensorMul (F := F) P) = matrixIdeal P := by
  apply le_antisymm
  · rintro Z ⟨T, rfl⟩
    induction T using TensorProduct.induction_on with
    | zero =>
        intro i l
        change (0 : Matrix (Fin n) (Fin n) B) i l ∈ _
        rw [Matrix.zero_apply]
        exact Submodule.zero_mem _
    | tmul X Y =>
        intro i l
        change munnMul P X Y i l ∈ _
        rw [munn_entry_eq_FP (F := F)]
        exact FP_mem_IdealOfP P (fun j => X i j) (fun k => Y k l)
    | add S U hS hU =>
        intro i l
        rw [map_add]
        rw [Matrix.add_apply]
        exact Submodule.add_mem _ (hS i l) (hU i l)
  · intro X hX
    have hmem : ∀ i l : Fin n, ∃ T : V B n ⊗[F] V B n,
        tensorFP (F := F) P T = X i l := by
      intro i l
      have h := hX i l
      change X i l ∈ IdealOfP (F := F) P at h
      rw [← range_tensorFP_eq_IdealOfP] at h
      exact LinearMap.mem_range.mp h
    choose T hT using hmem
    refine ⟨∑ i : Fin n, ∑ l : Fin n, liftTensor (F := F) i l (T i l), ?_⟩
    rw [map_sum]
    simp only [map_sum]
    show (∑ i : Fin n, ∑ l : Fin n,
      munnTensorMul (F := F) P (liftTensor (F := F) i l (T i l))) = X
    trans ∑ i : Fin n, ∑ l : Fin n,
      cellMat i l (tensorFP (F := F) P (T i l))
    · apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro l _
      rw [munnTensorMul_liftTensor]
    · trans ∑ i : Fin n, ∑ l : Fin n, cellMat i l (X i l)
      · apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro l _
        rw [hT i l]
      · exact sum_cellMat_eq X

end Munn
end Zpd

namespace Zpd
namespace Munn

universe u v
variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}

/-- Matrices in `M_n(I)` are linearly equivalent to an `n × n` family of
elements of `I`. -/
noncomputable def matrixIdealEquiv (P : Matrix (Fin n) (Fin n) B) :
    matrixIdeal (F := F) P ≃ₗ[F]
      (Fin n × Fin n → IdealOfP (F := F) P) where
  toFun X p := ⟨X.1 p.1 p.2, X.2 p.1 p.2⟩
  invFun f := ⟨Matrix.of fun i l => (f (i, l) : B), by
    intro i l
    change (f (i, l) : B) ∈ IdealOfP (F := F) P
    exact (f (i, l)).2⟩
  map_add' X Y := by
    funext p
    apply Subtype.ext
    change (X.1 + Y.1) p.1 p.2 = X.1 p.1 p.2 + Y.1 p.1 p.2
    rw [Matrix.add_apply]
  map_smul' c X := by
    funext p
    apply Subtype.ext
    change (c • X.1) p.1 p.2 = c • (X.1 p.1 p.2)
    rw [Matrix.smul_apply]
  left_inv X := by
    apply Subtype.ext
    ext i l
    rfl
  right_inv f := by
    funext p
    rcases p with ⟨i, l⟩
    rfl

lemma finrank_idealOfP_mul [FiniteDimensional F B] (P : Matrix (Fin n) (Fin n) B) :
    Module.finrank F ↥(matrixIdeal (F := F) P) =
      n ^ 2 * Module.finrank F ↥(IdealOfP (F := F) P) := by
  rw [(matrixIdealEquiv (F := F) P).finrank_eq]
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

lemma finrank_V_space [FiniteDimensional F B] :
    Module.finrank F (V B n) = n * Module.finrank F B := by
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

lemma finrank_matrix_space [FiniteDimensional F B] :
    Module.finrank F (Matrix (Fin n) (Fin n) B) =
      n ^ 2 * Module.finrank F B := by
  rw [Module.finrank_matrix]
  simp only [Fintype.card_fin]
  ring

/-- Theorem `thm:kernel-formulas`: image identifications and exact kernel
dimensions of `\tilde F_P` and of the Munn multiplication map. -/
theorem thm_kernel_formulas [FiniteDimensional F B]
    (P : Matrix (Fin n) (Fin n) B) :
    LinearMap.range (tensorFP (F := F) P) = IdealOfP (F := F) P ∧
    LinearMap.range (munnTensorMul (F := F) P) = matrixIdeal (F := F) P ∧
    Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) =
      (n * Module.finrank F B) ^ 2 - Module.finrank F ↥(IdealOfP (F := F) P) ∧
    Module.finrank F ↥(LinearMap.ker (munnTensorMul (F := F) P)) =
      (n ^ 2 * Module.finrank F B) ^ 2 -
        n ^ 2 * Module.finrank F ↥(IdealOfP (F := F) P) := by
  have hRange := range_tensorFP_eq_IdealOfP (F := F) P
  have hRangeA := range_munnTensorMul_eq_matrixIdeal (F := F) P
  have hfinV : Module.finrank F (V B n) = n * Module.finrank F B :=
    finrank_V_space (F := F) (B := B) (n := n)
  have hfinA : Module.finrank F (Matrix (Fin n) (Fin n) B) =
      n ^ 2 * Module.finrank F B :=
    finrank_matrix_space (F := F) (B := B) (n := n)
  have hfinIdeal : Module.finrank F ↥(LinearMap.range (tensorFP (F := F) P)) =
      Module.finrank F ↥(IdealOfP (F := F) P) := by rw [hRange]
  have hfinMatIdeal : Module.finrank F ↥(matrixIdeal (F := F) P) =
      n ^ 2 * Module.finrank F ↥(IdealOfP (F := F) P) :=
    finrank_idealOfP_mul (F := F) P
  have htotalV : Module.finrank F (V B n ⊗[F] V B n) =
      (n * Module.finrank F B) ^ 2 := by
    rw [Module.finrank_tensorProduct, hfinV]
    ring
  have htotalA : Module.finrank F
      (Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B) =
      (n ^ 2 * Module.finrank F B) ^ 2 := by
    rw [Module.finrank_tensorProduct, hfinA]
    ring
  have hrnV := LinearMap.finrank_range_add_finrank_ker (tensorFP (F := F) P)
  rw [htotalV, hfinIdeal] at hrnV
  have hrnA := LinearMap.finrank_range_add_finrank_ker (munnTensorMul (F := F) P)
  rw [htotalA, hRangeA, hfinMatIdeal] at hrnA
  refine ⟨hRange, hRangeA, ?_, ?_⟩
  · have h : Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) +
        Module.finrank F ↥(IdealOfP (F := F) P) =
        (n * Module.finrank F B) ^ 2 := by
      rw [add_comm]
      exact hrnV
    exact (Nat.sub_eq_of_eq_add h.symm).symm
  · have h : Module.finrank F ↥(LinearMap.ker (munnTensorMul (F := F) P)) +
        n ^ 2 * Module.finrank F ↥(IdealOfP (F := F) P) =
        (n ^ 2 * Module.finrank F B) ^ 2 := by
      rw [add_comm]
      exact hrnA
    exact (Nat.sub_eq_of_eq_add h.symm).symm

end Munn
end Zpd
