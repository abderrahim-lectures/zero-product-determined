import Research.Zpd.MunnZpb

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

/-- For any bilinear `μ` on matrices, a bilinear functional vanishing on zero
products kills `Z₂(μ)` after linearization. -/
lemma tensorLift_kill_Z2_matrix (μ : Matrix (Fin n) (Fin n) B →ₗ[F]
      Matrix (Fin n) (Fin n) B →ₗ[F] Matrix (Fin n) (Fin n) B)
    (Φ : Matrix (Fin n) (Fin n) B →ₗ[F] Matrix (Fin n) (Fin n) B →ₗ[F] F)
    (hΦ : ∀ X Y, μ X Y = 0 → Φ X Y = 0) :
    ∀ t ∈ Z2 μ, TensorProduct.lift Φ t = 0 := by
  intro t ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
      rcases ht with ⟨X, Y, hXY, rfl⟩
      rw [TensorProduct.lift.tmul, hΦ X Y hXY]
  | zero => rw [map_zero]
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | smul c x _ ih => rw [map_smul, ih, smul_zero]

/-- A bilinear form on `V` vanishing on `Z₂(F_P)` and separating a tensor `T`. -/
lemma exists_form_separating_Z2FP (P : Matrix (Fin n) (Fin n) B)
    {T : V B n ⊗[F] V B n} (hT : T ∉ Z2FP (F := F) P) :
    ∃ ψ : V B n →ₗ[F] V B n →ₗ[F] F,
      (∀ x y, FP (F := F) P x y = 0 → ψ x y = 0) ∧
        TensorProduct.lift ψ T ≠ 0 := by
  obtain ⟨f, hfT, hfker⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (p := Z2FP (F := F) P) hT
      (inferInstance : Module.Projective F ((V B n ⊗[F] V B n) ⧸ Z2FP (F := F) P))
  have hfZ : ∀ s ∈ Z2FP (F := F) P, f s = 0 := by
    intro s hs
    have hmem : f s ∈ (Z2FP (F := F) P).map f := Submodule.mem_map.mpr ⟨s, hs, rfl⟩
    rw [hfker] at hmem
    simpa using hmem
  let ψ : V B n →ₗ[F] V B n →ₗ[F] F := TensorProduct.curry f
  have hlift : TensorProduct.lift ψ = f := by
    apply TensorProduct.ext'
    intro x y
    rw [TensorProduct.lift.tmul, TensorProduct.curry_apply]
  refine ⟨ψ, ?_, ?_⟩
  · intro x y hxy
    rw [TensorProduct.curry_apply]
    exact hfZ _ (tmul_mem_Z2FP hxy)
  · rw [hlift]
    exact hfT

/-- The row lift `x ⊗ y ↦ rowMat i x ⊗ colMat l y`. -/
noncomputable def liftTensor (i l : Fin n) :
    (V B n ⊗[F] V B n) →ₗ[F]
      (Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B) :=
  TensorProduct.map (rowMatLin (F := F) (B := B) i) (colMatLin (F := F) (B := B) l)

@[simp]
lemma liftTensor_tmul (i l : Fin n) (x y : V B n) :
    liftTensor (F := F) i l (x ⊗ₜ[F] y) =
      rowMat i x ⊗ₜ[F] colMat l y := by
  rw [liftTensor, TensorProduct.map_tmul]
  rfl

/-- The lifted tensor of a Munn-product tensor is the corresponding single-cell
matrix tensor. -/
lemma munnTensorMul_liftTensor (P : Matrix (Fin n) (Fin n) B) (i l : Fin n)
    (T : V B n ⊗[F] V B n) :
    munnTensorMul (F := F) P (liftTensor (F := F) i l T) =
      cellMat i l (tensorFP (F := F) P T) := by
  have hlin : (munnTensorMul (F := F) P).comp (liftTensor (F := F) i l) =
      (cellMatLM (F := F) i l).comp (tensorFP (F := F) P) := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, liftTensor_tmul, tensorFP_tmul]
    change munnMul P (rowMat i x) (colMat l y) = cellMat i l (FP (F := F) P x y)
    rw [munnMul_apply]
    exact rowMat_mul_colMat_eq_cellMat (F := F) i l x y P
  exact congrArg (fun L => L T) hlin

lemma cellMat_zero (i l : Fin n) : cellMat (B := B) i l 0 = 0 := by
  ext a b
  rw [cellMat, Matrix.of_apply, Matrix.zero_apply]
  by_cases h : a = i ∧ b = l
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

lemma rowOf_rowMat (i : Fin n) (x : V B n) :
    rowOf (F := F) (B := B) i (rowMat i x) = x := by
  funext j
  change rowMat i x i j = x j
  rw [rowMat_apply, ite_eq_left rfl]

lemma colOf_colMat (l : Fin n) (y : V B n) :
    colOf (F := F) (B := B) l (colMat l y) = y := by
  funext k
  change colMat l y k l = y k
  rw [colMat_apply, ite_eq_left rfl]

/-- Linearized form of the lifted tensor agrees with the original bilinear form. -/
lemma tensorLift_bilinComp_liftTensor (i l : Fin n)
    (ψ : V B n →ₗ[F] V B n →ₗ[F] F)
    (T : V B n ⊗[F] V B n) :
    TensorProduct.lift
        (bilinComp (F := F) ψ (rowOf (F := F) (B := B) i) (colOf (F := F) (B := B) l))
        (liftTensor (F := F) i l T) =
      TensorProduct.lift ψ T := by
  have hlin : (TensorProduct.lift
        (bilinComp (F := F) ψ (rowOf (F := F) (B := B) i) (colOf (F := F) (B := B) l))).comp
      (liftTensor (F := F) i l) = TensorProduct.lift ψ := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, liftTensor_tmul, TensorProduct.lift.tmul]
    change ψ (rowOf (F := F) (B := B) i (rowMat i x))
      (colOf (F := F) (B := B) l (colMat l y)) = ψ x y
    rw [rowOf_rowMat, colOf_colMat]
  exact congrArg (fun L => L T) hlin

/-- Lemma `lem:witness-lifting`: a defect tensor of `F_P` lifts to a defect
tensor of the Munn product `μ_A`. -/
theorem lem_witness_lifting (hn : 0 < n) (P : Matrix (Fin n) (Fin n) B)
    {T : V B n ⊗[F] V B n}
    (hTker : T ∈ LinearMap.ker (tensorFP (F := F) P))
    (hTnot : T ∉ Z2FP (F := F) P) :
    ∃ (ψ : V B n →ₗ[F] V B n →ₗ[F] F)
      (W : Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B),
      (∀ x y, FP (F := F) P x y = 0 → ψ x y = 0) ∧
        TensorProduct.lift ψ T ≠ 0 ∧
        W = liftTensor (F := F) ⟨0, hn⟩ ⟨0, hn⟩ T ∧
        W ∈ LinearMap.ker (munnTensorMul (F := F) P) ∧
        W ∉ Z2 (munnBilin (F := F) P) := by
  let i0 : Fin n := ⟨0, hn⟩
  let l0 : Fin n := ⟨0, hn⟩
  let W : Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B :=
    liftTensor (F := F) i0 l0 T
  obtain ⟨ψ, hψzero, hψT⟩ := exists_form_separating_Z2FP P hTnot
  refine ⟨ψ, W, hψzero, hψT, rfl, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    change munnTensorMul (F := F) P (liftTensor (F := F) i0 l0 T) = 0
    rw [munnTensorMul_liftTensor]
    rw [LinearMap.mem_ker.mp hTker]
    exact cellMat_zero i0 l0
  · intro hWZ
    let Φ : Matrix (Fin n) (Fin n) B →ₗ[F] Matrix (Fin n) (Fin n) B →ₗ[F] F :=
      bilinComp (F := F) ψ (rowOf (F := F) (B := B) i0) (colOf (F := F) (B := B) l0)
    have hΦzero : ∀ X Y, munnMul P X Y = 0 → Φ X Y = 0 := by
      intro X Y hXY
      change ψ (rowOf (F := F) (B := B) i0 X) (colOf (F := F) (B := B) l0 Y) = 0
      apply hψzero
      have hentry := congrFun (congrFun hXY i0) l0
      rw [munn_entry_eq_FP (F := F) P X Y i0 l0] at hentry
      change FP (F := F) P (rowOf (F := F) (B := B) i0 X)
        (colOf (F := F) (B := B) l0 Y) = 0 at hentry
      exact hentry
    have hkill := tensorLift_kill_Z2_matrix (munnBilin (F := F) P) Φ (by
      intro X Y hXY
      apply hΦzero X Y
      change munnBilin (F := F) P X Y = 0 at hXY
      rw [munnBilin_apply] at hXY
      exact hXY) W hWZ
    have hnonzero : TensorProduct.lift Φ W ≠ 0 := by
      change TensorProduct.lift Φ (liftTensor (F := F) i0 l0 T) ≠ 0
      rw [tensorLift_bilinComp_liftTensor]
      exact hψT
    exact hnonzero hkill

end Munn
end Zpd
