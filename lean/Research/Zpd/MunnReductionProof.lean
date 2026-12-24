import Research.Zpd.MunnTensorLemmas

open Research.Zpd

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace Munn

universe u v

variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}

/-- If a bilinear form vanishes on all zero pairs of `F_P`, then its linearization
kills `Z_2(F_P)`. -/
lemma tensorLift_kill_Z2FP (P : Matrix (Fin n) (Fin n) B)
    (ψ : V B n →ₗ[F] V B n →ₗ[F] F)
    (hψ : ∀ x y, FP (F := F) P x y = 0 → ψ x y = 0) :
    ∀ t ∈ Z2FP (F := F) P, TensorProduct.lift ψ t = 0 := by
  intro t ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
      rcases ht with ⟨x, y, hxy, rfl⟩
      rw [TensorProduct.lift.tmul, hψ x y hxy]
  | zero => rw [map_zero]
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | smul c x _ ih => rw [map_smul, ih, smul_zero]

/-- If `ker \tilde F_P = Z_2(F_P)`, every bilinear form vanishing on the zero
pairs of `F_P` factors through `F_P`. -/
lemma exists_linear_factor_of_ker_eq (P : Matrix (Fin n) (Fin n) B)
    (hker : LinearMap.ker (tensorFP (F := F) P) = Z2FP (F := F) P)
    (ψ : V B n →ₗ[F] V B n →ₗ[F] F)
    (hψ : ∀ x y, FP (F := F) P x y = 0 → ψ x y = 0) :
    ∃ τ : B →ₗ[F] F, ∀ x y, ψ x y = τ (FP (F := F) P x y) := by
  let T : V B n ⊗[F] V B n →ₗ[F] B := tensorFP (F := F) P
  let Φ : V B n ⊗[F] V B n →ₗ[F] F := TensorProduct.lift ψ
  have hΦt : ∀ x y : V B n, Φ (x ⊗ₜ[F] y) = ψ x y := by
    intro x y
    rw [TensorProduct.lift.tmul]
  have hZ2ker : Z2FP (F := F) P ≤ LinearMap.ker Φ := by
    intro t ht
    rw [LinearMap.mem_ker]
    exact tensorLift_kill_Z2FP P ψ hψ t ht
  have hkerΦ : LinearMap.ker T ≤ LinearMap.ker Φ := by
    rw [hker]
    exact hZ2ker
  let q := (LinearMap.ker T).liftQ Φ hkerΦ
  let e := T.quotKerEquivRange
  let τrange : LinearMap.range T →ₗ[F] F := q.comp e.symm.toLinearMap
  obtain ⟨τ, hτ⟩ := LinearMap.exists_extend τrange
  refine ⟨τ, ?_⟩
  intro x y
  let r : LinearMap.range T := ⟨FP (F := F) P x y, ⟨x ⊗ₜ[F] y, by
    change tensorFP (F := F) P (x ⊗ₜ[F] y) = FP (F := F) P x y
    rw [tensorFP_tmul]⟩⟩
  have hτr : τ (FP (F := F) P x y) = τrange r := by
    have h := congr($hτ r)
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using h
  have he_apply : e (Submodule.Quotient.mk (p := LinearMap.ker T) (x ⊗ₜ[F] y)) = r := by
    apply Subtype.ext
    change T (x ⊗ₜ[F] y) = FP (F := F) P x y
    rw [tensorFP_tmul]
  have he : e.symm r = Submodule.Quotient.mk (p := LinearMap.ker T) (x ⊗ₜ[F] y) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he_apply]
  calc ψ x y = q (e.symm r) := by
        rw [he]
        change Φ (x ⊗ₜ[F] y) = ψ x y
        rw [hΦt]
    _ = τrange r := rfl
    _ = τ (FP (F := F) P x y) := hτr.symm

/-- Conversely, if every bilinear form vanishing on the zero pairs of `F_P`
factors through `F_P`, then `ker \tilde F_P = Z_2(F_P)`. -/
lemma ker_eq_of_exists_factor (P : Matrix (Fin n) (Fin n) B)
    (hfac : ∀ ψ : V B n →ₗ[F] V B n →ₗ[F] F,
      (∀ x y, FP (F := F) P x y = 0 → ψ x y = 0) →
      ∃ τ : B →ₗ[F] F, ∀ x y, ψ x y = τ (FP (F := F) P x y)) :
    LinearMap.ker (tensorFP (F := F) P) = Z2FP (F := F) P := by
  refine le_antisymm ?_ (Z2FP_le_ker_tensorFP P)
  intro z hz
  by_contra hzZ
  obtain ⟨f, hfz, hfker⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (p := Z2FP (F := F) P) hzZ
      (inferInstance : Module.Projective F ((V B n ⊗[F] V B n) ⧸ Z2FP (F := F) P))
  have hfZ : ∀ t ∈ Z2FP (F := F) P, f t = 0 := by
    intro t ht
    have hmem : f t ∈ (Z2FP (F := F) P).map f := Submodule.mem_map.mpr ⟨t, ht, rfl⟩
    rw [hfker] at hmem
    simpa using hmem
  let ψ : V B n →ₗ[F] V B n →ₗ[F] F := TensorProduct.curry f
  have hψt : ∀ x y, ψ x y = f (x ⊗ₜ[F] y) := by
    intro x y
    rw [TensorProduct.curry_apply]
  have hψzero : ∀ x y, FP (F := F) P x y = 0 → ψ x y = 0 := by
    intro x y hxy
    rw [hψt]
    exact hfZ _ (tmul_mem_Z2FP hxy)
  obtain ⟨τ, hτ⟩ := hfac ψ hψzero
  have hfeq : f = τ.comp (tensorFP (F := F) P) := by
    apply TensorProduct.ext'
    intro x y
    rw [← hψt, hτ x y]
    rfl
  have hfz0 : f z = 0 := by
    rw [hfeq, LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero]
  exact hfz hfz0

/-- The linear functional `b ↦ τ(cellMat i l b)` extracted from a functional on
the full matrix algebra. -/
noncomputable def cellFunctional {n : ℕ} (i l : Fin n)
    (τ : Matrix (Fin n) (Fin n) B →ₗ[F] F) : B →ₗ[F] F :=
  τ.comp (cellMatLM i l)

/-- The linear functional on matrices `Z ↦ Σ_{i,l} τ_{il}(Z_{il})`. -/
noncomputable def matrixFunctional (τil : Fin n → Fin n → B →ₗ[F] F) :
    Matrix (Fin n) (Fin n) B →ₗ[F] F :=
  ∑ i : Fin n, ∑ l : Fin n, (τil i l).comp (entryLM i l)

@[simp]
lemma matrixFunctional_apply (τil : Fin n → Fin n → B →ₗ[F] F)
    (Z : Matrix (Fin n) (Fin n) B) :
    matrixFunctional (F := F) τil Z = ∑ i : Fin n, ∑ l : Fin n, τil i l (Z i l) := by
  change (∑ i : Fin n, ∑ l : Fin n, ((τil i l).comp (entryLM i l))) Z = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.sum_apply]
  rfl

/-- Decomposition of a matrix bilinear form into its row/column blocks. -/
lemma bilin_decomp_rows_cols (φ : Matrix (Fin n) (Fin n) B →ₗ[F]
      Matrix (Fin n) (Fin n) B →ₗ[F] F)
    (X Y : Matrix (Fin n) (Fin n) B) :
    φ X Y = ∑ i : Fin n, ∑ l : Fin n,
      φ (rowMat i (fun j => X i j)) (colMat l (fun k => Y k l)) := by
  calc
    φ X Y = φ (∑ i : Fin n, rowMat i (fun j => X i j))
        (∑ l : Fin n, colMat l (fun k => Y k l)) := by
        rw [sum_rowMat_eq X, sum_colMat_eq Y]
    _ = (∑ i : Fin n, φ (rowMat i (fun j => X i j)))
        (∑ l : Fin n, colMat l (fun k => Y k l)) := by
        have hmap : φ (∑ i : Fin n, rowMat i (fun j => X i j)) =
            ∑ i : Fin n, φ (rowMat i (fun j => X i j)) := by
          rw [map_sum]
        rw [hmap]
    _ = ∑ i : Fin n, (φ (rowMat i (fun j => X i j)))
        (∑ l : Fin n, colMat l (fun k => Y k l)) := by
        rw [LinearMap.sum_apply]
    _ = ∑ i : Fin n, ∑ l : Fin n,
        φ (rowMat i (fun j => X i j)) (colMat l (fun k => Y k l)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_sum]

/-- Theorem `thm:reduction`: for `n ≥ 1`, the Munn algebra `M(B,P)` is zpd iff
`ker \tilde F_P = Z_2(F_P)`. -/
theorem thm_reduction (hn : 0 < n) (P : Matrix (Fin n) (Fin n) B) :
    IsMunnZPD (F := F) P ↔
      LinearMap.ker (tensorFP (F := F) P) = Z2FP (F := F) P := by
  constructor
  · intro hzpd
    apply ker_eq_of_exists_factor P
    intro ψ hψ
    -- Use row 0 and column 0.
    let i0 : Fin n := ⟨0, hn⟩
    let φ : Matrix (Fin n) (Fin n) B →ₗ[F] Matrix (Fin n) (Fin n) B →ₗ[F] F :=
      bilinComp (F := F) ψ (rowOf (B := B) i0) (colOf (B := B) i0)
    have hφzero : ∀ X Y, munnMul P X Y = 0 → φ X Y = 0 := by
      intro X Y hXY
      change ψ (fun j => X i0 j) (fun k => Y k i0) = 0
      apply hψ
      have hentry := congrFun (congrFun hXY i0) i0
      rw [munn_entry_eq_FP (F := F) P X Y i0 i0] at hentry
      exact hentry
    obtain ⟨τ, hτ⟩ := hzpd φ hφzero
    refine ⟨cellFunctional i0 i0 τ, ?_⟩
    intro x y
    let X : Matrix (Fin n) (Fin n) B := rowMat i0 x
    let Y : Matrix (Fin n) (Fin n) B := colMat i0 y
    have hrow : rowOf (F := F) (B := B) i0 X = x := by
      funext j
      change X i0 j = x j
      rw [show X i0 j = if i0 = i0 then x j else 0 from rowMat_apply i0 x i0 j]
      rw [ite_eq_left rfl]
    have hcol : colOf (F := F) (B := B) i0 Y = y := by
      funext k
      change Y k i0 = y k
      rw [show Y k i0 = if i0 = i0 then y k else 0 from colMat_apply i0 y k i0]
      rw [ite_eq_left rfl]
    have hφ : φ X Y = ψ x y := by
      change ψ (rowOf (F := F) (B := B) i0 X) (colOf (F := F) (B := B) i0 Y) = ψ x y
      rw [hrow, hcol]
    have hmul : munnMul P X Y = cellMat i0 i0 (FP (F := F) P x y) := by
      rw [munnMul_apply]
      exact rowMat_mul_colMat_eq_cellMat i0 i0 x y P
    calc ψ x y = φ X Y := hφ.symm
      _ = τ (munnMul P X Y) := hτ X Y
      _ = τ (cellMat i0 i0 (FP (F := F) P x y)) := by rw [hmul]
      _ = cellFunctional i0 i0 τ (FP (F := F) P x y) := rfl
  · intro hker
    intro φ hφzero
    -- Block forms ψ_{il}.
    let ψil : Fin n → Fin n → V B n →ₗ[F] V B n →ₗ[F] F :=
      fun i l => bilinComp (F := F) φ (rowMatLin (F := F) (B := B) i)
        (colMatLin (F := F) (B := B) l)
    have hψil_zero : ∀ i l x y, FP (F := F) P x y = 0 → ψil i l x y = 0 := by
      intro i l x y hxy
      change φ (rowMat i x) (colMat l y) = 0
      apply hφzero
      change munnMul P (rowMat i x) (colMat l y) = 0
      rw [munnMul_apply]
      have hmat := rowMat_mul_colMat_eq_cellMat (F := F) i l x y P
      rw [hmat]
      ext a b
      rw [Matrix.zero_apply, Matrix.of_apply]
      by_cases h : a = i ∧ b = l
      · rw [ite_eq_left h, hxy]
      · rw [ite_eq_right h]
    choose τil hτil using fun i l =>
      exists_linear_factor_of_ker_eq P hker (ψil i l) (hψil_zero i l)
    refine ⟨matrixFunctional (F := F) τil, ?_⟩
    intro X Y
    calc φ X Y = ∑ i : Fin n, ∑ l : Fin n,
          φ (rowMat i (fun j => X i j)) (colMat l (fun k => Y k l)) :=
          bilin_decomp_rows_cols φ X Y
      _ = ∑ i : Fin n, ∑ l : Fin n,
          τil i l (FP (F := F) P (fun j => X i j) (fun k => Y k l)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro l _
          exact hτil i l (fun j => X i j) (fun k => Y k l)
      _ = ∑ i : Fin n, ∑ l : Fin n, τil i l (munnMul P X Y i l) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro l _
          rw [munn_entry_eq_FP (F := F)]
      _ = matrixFunctional (F := F) τil (munnMul P X Y) :=
          (matrixFunctional_apply τil (munnMul P X Y)).symm

end Munn
end Zpd
