import Research.Zpd.MunnTensorLemmas
import Research.Zpd.MunnReductionProof

open Research.Zpd

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Zpd
namespace Munn

universe u v
variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}

/-- Functional form of zero-product balancedness for the Munn product. -/
lemma isMunnZPB_iff_balanced_forms (P : Matrix (Fin n) (Fin n) B) :
    IsMunnZPB (F := F) P ↔
      ∀ φ : Matrix (Fin n) (Fin n) B →ₗ[F] Matrix (Fin n) (Fin n) B →ₗ[F] F,
        (∀ X Y, munnMul P X Y = 0 → φ X Y = 0) →
        ∀ X Y Z, φ (munnMul P X Y) Z = φ X (munnMul P Y Z) := by
  constructor
  · intro hzpb φ hzero X Y Z
    let Ψ : Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B →ₗ[F] F :=
      TensorProduct.lift φ
    have hΨt : ∀ A C, Ψ (A ⊗ₜ[F] C) = φ A C := by
      intro A C
      rw [TensorProduct.lift.tmul]
    have hΨZ : ∀ t ∈ Z2 (munnBilin (F := F) P), Ψ t = 0 := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
          rcases ht with ⟨A, C, hAC, rfl⟩
          rw [hΨt]
          apply hzero A C
          change munnBilin (F := F) P A C = 0 at hAC
          rw [munnBilin_apply] at hAC
          exact hAC
      | zero => rw [map_zero]
      | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
      | smul c x _ ih => rw [map_smul, ih, smul_zero]
    have hmem := hzpb X Y Z
    have hkill := hΨZ _ hmem
    rw [map_sub, hΨt, hΨt] at hkill
    exact sub_eq_zero.mp hkill
  · intro hbal X Y Z
    by_contra hnot
    let t : Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B :=
      (munnBilin (F := F) P X Y) ⊗ₜ[F] Z - X ⊗ₜ[F] (munnBilin (F := F) P Y Z)
    obtain ⟨f, hft, hfker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem (p := Z2 (munnBilin (F := F) P)) hnot
        (inferInstance : Module.Projective F
          ((Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B) ⧸
            Z2 (munnBilin (F := F) P)))
    have hfZ : ∀ s ∈ Z2 (munnBilin (F := F) P), f s = 0 := by
      intro s hs
      have hmem : f s ∈ (Z2 (munnBilin (F := F) P)).map f :=
        Submodule.mem_map.mpr ⟨s, hs, rfl⟩
      rw [hfker] at hmem
      simpa using hmem
    let φ : Matrix (Fin n) (Fin n) B →ₗ[F] Matrix (Fin n) (Fin n) B →ₗ[F] F :=
      TensorProduct.curry f
    have hφt : ∀ A C, φ A C = f (A ⊗ₜ[F] C) := by
      intro A C
      rw [TensorProduct.curry_apply]
    have hzero : ∀ A C, munnMul P A C = 0 → φ A C = 0 := by
      intro A C hAC
      rw [hφt]
      apply hfZ
      apply tmul_mem_Z2 (μ := munnBilin (F := F) P)
      change munnBilin (F := F) P A C = 0
      rw [munnBilin_apply]
      exact hAC
    have hkey := hbal φ hzero X Y Z
    have hft0 : f t = 0 := by
      change f ((munnBilin (F := F) P X Y) ⊗ₜ[F] Z -
        X ⊗ₜ[F] (munnBilin (F := F) P Y Z)) = 0
      rw [map_sub, ← hφt, ← hφt]
      exact sub_eq_zero.mpr hkey
    exact hft hft0

/-- The balanced tensors of `F_P` are killed by the linearization of `F_P`. -/
lemma TFP_le_ker_tensorFP (P : Matrix (Fin n) (Fin n) B) :
    TFP (F := F) P ≤ LinearMap.ker (tensorFP (F := F) P) := by
  rw [TFP, Submodule.span_le]
  rintro t ⟨u, v, Y, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, tensorFP_tmul, tensorFP_tmul]
  exact sub_eq_zero.mpr (FP_rowMul_rowMul_eq P u v Y)

/-- Theorem `thm:zpb-reduction`: `M(B,P)` is zero-product balanced iff
`T(F_P) ⊆ Z_2(F_P)`. -/
theorem thm_zpb_reduction (hn : 0 < n) (P : Matrix (Fin n) (Fin n) B) :
    IsMunnZPB (F := F) P ↔ TFP (F := F) P ≤ Z2FP (F := F) P := by
  constructor
  · intro hzpb
    have hbal := (isMunnZPB_iff_balanced_forms P).mp hzpb
    rw [TFP, Submodule.span_le]
    rintro t ⟨u, v, Y, rfl⟩
    by_contra hnot
    let g : V B n ⊗[F] V B n :=
      (rowMul (rowMul u P) Y) ⊗ₜ[F] v - u ⊗ₜ[F] (matVecMul (Y * P) v)
    obtain ⟨f, hfg, hfker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem (p := Z2FP (F := F) P) hnot
        (inferInstance : Module.Projective F ((V B n ⊗[F] V B n) ⧸ Z2FP (F := F) P))
    have hfZ : ∀ s ∈ Z2FP (F := F) P, f s = 0 := by
      intro s hs
      have hmem : f s ∈ (Z2FP (F := F) P).map f :=
        Submodule.mem_map.mpr ⟨s, hs, rfl⟩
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
    have hnpos : 0 < n := hn
    let i0 : Fin n := ⟨0, hnpos⟩
    let l0 : Fin n := ⟨0, hnpos⟩
    let φ : Matrix (Fin n) (Fin n) B →ₗ[F] Matrix (Fin n) (Fin n) B →ₗ[F] F :=
      bilinComp (F := F) ψ (rowOf (F := F) (B := B) i0) (colOf (F := F) (B := B) l0)
    have hφzero : ∀ X Y, munnMul P X Y = 0 → φ X Y = 0 := by
      intro X Y hXY
      change ψ (fun j => X i0 j) (fun k => Y k l0) = 0
      apply hψzero
      have hentry := congrFun (congrFun hXY i0) l0
      rw [munn_entry_eq_FP (F := F) P X Y i0 l0] at hentry
      exact hentry
    let X0 : Matrix (Fin n) (Fin n) B := rowMat i0 u
    let Z0 : Matrix (Fin n) (Fin n) B := colMat l0 v
    have hXrow : rowOf (F := F) (B := B) i0 X0 = u := by
      funext j
      change rowMat i0 u i0 j = u j
      rw [rowMat_apply, ite_eq_left rfl]
    have hZcol : colOf (F := F) (B := B) l0 Z0 = v := by
      funext k
      change colMat l0 v k l0 = v k
      rw [colMat_apply, ite_eq_left rfl]
    have hbalapply := hbal φ hφzero X0 Y Z0
    have hL : φ (munnMul P X0 Y) Z0 = ψ (rowMul (rowMul u P) Y) v := by
      change ψ (rowOf (F := F) (B := B) i0 (munnMul P X0 Y))
        (colOf (F := F) (B := B) l0 Z0) = _
      rw [rowOf_munnMul P X0 Y i0, hXrow, hZcol]
    have hR : φ X0 (munnMul P Y Z0) = ψ u (matVecMul (Y * P) v) := by
      change ψ (rowOf (F := F) (B := B) i0 X0)
        (colOf (F := F) (B := B) l0 (munnMul P Y Z0)) = _
      rw [colOf_munnMul P Y Z0 l0, hXrow, hZcol]
    have hfg0 : f g = 0 := by
      change f ((rowMul (rowMul u P) Y) ⊗ₜ[F] v -
        u ⊗ₜ[F] (matVecMul (Y * P) v)) = 0
      rw [map_sub, ← hψt, ← hψt]
      rw [← hL, ← hR]
      rw [hbalapply]
      exact sub_self _
    exact hfg hfg0
  · intro hTsub
    rw [isMunnZPB_iff_balanced_forms]
    intro φ hzero X Y Z
    classical
    let ψil : Fin n → Fin n → V B n →ₗ[F] V B n →ₗ[F] F :=
      fun i l => bilinComp (F := F) φ (rowMatLin (F := F) (B := B) i)
        (colMatLin (F := F) (B := B) l)
    have hψil_kill_T : ∀ i l, ∀ t ∈ TFP (F := F) P,
        TensorProduct.lift (ψil i l) t = 0 := by
      intro i l t ht
      have hsub : ∀ x y, FP (F := F) P x y = 0 → ψil i l x y = 0 := by
        intro x y hxy
        change φ (rowMat i x) (colMat l y) = 0
        apply hzero
        change munnMul P (rowMat i x) (colMat l y) = 0
        rw [munnMul_apply]
        rw [rowMat_mul_colMat_eq_cellMat (F := F) i l x y P]
        ext a b
        rw [Matrix.zero_apply, Matrix.of_apply]
        by_cases h : a = i ∧ b = l
        · rw [ite_eq_left h, hxy]
        · rw [ite_eq_right h]
      have hTZ : TFP (F := F) P ≤ Z2FP (F := F) P := hTsub
      have htZ : t ∈ Z2FP (F := F) P := hTZ ht
      exact tensorLift_kill_Z2FP P (ψil i l) hsub t htZ
    have hψil_bal : ∀ i l u v M,
        ψil i l (rowMul (rowMul u P) M) v =
          ψil i l u (matVecMul (M * P) v) := by
      intro i l u v M
      let t : V B n ⊗[F] V B n :=
        (rowMul (rowMul u P) M) ⊗ₜ[F] v - u ⊗ₜ[F] (matVecMul (M * P) v)
      have htT : t ∈ TFP (F := F) P :=
        Submodule.subset_span ⟨u, v, M, rfl⟩
      have hkill := hψil_kill_T i l t htT
      rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul] at hkill
      exact sub_eq_zero.mp hkill
    calc φ (munnMul P X Y) Z =
        ∑ i : Fin n, ∑ l : Fin n,
          φ (rowMat i (fun j => (munnMul P X Y) i j))
            (colMat l (fun k => Z k l)) :=
        bilin_decomp_rows_cols φ (munnMul P X Y) Z
      _ = ∑ i : Fin n, ∑ l : Fin n,
          ψil i l (rowMul (rowMul (fun j => X i j) P) Y)
            (fun k => Z k l) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro l _
        have hslice : (fun j => (munnMul P X Y) i j) =
            rowMul (rowMul (fun j => X i j) P) Y := by
          have hv := congrFun (rowOf_munnMul (F := F) P X Y i)
          funext j
          exact hv j
        rw [hslice]
        rfl
      _ = ∑ i : Fin n, ∑ l : Fin n,
          ψil i l (fun j => X i j)
            (matVecMul (Y * P) (fun k => Z k l)) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro l _
        exact hψil_bal i l (fun j => X i j) (fun k => Z k l) Y
      _ = ∑ i : Fin n, ∑ l : Fin n,
          ψil i l (fun j => X i j)
            (fun k => (munnMul P Y Z) k l) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro l _
        have hcolvec : matVecMul (Y * P) (fun k => Z k l) =
            (fun k => (munnMul P Y Z) k l) := by
          change matVecMul (Y * P) (fun k => Z k l) = (fun k => (munnMul P Y Z) k l)
          exact (colOf_munnMul (F := F) P Y Z l).symm
        exact congrArg (ψil i l (fun j => X i j)) hcolvec
      _ = φ X (munnMul P Y Z) :=
        (bilin_decomp_rows_cols φ X (munnMul P Y Z)).symm

end Munn
end Zpd

namespace Zpd
namespace Munn

universe u v
variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}

/-- Every zero product determined Munn algebra is zero-product balanced. -/
theorem isMunnZPB_of_isMunnZPD (P : Matrix (Fin n) (Fin n) B)
    (hzpd : IsMunnZPD (F := F) P) : IsMunnZPB (F := F) P := by
  have hker : LinearMap.ker (tensorMul (munnBilin (F := F) P)) =
      Z2 (munnBilin (F := F) P) :=
    (isZPD_iff_ker_eq (munnBilin (F := F) P)).mp hzpd
  intro X Y Z
  rw [← hker, LinearMap.mem_ker]
  rw [map_sub, tensorMul_tmul, tensorMul_tmul]
  change munnMul P (munnMul P X Y) Z - munnMul P X (munnMul P Y Z) = 0
  rw [munnMul_apply, munnMul_apply, munnMul_apply, munnMul_apply]
  simp only [Matrix.mul_assoc, sub_self]

end Munn
end Zpd
