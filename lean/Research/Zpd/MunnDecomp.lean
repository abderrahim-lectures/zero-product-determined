import Research.Zpd.MunnKernel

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

/-- Projection onto the `(i,l)` block `row_i X ⊗ col_l Y` of a tensor of
matrices. -/
noncomputable def blockProj (i l : Fin n) :
    (Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B) →ₗ[F]
      (V B n ⊗[F] V B n) :=
  TensorProduct.map (rowOf (F := F) (B := B) i) (colOf (F := F) (B := B) l)

@[simp]
lemma blockProj_tmul (i l : Fin n) (X Y : Matrix (Fin n) (Fin n) B) :
    blockProj (F := F) i l (X ⊗ₜ[F] Y) =
      rowOf (F := F) (B := B) i X ⊗ₜ[F] colOf (F := F) (B := B) l Y := by
  rw [blockProj, TensorProduct.map_tmul]

/-- Reassembly of a tensor of matrices from its row-column blocks. -/
noncomputable def decompMap :
    (Fin n × Fin n → V B n ⊗[F] V B n) →ₗ[F]
      (Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B) where
  toFun f := ∑ i : Fin n, ∑ l : Fin n,
    liftTensor (F := F) i l (f (i, l))
  map_add' f g := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- Block projection inverse to reassembly. -/
noncomputable def decompInv :
    (Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B) →ₗ[F]
      (Fin n × Fin n → V B n ⊗[F] V B n) where
  toFun T := fun p => blockProj (F := F) p.1 p.2 T
  map_add' T U := by
    funext p
    change blockProj (F := F) p.1 p.2 (T + U) =
      blockProj (F := F) p.1 p.2 T + blockProj (F := F) p.1 p.2 U
    rw [map_add]
  map_smul' c T := by
    funext p
    change blockProj (F := F) p.1 p.2 (c • T) =
      c • blockProj (F := F) p.1 p.2 T
    rw [map_smul]

lemma rowOf_rowMat_eq (i i' : Fin n) (x : V B n) :
    rowOf (F := F) (B := B) i (rowMat i' x) = if i = i' then x else 0 := by
  funext j
  change rowMat i' x i j = (if i = i' then x else 0) j
  rw [rowMat_apply]
  by_cases h : i = i'
  · rw [ite_eq_left h]
    simp only [h, ite_true]
  · rw [ite_eq_right h]
    simp only [h, ite_false, Pi.zero_apply]

lemma colOf_colMat_eq (l l' : Fin n) (y : V B n) :
    colOf (F := F) (B := B) l (colMat l' y) = if l = l' then y else 0 := by
  funext k
  change colMat l' y k l = (if l = l' then y else 0) k
  rw [colMat_apply]
  by_cases h : l = l'
  · rw [ite_eq_left h]
    simp only [← h, ite_true]
  · rw [ite_eq_right h]
    simp only [h, ite_false, Pi.zero_apply]

lemma blockProj_liftTensor (i l i' l' : Fin n)
    (T : V B n ⊗[F] V B n) :
    blockProj (F := F) i l (liftTensor (F := F) i' l' T) =
      if i = i' ∧ l = l' then T else 0 := by
  have hlin : (blockProj (F := F) i l).comp (liftTensor (F := F) i' l') =
      (if i = i' ∧ l = l' then (LinearMap.id : V B n ⊗[F] V B n →ₗ[F]
        V B n ⊗[F] V B n) else 0) := by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.comp_apply, liftTensor_tmul, blockProj_tmul,
      rowOf_rowMat_eq, colOf_colMat_eq]
    by_cases hi : i = i'
    · by_cases hl : l = l'
      · rw [ite_eq_left hi, ite_eq_left hl,
          ite_eq_left (show i = i' ∧ l = l' from ⟨hi, hl⟩)]
        rfl
      · rw [ite_eq_left hi, ite_eq_right hl, TensorProduct.tmul_zero,
          ite_eq_right (fun h : i = i' ∧ l = l' => hl h.2)]
        simp only [LinearMap.zero_apply]
    · rw [ite_eq_right hi, TensorProduct.zero_tmul,
        ite_eq_right (fun h : i = i' ∧ l = l' => hi h.1)]
      simp only [LinearMap.zero_apply]
  by_cases h : i = i' ∧ l = l'
  · rw [if_pos h]
    have hl := congrArg (fun L => L T) hlin
    rw [if_pos h] at hl
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hl
  · rw [if_neg h]
    have hl := congrArg (fun L => L T) hlin
    rw [if_neg h] at hl
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hl

end Munn
end Zpd

namespace Zpd
namespace Munn

universe u v
variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}

lemma decompInv_decompMap (f : Fin n × Fin n → V B n ⊗[F] V B n) :
    decompInv (F := F) (decompMap (F := F) f) = f := by
  funext p
  rcases p with ⟨i, l⟩
  change blockProj (F := F) i l
    (∑ x : Fin n, ∑ y : Fin n, liftTensor (F := F) x y (f (x, y))) = f (i, l)
  simp only [map_sum, blockProj_liftTensor]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single l]
    · rw [ite_eq_left (show i = i ∧ l = l from ⟨rfl, rfl⟩)]
    · intro l' _ hl'
      rw [ite_eq_right (fun h : i = i ∧ l = l' => hl' h.2.symm)]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro l' _
    rw [ite_eq_right (fun h : i = i' ∧ l = l' => hi' h.1.symm)]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma decompMap_decompInv
    (T : Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B) :
    decompMap (F := F) (decompInv (F := F) T) = T := by
  have hlin : (decompMap (F := F)).comp (decompInv (F := F)) =
      (LinearMap.id : (Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B) →ₗ[F]
        (Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B)) := by
    apply TensorProduct.ext'
    intro X Y
    change (∑ i : Fin n, ∑ l : Fin n,
      liftTensor (F := F) i l
        (blockProj (F := F) i l (X ⊗ₜ[F] Y))) = X ⊗ₜ[F] Y
    simp only [blockProj_tmul, liftTensor_tmul]
    conv_rhs => rw [← sum_rowMat_eq X, ← sum_colMat_eq Y]
    rw [TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum]
    change (∑ x : Fin n, ∑ x_1 : Fin n,
      rowMat x (fun j => X x j) ⊗ₜ[F] colMat x_1 (fun k => Y k x_1)) =
      ∑ x : Fin n, ∑ a : Fin n,
        (rowMat x fun j => X x j) ⊗ₜ[F] colMat a fun k => Y k a
    rfl
  have h := congrArg (fun L => L T) hlin
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h

/-- Linear equivalence between a tensor of matrices and its `n × n` row-column
blocks. -/
noncomputable def decompEquiv :
    (Fin n × Fin n → V B n ⊗[F] V B n) ≃ₗ[F]
      (Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B) where
  toLinearMap := decompMap (F := F)
  invFun := decompInv (F := F)
  left_inv := decompInv_decompMap (F := F)
  right_inv := decompMap_decompInv (F := F)

end Munn
end Zpd

namespace Zpd
namespace Munn

universe u v
variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}

/-- The product submodule of block families with all entries in `S`. -/
def piSubmodule (S : Submodule F (V B n ⊗[F] V B n)) :
    Submodule F (Fin n × Fin n → V B n ⊗[F] V B n) where
  carrier := {f | ∀ p, f p ∈ S}
  zero_mem' := by
    intro p
    rw [Pi.zero_apply]
    exact S.zero_mem
  add_mem' := by
    intro f g hf hg p
    rw [Pi.add_apply]
    exact S.add_mem (hf p) (hg p)
  smul_mem' := by
    intro c f hf p
    rw [Pi.smul_apply]
    exact Submodule.smul_mem _ c (hf p)

noncomputable def piSubmoduleEquiv (S : Submodule F (V B n ⊗[F] V B n)) :
    piSubmodule (F := F) S ≃ₗ[F] (Fin n × Fin n → S) where
  toFun f p := ⟨f.1 p, f.2 p⟩
  invFun g := ⟨fun p => (g p : V B n ⊗[F] V B n), by
    intro p
    exact (g p).2⟩
  map_add' f g := by
    funext p
    rfl
  map_smul' c f := by
    funext p
    rfl
  left_inv f := by
    apply Subtype.ext
    rfl
  right_inv g := by
    funext p
    rfl

lemma finrank_piSubmodule [FiniteDimensional F B]
    (S : Submodule F (V B n ⊗[F] V B n)) :
    Module.finrank F ↥(piSubmodule (F := F) S) =
      n ^ 2 * Module.finrank F ↥S := by
  haveI : Module.Free F ↥S := Module.Free.of_divisionRing F ↥S
  rw [(piSubmoduleEquiv (F := F) S).finrank_eq]
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

lemma finrank_map_equiv {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (e : M ≃ₗ[F] N) (S : Submodule F M) :
    Module.finrank F ↥(Submodule.map e.toLinearMap S) =
      Module.finrank F ↥S := by
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective S).finrank_eq.symm

/-- `Z₂(A)` for the Munn algebra `A = M(B,P)`. -/
noncomputable def Z2A (P : Matrix (Fin n) (Fin n) B) :
    Submodule F (Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B) :=
  Z2 (munnBilin (F := F) P)

/-- `T(A)` (balanced tensor span) for the Munn algebra `A = M(B,P)`. -/
noncomputable def TA (P : Matrix (Fin n) (Fin n) B) :
    Submodule F (Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B) :=
  Submodule.span F
    {t | ∃ X Y Z : Matrix (Fin n) (Fin n) B,
      t = (munnBilin (F := F) P X Y) ⊗ₜ[F] Z -
        X ⊗ₜ[F] (munnBilin (F := F) P Y Z)}

lemma Z2A_eq_map (P : Matrix (Fin n) (Fin n) B) :
    Z2A (F := F) P =
      Submodule.map (decompEquiv (F := F)).toLinearMap
        (piSubmodule (F := F) (Z2FP (F := F) P)) := by
  apply le_antisymm
  · rw [Z2A, Z2, Submodule.span_le]
    rintro t ⟨X, Y, hXY, rfl⟩
    change munnBilin (F := F) P X Y = 0 at hXY
    apply Submodule.mem_map.mpr
    refine ⟨decompInv (F := F) (X ⊗ₜ[F] Y), ?_, ?_⟩
    · intro p
      rcases p with ⟨i, l⟩
      change blockProj (F := F) i l (X ⊗ₜ[F] Y) ∈ Z2FP (F := F) P
      rw [blockProj_tmul]
      apply tmul_mem_Z2FP
      have hentry0 : munnMul P X Y i l = 0 := by
        change munnBilin (F := F) P X Y i l = 0
        exact congrFun (congrFun hXY i) l
      rw [munn_entry_eq_FP (F := F) P X Y i l] at hentry0
      exact hentry0
    · exact decompMap_decompInv (F := F) (X ⊗ₜ[F] Y)
  · rintro t ⟨f, hf, rfl⟩
    change decompMap (F := F) f ∈ Z2 (munnBilin (F := F) P)
    have hlift_mem : ∀ (i l : Fin n),
        liftTensor (F := F) i l (f (i, l)) ∈ Z2 (munnBilin (F := F) P) := by
      intro i l
      change liftTensor (F := F) i l (f (i, l)) ∈ Z2 (munnBilin (F := F) P)
      refine Submodule.span_induction
        (p := fun s _ => liftTensor (F := F) i l s ∈ Z2 (munnBilin (F := F) P))
        ?_ ?_ ?_ ?_ (hf (i, l))
      · intro s hs
        rcases hs with ⟨x, y, hxy, rfl⟩
        rw [liftTensor_tmul]
        apply tmul_mem_Z2
        change munnMul P (rowMat i x) (colMat l y) = 0
        rw [munnMul_apply, rowMat_mul_colMat_eq_cellMat (F := F) i l x y P]
        ext a b
        rw [Matrix.zero_apply, Matrix.of_apply]
        by_cases h : a = i ∧ b = l
        · rw [ite_eq_left h, hxy]
        · rw [ite_eq_right h]
      · rw [map_zero]
        exact Submodule.zero_mem _
      · intro s1 s2 _ _ ih1 ih2
        rw [map_add]
        exact Submodule.add_mem _ ih1 ih2
      · intro c s _ ih
        rw [map_smul]
        exact Submodule.smul_mem _ c ih
    change (∑ i : Fin n, ∑ l : Fin n,
      liftTensor (F := F) i l (f (i, l))) ∈ Z2 (munnBilin (F := F) P)
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro l _
    exact hlift_mem i l

end Munn
end Zpd

namespace Zpd
namespace Munn

universe u v
variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}
include F

lemma rowMat_munnMul (P : Matrix (Fin n) (Fin n) B) (i : Fin n)
    (u : V B n) (M : Matrix (Fin n) (Fin n) B) :
    munnMul P (rowMat i u) M = rowMat i (rowMul (rowMul u P) M) := by
  ext a b
  rw [rowMat_apply]
  by_cases ha : a = i
  · rw [ha, ite_eq_left rfl]
    change munnMul P (rowMat i u) M i b = rowMul (rowMul u P) M b
    rw [munn_entry_eq_FP (F := F) P (rowMat i u) M i b]
    have hvec : (fun j => rowMat i u i j) = u := by
      funext j
      rw [rowMat_apply, ite_eq_left rfl]
    rw [hvec]
    change FP (F := F) P u (fun k => M k b) = rowMul (rowMul u P) M b
    simp only [FP_apply, rowMul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  · rw [ite_eq_right ha]
    rw [munn_entry_eq_FP (F := F) P (rowMat i u) M a b]
    have hrowzero : (fun j => rowMat i u a j) = 0 := by
      funext j
      rw [rowMat_apply, ite_eq_right ha]
      rfl
    rw [hrowzero, FP_apply]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]

lemma munnMul_colMat (P : Matrix (Fin n) (Fin n) B)
    (M : Matrix (Fin n) (Fin n) B) (l : Fin n) (v : V B n) :
    munnMul P M (colMat l v) = colMat l (matVecMul (M * P) v) := by
  ext a b
  rw [colMat_apply]
  by_cases hb : b = l
  · rw [hb, ite_eq_left rfl]
    change munnMul P M (colMat l v) a l = matVecMul (M * P) v a
    rw [munn_entry_eq_FP (F := F) P M (colMat l v) a l]
    have hvec : (fun k => colMat l v k l) = v := by
      funext k
      rw [colMat_apply, ite_eq_left rfl]
    rw [hvec]
    change FP (F := F) P (fun j => M a j) v = matVecMul (M * P) v a
    rw [FP_apply, matVecMul]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  · rw [ite_eq_right hb]
    rw [munn_entry_eq_FP (F := F) P M (colMat l v) a b]
    have hcolzero : (fun k => colMat l v k b) = 0 := by
      funext k
      rw [colMat_apply, ite_eq_right hb]
      rfl
    rw [hcolzero, FP_apply]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]

end Munn
end Zpd

namespace Zpd
namespace Munn

universe u v
variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}

lemma TA_eq_map (P : Matrix (Fin n) (Fin n) B) :
    TA (F := F) P =
      Submodule.map (decompEquiv (F := F)).toLinearMap
        (piSubmodule (F := F) (TFP (F := F) P)) := by
  apply le_antisymm
  · rw [TA, Submodule.span_le]
    rintro t ⟨X, Y, Z, rfl⟩
    apply Submodule.mem_map.mpr
    refine ⟨decompInv (F := F)
      ((munnBilin (F := F) P X Y) ⊗ₜ[F] Z -
        X ⊗ₜ[F] (munnBilin (F := F) P Y Z)), ?_, ?_⟩
    · intro p
      rcases p with ⟨i, l⟩
      change blockProj (F := F) i l
        ((munnBilin (F := F) P X Y) ⊗ₜ[F] Z -
          X ⊗ₜ[F] (munnBilin (F := F) P Y Z)) ∈ TFP (F := F) P
      rw [map_sub, blockProj_tmul, blockProj_tmul]
      rw [show munnBilin (F := F) P X Y = munnMul P X Y from rfl]
      rw [show munnBilin (F := F) P Y Z = munnMul P Y Z from rfl]
      rw [rowOf_munnMul, colOf_munnMul]
      exact Submodule.subset_span
        ⟨rowOf (F := F) (B := B) i X, colOf (F := F) (B := B) l Z, Y, rfl⟩
    · exact decompMap_decompInv (F := F) _
  · rintro t ⟨f, hf, rfl⟩
    change decompMap (F := F) f ∈ TA (F := F) P
    have hlift_mem : ∀ (i l : Fin n),
        liftTensor (F := F) i l (f (i, l)) ∈ TA (F := F) P := by
      intro i l
      change liftTensor (F := F) i l (f (i, l)) ∈ TA (F := F) P
      refine Submodule.span_induction
        (p := fun s _ => liftTensor (F := F) i l s ∈ TA (F := F) P)
        ?_ ?_ ?_ ?_ (hf (i, l))
      · intro s hs
        rcases hs with ⟨u, v, Y, rfl⟩
        rw [map_sub, liftTensor_tmul, liftTensor_tmul]
        refine Submodule.subset_span ⟨rowMat i u, Y, colMat l v, ?_⟩
        simp only [munnBilin_apply]
        change rowMat i (rowMul (rowMul u P) Y) ⊗ₜ[F] colMat l v -
            rowMat i u ⊗ₜ[F] colMat l (matVecMul (Y * P) v) =
          munnMul P (rowMat i u) Y ⊗ₜ[F] colMat l v -
            rowMat i u ⊗ₜ[F] munnMul P Y (colMat l v)
        rw [← rowMat_munnMul (F := F) P i u Y,
          ← munnMul_colMat (F := F) P Y l v]
      · rw [map_zero]
        exact Submodule.zero_mem _
      · intro s1 s2 _ _ ih1 ih2
        rw [map_add]
        exact Submodule.add_mem _ ih1 ih2
      · intro c s _ ih
        rw [map_smul]
        exact Submodule.smul_mem _ c ih
    change (∑ i : Fin n, ∑ l : Fin n,
      liftTensor (F := F) i l (f (i, l))) ∈ TA (F := F) P
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro l _
    exact hlift_mem i l

end Munn
end Zpd

namespace Zpd
namespace Munn

universe u v
variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}

lemma finrank_Z2A [FiniteDimensional F B] (P : Matrix (Fin n) (Fin n) B) :
    Module.finrank F ↥(Z2A (F := F) P) =
      n ^ 2 * Module.finrank F ↥(Z2FP (F := F) P) := by
  rw [Z2A_eq_map]
  rw [finrank_map_equiv]
  exact finrank_piSubmodule (F := F) (Z2FP (F := F) P)

lemma finrank_TA [FiniteDimensional F B] (P : Matrix (Fin n) (Fin n) B) :
    Module.finrank F ↥(TA (F := F) P) =
      n ^ 2 * Module.finrank F ↥(TFP (F := F) P) := by
  rw [TA_eq_map]
  rw [finrank_map_equiv]
  exact finrank_piSubmodule (F := F) (TFP (F := F) P)

/-- Elementary arithmetic identity used in the displayed defect formulas. -/
lemma nat_mul_sub_formula (a x k : ℕ) (hk : k ≤ x) :
    a * x - a * (x - k) = a * k := by
  have hx : x = (x - k) + k := (Nat.sub_add_cancel hk).symm
  calc a * x - a * (x - k)
      = a * ((x - k) + k) - a * (x - k) := by rw [← hx]
    _ = (a * (x - k) + a * k) - a * (x - k) := by rw [Nat.mul_add]
    _ = a * k := Nat.add_sub_cancel_left _ _

/-- Theorem `thm:defect-formulas`: dimension formulas for `Z₂(A)`, `T(A)`
and the lifted defect identity. -/
theorem thm_defect_formulas [FiniteDimensional F B] (hn : 0 < n)
    (P : Matrix (Fin n) (Fin n) B) :
    Module.finrank F ↥(Z2A (F := F) P) =
      (n ^ 2 * Module.finrank F B) ^ 2 -
        n ^ 2 * ((n * Module.finrank F B) ^ 2 -
          Module.finrank F ↥(Z2FP (F := F) P)) ∧
    Module.finrank F ↥(TA (F := F) P) =
      (n ^ 2 * Module.finrank F B) ^ 2 -
        n ^ 2 * ((n * Module.finrank F B) ^ 2 -
          Module.finrank F ↥(TFP (F := F) P)) ∧
    Module.finrank F ↥(LinearMap.ker (munnTensorMul (F := F) P)) -
        Module.finrank F ↥(Z2A (F := F) P) =
      n ^ 2 * (Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) -
        Module.finrank F ↥(Z2FP (F := F) P)) ∧
    (IsMunnZPD (F := F) P ↔
      Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) -
        Module.finrank F ↥(Z2FP (F := F) P) = 0) := by
  have hkern := thm_kernel_formulas (F := F) (B := B) (n := n) P
  rcases hkern with ⟨hRange, hRangeA, hkerV, hkerA⟩
  have hZ2 := finrank_Z2A (F := F) P
  have hTA := finrank_TA (F := F) P
  let M := Module.finrank F B
  let d := Module.finrank F ↥(IdealOfP (F := F) P)
  let k := Module.finrank F ↥(Z2FP (F := F) P)
  let kT := Module.finrank F ↥(TFP (F := F) P)
  let X := (n * M) ^ 2
  have hdimV : Module.finrank F (V B n ⊗[F] V B n) = X := by
    rw [Module.finrank_tensorProduct,
      finrank_V_space (F := F) (B := B) (n := n)]
    ring
  have hmulSq : (n ^ 2 * M) ^ 2 = n ^ 2 * X := by
    change (n ^ 2 * Module.finrank F B) ^ 2 =
      n ^ 2 * (n * Module.finrank F B) ^ 2
    ring
  have hkX : k ≤ X := by
    have hleker : k ≤ Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) :=
      Submodule.finrank_mono (Z2FP_le_ker_tensorFP P)
    have hkerX : Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) ≤ X := by
      rw [← hdimV]
      have hrn := LinearMap.finrank_range_add_finrank_ker (tensorFP (F := F) P)
      rw [← hrn]
      exact Nat.le_add_left _ _
    exact hleker.trans hkerX
  have hTX : kT ≤ X := by
    have hleker : kT ≤ Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) :=
      Submodule.finrank_mono (TFP_le_ker_tensorFP P)
    have hkerX : Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) ≤ X := by
      rw [← hdimV]
      have hrn := LinearMap.finrank_range_add_finrank_ker (tensorFP (F := F) P)
      rw [← hrn]
      exact Nat.le_add_left _ _
    exact hleker.trans hkerX
  have hZ2eq : Module.finrank F ↥(Z2A (F := F) P) = n ^ 2 * k := by
    rw [hZ2]
  have hTAeq : Module.finrank F ↥(TA (F := F) P) = n ^ 2 * kT := by
    rw [hTA]
  have hZ2formula : Module.finrank F ↥(Z2A (F := F) P) =
      (n ^ 2 * Module.finrank F B) ^ 2 -
        n ^ 2 * ((n * Module.finrank F B) ^ 2 -
          Module.finrank F ↥(Z2FP (F := F) P)) := by
    rw [hZ2eq]
    change n ^ 2 * k = (n ^ 2 * M) ^ 2 - n ^ 2 * (X - k)
    rw [hmulSq]
    exact (nat_mul_sub_formula (n ^ 2) X k hkX).symm
  have hTAformula : Module.finrank F ↥(TA (F := F) P) =
      (n ^ 2 * Module.finrank F B) ^ 2 -
        n ^ 2 * ((n * Module.finrank F B) ^ 2 -
          Module.finrank F ↥(TFP (F := F) P)) := by
    rw [hTAeq]
    change n ^ 2 * kT = (n ^ 2 * M) ^ 2 - n ^ 2 * (X - kT)
    rw [hmulSq]
    exact (nat_mul_sub_formula (n ^ 2) X kT hTX).symm
  have hkerAeq : Module.finrank F ↥(LinearMap.ker (munnTensorMul (F := F) P)) =
      n ^ 2 * (X - d) := by
    rw [hkerA]
    change (n ^ 2 * M) ^ 2 - n ^ 2 * d = n ^ 2 * (X - d)
    rw [hmulSq, ← Nat.mul_sub_left_distrib (n ^ 2) X d]
  have hkerVeq : Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) = X - d := by
    rw [hkerV]
  have hk_le_Xd : k ≤ X - d := by
    have hleker : k ≤ Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) :=
      Submodule.finrank_mono (Z2FP_le_ker_tensorFP P)
    rwa [hkerVeq] at hleker
  have hdefect : Module.finrank F ↥(LinearMap.ker (munnTensorMul (F := F) P)) -
        Module.finrank F ↥(Z2A (F := F) P) =
      n ^ 2 * (Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) -
        Module.finrank F ↥(Z2FP (F := F) P)) := by
    rw [hkerAeq, hZ2eq, hkerVeq]
    change n ^ 2 * (X - d) - n ^ 2 * k = n ^ 2 * ((X - d) - k)
    rw [← Nat.mul_sub_left_distrib (n ^ 2) (X - d) k]
  have hzpd_iff : IsMunnZPD (F := F) P ↔
      Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) -
        Module.finrank F ↥(Z2FP (F := F) P) = 0 := by
    rw [thm_reduction (F := F) (B := B) (n := n) hn P]
    constructor
    · intro hEq
      rw [hEq, Nat.sub_self]
    · intro hsub
      have hle : Module.finrank F ↥(Z2FP (F := F) P) ≤
          Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) :=
        Submodule.finrank_mono (Z2FP_le_ker_tensorFP P)
      have hkerle : Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) ≤
          Module.finrank F ↥(Z2FP (F := F) P) :=
        Nat.sub_eq_zero_iff_le.mp hsub
      have hfin : Module.finrank F ↥(Z2FP (F := F) P) =
          Module.finrank F ↥(LinearMap.ker (tensorFP (F := F) P)) :=
        le_antisymm hle hkerle
      exact (Submodule.eq_of_le_of_finrank_eq (Z2FP_le_ker_tensorFP P) hfin).symm
  exact ⟨hZ2formula, hTAformula, hdefect, hzpd_iff⟩

end Munn
end Zpd
