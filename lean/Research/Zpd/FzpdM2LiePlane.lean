import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2SwarmWitness
import Research.Zpd.FzpdM2LieBoundary
import Mathlib.Data.Fintype.Card

/-!
# The characteristic-two Lie plane: classification and projective count

This module proves `thm:lie-plane` and `cor:lie-count` from the paper.
The negative direction is the explicit witness of `FzpdM2SwarmWitness`; the
three boundary points are positive via the bit certificates of
`FzpdM2LieBoundary`.
-/

open scoped BigOperators
open Zpd.FzpdM2 Zpd.FZPDM2.PaperBits Zpd.FZPDM2.LieBoundary

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.LiePlane

variable {F : Type*} [Field F]

lemma char2_neg (x : F) [CharP F 2] : -x = x := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hx : x + x = 0 := by
    calc x + x = (2 : F) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  calc -x = x - (x + x) := by ring
    _ = x - 0 := by rw [hx]
    _ = x := by ring

lemma lieAlpha_scale_left [CharP F 2] (a b : F) (ha : a ≠ 0) :
    lieAlpha a b = a • (lieAlpha (F := F) 1 (a⁻¹ * b)) := by
  funext i
  fin_cases i <;>
    simp [lieAlpha, smul_eq_mul] <;>
    field_simp [ha] <;> ring

lemma lieAlpha_zero_left (b : F) :
    lieAlpha (F := F) 0 b = b • lieAlpha (F := F) 0 1 := by
  funext i
  fin_cases i <;> simp [lieAlpha, smul_eq_mul]

lemma lieAlpha_zero_right (a : F) :
    lieAlpha (F := F) a 0 = a • lieAlpha (F := F) 1 0 := by
  funext i
  fin_cases i <;> simp [lieAlpha, smul_eq_mul]

lemma lieAlpha_diag_scale (a : F) [CharP F 2] :
    lieAlpha (F := F) a a = a • lieAlpha (F := F) 1 1 := by
  funext i
  have h11 : (1 : F) + 1 = 0 := by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have hone : (1 : F) + 1 = (2 : F) := by norm_num
    rw [hone, h2]
  have ha2 : a + a = 0 := by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc a + a = (2 : F) * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  fin_cases i <;> simp [lieAlpha, smul_eq_mul, h11, ha2]

lemma add_self_char2 [CharP F 2] (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  calc x + x = (2 : F) * x := by ring
    _ = 0 := by rw [h2, zero_mul]

lemma neg_eq_self_char2 [CharP F 2] (x : F) : -x = x := by
  calc -x = x - (x + x) := by ring
    _ = x := by rw [add_self_char2 x, sub_zero]

lemma one_add_one_char2 [CharP F 2] : (1 : F) + 1 = 0 :=
  add_self_char2 (1 : F)

lemma one_add_ne_zero_of_ne_one_char2 [CharP F 2] {t : F} (ht : t ≠ 1) :
    (1 : F) + t ≠ 0 := by
  intro h
  have h1 : (1 : F) = -t := eq_neg_of_add_eq_zero_left h
  rw [neg_eq_self_char2] at h1
  exact ht h1.symm

lemma memLiePlane_lieAlpha {a b : F} (h : a ≠ 0 ∨ b ≠ 0) :
    MemLiePlane (lieAlpha (F := F) a b) := by
  unfold MemLiePlane
  exact ⟨a, b, h, rfl⟩

lemma memLiePlane_eq_lieAlpha_coords {α : P3c F} (h : MemLiePlane α) :
    α = lieAlpha (α 0) (α 1) := by
  unfold MemLiePlane at h
  rcases h with ⟨a, b, _, hα⟩
  have h0 : lieAlpha (F := F) a b 0 = a := by
    simp [lieAlpha]
  have h1 : lieAlpha (F := F) a b 1 = b := by
    simp [lieAlpha]
  rw [hα, h0, h1]

lemma memLiePlane_coord_ne_zero {α : P3c F} (h : MemLiePlane α) :
    α 0 ≠ 0 ∨ α 1 ≠ 0 := by
  unfold MemLiePlane at h
  rcases h with ⟨a, b, hab, hα⟩
  have h0 : α 0 = a := by
    rw [hα]
    simp [lieAlpha]
  have h1 : α 1 = b := by
    rw [hα]
    simp [lieAlpha]
  rcases hab with ha | hb
  · left; rwa [h0]
  · right; rwa [h1]

/-- `lieAlpha 1 0 = traceZeroAlpha 1 0 1 0` in characteristic two. -/
lemma lieAlpha_10_eq_traceZero [CharP F 2] :
    lieAlpha (F := F) 1 0 = traceZeroAlpha (F := F) 1 0 1 0 := by
  funext i
  fin_cases i <;>
    simp only [lieAlpha, traceZeroAlpha, neg_eq_self_char2, sub_eq_add_neg,
      sub_zero, zero_sub, add_zero, zero_add, one_add_one_char2,
      Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val]

/-- `lieAlpha 0 1 = traceZeroAlpha 0 1 1 1` in characteristic two. -/
lemma lieAlpha_01_eq_traceZero [CharP F 2] :
    lieAlpha (F := F) 0 1 = traceZeroAlpha (F := F) 0 1 1 1 := by
  funext i
  fin_cases i <;>
    simp only [lieAlpha, traceZeroAlpha, neg_eq_self_char2, sub_eq_add_neg,
      sub_zero, zero_sub, add_zero, zero_add, one_add_one_char2,
      Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val]
lemma lieAlpha_11_eq_traceZero [CharP F 2] :
    lieAlpha (F := F) 1 1 = traceZeroAlpha (F := F) 1 1 0 1 := by
  funext i
  fin_cases i <;>
    simp only [lieAlpha, traceZeroAlpha, neg_eq_self_char2, sub_eq_add_neg,
      sub_zero, zero_sub, add_zero, zero_add, one_add_one_char2,
      Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val]

/-- The coefficient vector of the `10` boundary certificate is `lieAlpha 1 0`. -/
lemma coeffOfBits_coeff10 [CharP F 2] :
    coeffOfBits (F := F) coeff10 = lieAlpha (F := F) 1 0 := by
  funext i
  fin_cases i <;>
    simp only [coeffOfBits, bitF, coeff10, lieAlpha, ite_true, ite_false,
      eq_self_iff_true, Bool.false_eq_true, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val]

/-- The coefficient vector of the `01` boundary certificate is `lieAlpha 0 1`. -/
lemma coeffOfBits_coeff01 [CharP F 2] :
    coeffOfBits (F := F) coeff01 = lieAlpha (F := F) 0 1 := by
  funext i
  fin_cases i <;>
    simp only [coeffOfBits, bitF, coeff01, lieAlpha, ite_true, ite_false,
      eq_self_iff_true, Bool.false_eq_true, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val]

/-- The coefficient vector of the `11` boundary certificate is `lieAlpha 1 1`. -/
lemma coeffOfBits_coeff11 [CharP F 2] :
    coeffOfBits (F := F) coeff11 = lieAlpha (F := F) 1 1 := by
  funext i
  fin_cases i <;>
    simp only [coeffOfBits, bitF, coeff11, lieAlpha, one_add_one_char2, ite_true,
      ite_false, eq_self_iff_true, Bool.false_eq_true, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val]

/-- The image rank of a nonzero trace-zero form is `3`. -/
lemma rf_eq_three_of_traceZero (A B C D : F)
    (hne : traceZeroAlpha (F := F) A B C D ≠ 0) :
    Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3
      (Zpd.FzpdM2.coeffP3 (traceZeroAlpha (F := F) A B C D))) = 3 := by
  rw [Zpd.FZPDM2.rf]
  change Module.finrank F (Zpd.FZPDM2.rangeSpan
    (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3
      (traceZeroAlpha (F := F) A B C D)))) = 3
  rw [Zpd.FZPDM2.PaperDeg3.rangeSpan_traceZero_eq_traceKer (F := F) A B C D hne,
    Zpd.FZPDM2.PaperDeg3.finrank_traceKer (F := F)]

/-- Boundary point `alpha(1,0)` of the Lie plane is `f`-zpd over every field of
characteristic two, by the triangular bit certificate `triCheck10_true`. -/
theorem boundary10_isFZPD3 (F : Type*) [Field F] [CharP F 2] :
    Zpd.FzpdM2.IsFZPD3 (Zpd.FzpdM2.lieAlpha (F := F) 1 0) := by
  have hspec := triangular_of_triCheck (z0 := z0_10) (z1 := z1_10)
    (z2 := z2_10) (piv := pivBit_10) triCheck10_true
  have hzero : ∀ i : Fin 61,
      evalBit3 coeff10 (ZOf z0_10 z1_10 z2_10 i) = zeroBit :=
    evalBit3_eq_zero_of_zeroCheck (c := coeff10) zeroCheck10_true
  have hne : traceZeroAlpha (F := F) 1 0 1 0 ≠ 0 := by
    intro h
    exact one_ne_zero ((Zpd.FZPDM2.PaperDeg3.traceZeroAlpha_eq_zero_iff (F := F) 1 0 1 0).mp h).1
  have hrf : Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3
      (Zpd.FzpdM2.coeffP3 (coeffOfBits (F := F) coeff10))) = 3 := by
    rw [coeffOfBits_coeff10, lieAlpha_10_eq_traceZero]
    exact rf_eq_three_of_traceZero (F := F) 1 0 1 0 hne
  have hcert : Zpd.FzpdM2.IsFZPD3 (coeffOfBits (F := F) coeff10) :=
    isFZPD3_of_triangularCertificate (F := F)
      coeff10 z0_10 z1_10 z2_10 pivBit_10 hzero hspec.2 hspec.1
      (by rw [hrf])
  rwa [coeffOfBits_coeff10] at hcert

/-- Boundary point `alpha(0,1)` of the Lie plane is `f`-zpd over every field of
characteristic two, by the triangular bit certificate `triCheck01_true`. -/
theorem boundary01_isFZPD3 (F : Type*) [Field F] [CharP F 2] :
    Zpd.FzpdM2.IsFZPD3 (Zpd.FzpdM2.lieAlpha (F := F) 0 1) := by
  have hspec := triangular_of_triCheck (z0 := z0_01) (z1 := z1_01)
    (z2 := z2_01) (piv := pivBit_01) triCheck01_true
  have hzero : ∀ i : Fin 61,
      evalBit3 coeff01 (ZOf z0_01 z1_01 z2_01 i) = zeroBit :=
    evalBit3_eq_zero_of_zeroCheck (c := coeff01) zeroCheck01_true
  have hne : traceZeroAlpha (F := F) 0 1 1 1 ≠ 0 := by
    intro h
    exact one_ne_zero ((Zpd.FZPDM2.PaperDeg3.traceZeroAlpha_eq_zero_iff (F := F) 0 1 1 1).mp h).2.1
  have hrf : Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3
      (Zpd.FzpdM2.coeffP3 (coeffOfBits (F := F) coeff01))) = 3 := by
    rw [coeffOfBits_coeff01, lieAlpha_01_eq_traceZero]
    exact rf_eq_three_of_traceZero (F := F) 0 1 1 1 hne
  have hcert : Zpd.FzpdM2.IsFZPD3 (coeffOfBits (F := F) coeff01) :=
    isFZPD3_of_triangularCertificate (F := F)
      coeff01 z0_01 z1_01 z2_01 pivBit_01 hzero hspec.2 hspec.1
      (by rw [hrf])
  rwa [coeffOfBits_coeff01] at hcert

/-- Boundary point `alpha(1,1)` of the Lie plane is `f`-zpd over every field of
characteristic two, by the triangular bit certificate `triCheck11_true`. -/
theorem boundary11_isFZPD3 (F : Type*) [Field F] [CharP F 2] :
    Zpd.FzpdM2.IsFZPD3 (Zpd.FzpdM2.lieAlpha (F := F) 1 1) := by
  have hspec := triangular_of_triCheck (z0 := z0_11) (z1 := z1_11)
    (z2 := z2_11) (piv := pivBit_11) triCheck11_true
  have hzero : ∀ i : Fin 61,
      evalBit3 coeff11 (ZOf z0_11 z1_11 z2_11 i) = zeroBit :=
    evalBit3_eq_zero_of_zeroCheck (c := coeff11) zeroCheck11_true
  have hne : traceZeroAlpha (F := F) 1 1 0 1 ≠ 0 := by
    intro h
    exact one_ne_zero ((Zpd.FZPDM2.PaperDeg3.traceZeroAlpha_eq_zero_iff (F := F) 1 1 0 1).mp h).1
  have hrf : Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3
      (Zpd.FzpdM2.coeffP3 (coeffOfBits (F := F) coeff11))) = 3 := by
    rw [coeffOfBits_coeff11, lieAlpha_11_eq_traceZero]
    exact rf_eq_three_of_traceZero (F := F) 1 1 0 1 hne
  have hcert : Zpd.FzpdM2.IsFZPD3 (coeffOfBits (F := F) coeff11) :=
    isFZPD3_of_triangularCertificate (F := F)
      coeff11 z0_11 z1_11 z2_11 pivBit_11 hzero hspec.2 hspec.1
      (by rw [hrf])
  rwa [coeffOfBits_coeff11] at hcert

/-- Theorem `thm:lie-plane` of the paper. -/
theorem paper_thm_lie_plane : Zpd.FzpdM2.Statement_lie_plane := by
  intro F _ _ a b hneq
  constructor
  · intro hneg
    by_cases ha : a = 0
    · subst ha
      rcases hneq with h | h
      · exact absurd rfl h
      · have hb : b ≠ 0 := h
        have hpos : IsFZPD3 (lieAlpha (F := F) 0 b) := by
          rw [lieAlpha_zero_left b]
          exact (Zpd.FZPDM2.Witness.isFZPD3_smul_iff hb _).mpr
            (boundary01_isFZPD3 F)
        exact absurd hpos hneg
    · by_cases hb : b = 0
      · subst hb
        have hpos : IsFZPD3 (lieAlpha (F := F) a 0) := by
          rw [lieAlpha_zero_right a]
          exact (Zpd.FZPDM2.Witness.isFZPD3_smul_iff ha _).mpr
            (boundary10_isFZPD3 F)
        exact absurd hpos hneg
      · by_cases hab : a + b = 0
        · have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
          have haa : a + a = 0 := by
            calc a + a = (2 : F) * a := by ring
              _ = 0 := by rw [h2, zero_mul]
          have hba : b + a = 0 := by rw [add_comm]; exact hab
          have hba_eq : b = a := by
            calc b = b + (a + a) := by rw [haa, add_zero]
              _ = (b + a) + a := by ring
              _ = a := by rw [hba, zero_add]
          have hpos : IsFZPD3 (lieAlpha (F := F) a b) := by
            rw [hba_eq]
            rw [lieAlpha_diag_scale a]
            exact (Zpd.FZPDM2.Witness.isFZPD3_smul_iff ha _).mpr
              (boundary11_isFZPD3 F)
          exact absurd hpos hneg
        · exact ⟨ha, hb, hab⟩
  · rintro ⟨ha, hb, hab⟩
    exact Zpd.FZPDM2.Witness.not_isFZPD3_lieAlpha ha hb hab

/-- Parametrisation of projective negative points in the Lie plane by
`t ∈ F \ {0,1}`. -/
noncomputable def lieParamsEquiv [CharP F 2] :
    { t : F // t ≠ 0 ∧ t ≠ 1 } ≃
      { x : Quotient (projSetoid3 F) //
        ∃ α : P3c F, MemLiePlane α ∧ Quotient.mk (projSetoid3 F) α = x ∧
          ¬ IsFZPD3 α } where
  toFun t := by
    refine ⟨Quotient.mk (projSetoid3 F) (lieAlpha (F := F) 1 t.val), ?_⟩
    refine ⟨lieAlpha 1 t.val, ?_, rfl, ?_⟩
    · exact memLiePlane_lieAlpha (a := (1 : F)) (b := t.val) (Or.inl one_ne_zero)
    · apply Zpd.FZPDM2.Witness.not_isFZPD3_lieAlpha one_ne_zero t.2.1
      exact one_add_ne_zero_of_ne_one_char2 t.2.2
  invFun x := by
    classical
    let α := Classical.choose x.2
    have hspec := Classical.choose_spec x.2
    let a : F := α 0
    let b : F := α 1
    have hαeq : α = lieAlpha (F := F) a b :=
      memLiePlane_eq_lieAlpha_coords hspec.1
    have hneg : ¬ IsFZPD3 α := hspec.2.2
    have hneg' : ¬ IsFZPD3 (lieAlpha (F := F) a b) := by
      rw [← hαeq]
      exact hneg
    have hab : a ≠ 0 ∨ b ≠ 0 := memLiePlane_coord_ne_zero hspec.1
    have allne : a ≠ 0 ∧ b ≠ 0 ∧ a + b ≠ 0 :=
      (paper_thm_lie_plane (F := F) a b hab).mp hneg'
    refine ⟨a⁻¹ * b, ?_, ?_⟩
    · exact mul_ne_zero (inv_ne_zero allne.1) allne.2.1
    · intro h
      apply allne.2.2
      have hb_eq : b = a := by
        have h2 := congrArg (fun z : F => a * z) h
        rw [← mul_assoc, mul_inv_cancel₀ allne.1, one_mul, mul_one] at h2
        exact h2
      rw [hb_eq]
      exact add_self_char2 a
  left_inv t := by
    dsimp only
    -- compute `b/a` from the chosen representative of the image quotient
    rcases t with ⟨t, ht0, ht1⟩
    dsimp only
    apply Subtype.ext
    dsimp only
    let x := Quotient.mk (projSetoid3 F) (lieAlpha (F := F) 1 t)
    -- unfold invFun on the constructed point
    -- use quotient equality directly
    set α := Classical.choose (show ∃ α : P3c F, MemLiePlane α ∧
      Quotient.mk (projSetoid3 F) α = x ∧ ¬ IsFZPD3 α from by
        refine ⟨lieAlpha 1 t, ?_, rfl, ?_⟩
        · exact memLiePlane_lieAlpha (a := (1 : F)) (b := t) (Or.inl one_ne_zero)
        · exact Zpd.FZPDM2.Witness.not_isFZPD3_lieAlpha one_ne_zero ht0
            (one_add_ne_zero_of_ne_one_char2 ht1))
    have hspec := Classical.choose_spec (show ∃ α : P3c F, MemLiePlane α ∧
      Quotient.mk (projSetoid3 F) α = x ∧ ¬ IsFZPD3 α from by
        refine ⟨lieAlpha 1 t, ?_, rfl, ?_⟩
        · exact memLiePlane_lieAlpha (a := (1 : F)) (b := t) (Or.inl one_ne_zero)
        · exact Zpd.FZPDM2.Witness.not_isFZPD3_lieAlpha one_ne_zero ht0
            (one_add_ne_zero_of_ne_one_char2 ht1))
    rcases hspec.1 with ⟨a, b, hab, hα⟩
    have hα0 : α 0 = a := by
      dsimp only [α]
      rw [hα]
      simp [lieAlpha]
    have hα1 : α 1 = b := by
      dsimp only [α]
      rw [hα]
      simp [lieAlpha]
    have hq : Quotient.mk (projSetoid3 F) (lieAlpha (F := F) a b) =
        Quotient.mk (projSetoid3 F) (lieAlpha (F := F) 1 t) := by
      rw [← hα, hspec.2.1]
    have hrel := Quotient.exact hq
    rcases hrel with ⟨c, hc, hrel⟩
    -- hrel : lieAlpha 1 t = c • lieAlpha a b
    have hcoord0 : c * a = 1 := by
      have := congrFun hrel 0
      simpa [lieAlpha, smul_eq_mul] using this.symm
    have hcoord1 : c * b = t := by
      have := congrFun hrel 1
      simpa [lieAlpha, smul_eq_mul] using this.symm
    have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, mul_zero] at hcoord0
      exact zero_ne_one hcoord0
    have hc_eq : c = a⁻¹ := by
      calc c = c * (a * a⁻¹) := by rw [mul_inv_cancel₀ ha, mul_one]
        _ = (c * a) * a⁻¹ := by ring
        _ = a⁻¹ := by rw [hcoord0, one_mul]
    change (α 0)⁻¹ * (α 1) = t
    rw [hα0, hα1, ← hcoord1, hc_eq]
  right_inv x := by
    -- extensionality on the quotient value; the witness is a proposition
    apply Subtype.ext
    dsimp only
    let α := Classical.choose x.2
    have hspec := Classical.choose_spec x.2
    rcases hspec.1 with ⟨a, b, hab, hα⟩
    have hα0 : α 0 = a := by
      dsimp only [α]
      rw [hα]
      simp [lieAlpha]
    have hα1 : α 1 = b := by
      dsimp only [α]
      rw [hα]
      simp [lieAlpha]
    have hneg : ¬ IsFZPD3 (lieAlpha (F := F) a b) := by
      have h := hspec.2.2
      rwa [hα] at h
    have allne : a ≠ 0 ∧ b ≠ 0 ∧ a + b ≠ 0 :=
      (paper_thm_lie_plane (F := F) a b hab).mp hneg
    have hq : Quotient.mk (projSetoid3 F) (lieAlpha (F := F) 1 (a⁻¹ * b)) =
        Quotient.mk (projSetoid3 F) (lieAlpha (F := F) a b) := by
      apply Quotient.sound
      refine ⟨a, allne.1, ?_⟩
      rw [lieAlpha_scale_left a b allne.1]
    have hx' : Quotient.mk (projSetoid3 F) (lieAlpha (F := F) a b) = x.val := by
      rw [← hα]
      exact hspec.2.1
    change Quotient.mk (projSetoid3 F)
      (lieAlpha (F := F) 1 ((α 0)⁻¹ * (α 1))) = x.val
    rw [hα0, hα1]
    exact hq.trans hx' 

lemma card_params [Fintype F] [DecidableEq F] :
    Fintype.card { t : F // t ≠ 0 ∧ t ≠ 1 } = Fintype.card F - 2 := by
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter (fun t : F => t ≠ 0 ∧ t ≠ 1)) =
      Finset.univ \ ({0, 1} : Finset F) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or]
  rw [hfilter]
  have hsub : ({0, 1} : Finset F) ⊆ Finset.univ := by
    intro x _; exact Finset.mem_univ x
  have hpair : ({0, 1} : Finset F).card = 2 :=
    Finset.card_pair_eq_two_iff.mpr zero_ne_one
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hpair]

/-- Corollary `cor:lie-count` of the paper. -/
theorem paper_cor_lie_count : Zpd.FzpdM2.Statement_lie_count := by
  intro F _ _ _
  classical
  unfold negLieProjCount
  have hcard : Nat.card
      { x : Quotient (projSetoid3 F) //
        ∃ α : P3c F, MemLiePlane α ∧ Quotient.mk (projSetoid3 F) α = x ∧
          ¬ IsFZPD3 α } =
      Nat.card { t : F // t ≠ 0 ∧ t ≠ 1 } :=
    Nat.card_congr (lieParamsEquiv (F := F)).symm
  rw [hcard]
  rw [Nat.card_eq_fintype_card]
  rw [card_params]

end Zpd.FZPDM2.LiePlane
