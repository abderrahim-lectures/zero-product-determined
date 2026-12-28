import Research.Zpd.FzpdM2ExamplesF4Lower

/-! # Reusable positive certificates for binary quartics over `F₄`

A certificate contains 252 coded zero quadruples and sparse coordinate forms.
The Boolean checks prove that every quadruple is a zero and that the coordinate
forms have a lower-triangular evaluation matrix with diagonal one.  The
mathematical soundness proof below turns these checks into `IsFZPD4` when the
image rank is four.  No Gaussian rank computation is trusted.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FzpdM2.F4Arithmetic
open Zpd.FZPDM2.Bits4
open Module

namespace Zpd.FzpdM2.F4LiftCount

open ExamplesF4 ExamplesF4Code F4Arithmetic.F4

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- One coded zero check. -/
def ZeroRow (terms : List (Fin 24 × C)) (Z : Fin 252 → Fin 4 → CM)
    (i : Fin 252) : Bool := evalM terms (Z i) == zM

/-- Sixteen zero rows per kernel-checkable block. -/
def ZeroBlock (terms : List (Fin 24 × C)) (Z : Fin 252 → Fin 4 → CM)
    (b : Fin 16) : Bool :=
  allFin 16 (fun k => if h : b.val * 16 + k.val < 252 then
    ZeroRow terms Z ⟨b.val * 16 + k.val, h⟩ else true)

/-- One row of the triangular-pairing matrix. -/
def TriRow (Z : Fin 252 → Fin 4 → CM)
    (forms : Fin 252 → List (Fin 256 × C)) (i : Fin 252) : Bool :=
  allFin 252 (fun j =>
    if j.val < i.val then formCode (forms j) (Z i) == 0
    else if j = i then formCode (forms j) (Z i) == 1
    else true)

/-- Sixteen triangular rows per kernel-checkable block. -/
def TriBlock (Z : Fin 252 → Fin 4 → CM)
    (forms : Fin 252 → List (Fin 256 × C)) (b : Fin 16) : Bool :=
  allFin 16 (fun k => if h : b.val * 16 + k.val < 252 then
    TriRow Z forms ⟨b.val * 16 + k.val, h⟩ else true)

/-- Extract a zero-row check from its block. -/
lemma zeroRow_of_blocks {terms : List (Fin 24 × C)} {Z : Fin 252 → Fin 4 → CM}
    (hb : ∀ b, ZeroBlock terms Z b = true) (i : Fin 252) : ZeroRow terms Z i = true := by
  let b : Fin 16 := ⟨i.val / 16, Nat.div_lt_of_lt_mul (by linarith [i.isLt] : i.val < 16 * 16)⟩
  let k : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by norm_num)⟩
  have hidx : b.val * 16 + k.val = i.val := by
    dsimp [b, k]
    simpa only [Nat.mul_comm] using Nat.div_add_mod i.val 16
  have hbound : b.val * 16 + k.val < 252 := hidx.symm ▸ i.isLt
  have h := allFin_spec (hb b) k
  rw [dif_pos hbound] at h
  have hi : (⟨b.val * 16 + k.val, hbound⟩ : Fin 252) = i := Fin.ext hidx
  rw [hi] at h
  exact h

/-- Extract a triangular-row check from its block. -/
lemma triRow_of_blocks {Z : Fin 252 → Fin 4 → CM}
    {forms : Fin 252 → List (Fin 256 × C)}
    (hb : ∀ b, TriBlock Z forms b = true) (i : Fin 252) : TriRow Z forms i = true := by
  let b : Fin 16 := ⟨i.val / 16, Nat.div_lt_of_lt_mul (by linarith [i.isLt] : i.val < 16 * 16)⟩
  let k : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by norm_num)⟩
  have hidx : b.val * 16 + k.val = i.val := by
    dsimp [b, k]
    simpa only [Nat.mul_comm] using Nat.div_add_mod i.val 16
  have hbound : b.val * 16 + k.val < 252 := hidx.symm ▸ i.isLt
  have h := allFin_spec (hb b) k
  rw [dif_pos hbound] at h
  have hi : (⟨b.val * 16 + k.val, hbound⟩ : Fin 252) = i := Fin.ext hidx
  rw [hi] at h
  exact h

/-- All decoded quadruples are zeros of the actual quartic. -/
lemma evalMap_zero_of_blocks {terms : List (Fin 24 × C)} {α : P4c F4}
    {Z : Fin 252 → Fin 4 → CM}
    (heval : ∀ x, evalA terms x = eval4 α x)
    (hb : ∀ b, ZeroBlock terms Z b = true) (i : Fin 252) :
    evalMap (coeffP4 α) (fun s => decodeM (Z i s)) = 0 := by
  rw [evalMap_coeffP4_apply]
  change eval4 α (fun s => decodeM (Z i s)) = 0
  rw [← heval, ← decodeM_evalM]
  have h := zeroRow_of_blocks hb i
  have hz : evalM terms (Z i) = zM := of_decide_eq_true h
  rw [hz, decodeM_zM]

/-- Diagonal pairing of the decoded sparse forms and zero quadruples. -/
lemma diag_of_blocks {Z : Fin 252 → Fin 4 → CM}
    {forms : Fin 252 → List (Fin 256 × C)}
    (hb : ∀ b, TriBlock Z forms b = true) (j : Fin 252) :
    formA (forms j) (fun s => decodeM (Z j s)) = 1 := by
  rw [formA_apply]
  have h := allFin_spec (triRow_of_blocks hb j) j
  simp only [lt_irrefl, if_false, if_true] at h
  have heq : formCode (forms j) (Z j) = 1 := of_decide_eq_true h
  rw [heq]
  rfl

/-- Off-diagonal pairing of the decoded sparse forms and zero quadruples. -/
lemma off_of_blocks {Z : Fin 252 → Fin 4 → CM}
    {forms : Fin 252 → List (Fin 256 × C)}
    (hb : ∀ b, TriBlock Z forms b = true) (j i : Fin 252) (hji : j < i) :
    formA (forms j) (fun s => decodeM (Z i s)) = 0 := by
  rw [formA_apply]
  have h := allFin_spec (triRow_of_blocks hb i) j
  rw [if_pos (show j.val < i.val from hji)] at h
  have heq : formCode (forms j) (Z i) = 0 := of_decide_eq_true h
  rw [heq]
  rfl

/-- The 252 decoded zero evaluations are linearly independent. -/
lemma linearIndependent_of_blocks {Z : Fin 252 → Fin 4 → CM}
    {forms : Fin 252 → List (Fin 256 × C)}
    (hb : ∀ b, TriBlock Z forms b = true) :
    LinearIndependent F4 (fun i => evAt (fun s => decodeM (Z i s))) :=
  linearIndependent_evAt_of_triangular _ _ (diag_of_blocks hb)
    (fun i j h => off_of_blocks hb j i h)

/-- The certificate gives `252 ≤ dim E_f`. -/
lemma finrank_Ef_ge_252_of_blocks {terms : List (Fin 24 × C)} {α : P4c F4}
    {Z : Fin 252 → Fin 4 → CM} {forms : Fin 252 → List (Fin 256 × C)}
    (heval : ∀ x, evalA terms x = eval4 α x)
    (hz : ∀ b, ZeroBlock terms Z b = true) (ht : ∀ b, TriBlock Z forms b = true) :
    252 ≤ finrank F4 (Ef (coeffP4 α)) :=
  finrank_Ef_ge_of_independent _ _ (evalMap_zero_of_blocks heval hz)
    (linearIndependent_of_blocks ht)

/-- A complete positive certificate: 252 independent zeros and image rank four. -/
theorem isFZPD4_of_blocks {terms : List (Fin 24 × C)} {α : P4c F4}
    {Z : Fin 252 → Fin 4 → CM} {forms : Fin 252 → List (Fin 256 × C)}
    (heval : ∀ x, evalA terms x = eval4 α x)
    (hz : ∀ b, ZeroBlock terms Z b = true) (ht : ∀ b, TriBlock Z forms b = true)
    (hrf : rf (coeffP4 α) = 4) : IsFZPD4 α := by
  have hge : 252 ≤ finrank F4 (Ef (coeffP4 α)) :=
    finrank_Ef_ge_252_of_blocks heval hz ht
  have hdim : finrank F4 ((Uf (coeffP4 α)).dualAnnihilator) = 252 := by
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (Uf (coeffP4 α))
    have hW := finrank_WGen (F := F4) (m := 4)
    rw [← rf_eq_finrank_Uf (coeffP4 α), hrf, hW] at hsum
    have hpow : (4 : ℕ) ^ 4 = 256 := rfl
    rw [hpow] at hsum
    exact Nat.add_left_cancel hsum
  have hle : finrank F4 (Ef (coeffP4 α)) ≤ 252 := by
    have hmono := Submodule.finrank_mono (Ef_le_dualAnnihilator_Uf (coeffP4 α))
    rw [hdim] at hmono
    exact hmono
  have heq : finrank F4 (Ef (coeffP4 α)) = 252 := Nat.le_antisymm hle hge
  apply (isFZPD4_iff_isFZPDGen_coeffP4 α).mpr
  apply (isFZPDGen_iff_finrank_Ef (coeffP4 α)).mpr
  rw [heq, hrf]
  rfl

end Zpd.FzpdM2.F4LiftCount
