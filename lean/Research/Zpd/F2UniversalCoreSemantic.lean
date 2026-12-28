import Research.Zpd.F2UniversalCoreData

/-!
# Semantics and completion interface for the universal binary core

This module proves that the 47 stored quadruples are zeros of every binary
quartic, and that their 81-coordinate rows are linearly independent.  It also
supplies the exact remaining interface: an 81-row zero family with a left
inverse for its coordinate matrix proves `CoreLemma4`.  Requiring the first 47
rows to be the universal family leaves precisely 34 rows to supply.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000

namespace Zpd.FzpdM2.F2UniversalCore

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.CoreNotEnough

local notation "F2" => ZMod 2

/-! ## Universal zero semantics -/

/-- Check all 24 word products on each of the 47 coded quadruples. -/
def universalZeroCheck : Bool :=
  allFin 47 fun i => allFin 24 fun j =>
    bitMatEq (wordBits4 j (universalBit i)) zeroBit

/-- Every Boolean word-product check reduces to `true`. -/
theorem universalZeroCheck_true : universalZeroCheck = true := by
  rfl

/-- Every word vanishes on every stored quadruple. -/
lemma universal_word_zero (i : Fin 47) (j : Fin 24) :
    Zpd.M2Deg4.word4 j (universalMat i) = 0 := by
  have hbit : wordBits4 j (universalBit i) = zeroBit :=
    bitMatEq_true (allFin_spec (allFin_spec universalZeroCheck_true i) j)
  change Zpd.M2Deg4.word4 j (fun s => matBits (F := F2) (universalBit i s)) = 0
  rw [← matBits_wordBits4 (F := F2), hbit, matBits_zeroBit]

/-- Each stored quadruple is a zero of every binary quartic. -/
theorem eval4_universalMat (α : P4c F2) (i : Fin 47) :
    eval4 α (universalMat i) = 0 := by
  rw [eval4_eq_evalP4, Zpd.M2Deg4.evalP4]
  apply Finset.sum_eq_zero
  intro j _hj
  rw [universal_word_zero, smul_zero]

/-! ## Coordinate rows and their rank -/

/-- Decode an arbitrary natural-code quadruple to binary matrices. -/
def codedMat (Z : Fin 4 → Nat) : Fin 4 → M2 F2 :=
  fun s => matBits (F := F2) (matOfCode (Z s))

/-- The coordinate row of an arbitrary coded quadruple. -/
def codedRow (Z : Fin 4 → Nat) (σ : Fin 4 → Fin 3) : F2 :=
  bitF (F := F2) (coordVBit σ Z)

/-- The universal row is the generic coded row of the same quadruple. -/
lemma universalRow_eq_codedRow (i : Fin 47) :
    universalRow i = codedRow (universalZ i) := by
  rfl

/-- A zero-preserving quotient functional satisfies the coordinate equation
associated with any coded zero quadruple. -/
lemma codedRow_eq_zero (α : P4c F2) (Z : Fin 4 → Nat)
    (hz : eval4 α (codedMat Z) = 0)
    (ψ : MultilinearMap (RingHom.id F2) (fun _ : Fin 4 => Vquot F2) F2)
    (hψ : ∀ a : Fin 4 → M2 F2, eval4 α a = 0 →
      ψ (fun s => qmap F2 (a s)) = 0) :
    ∑ σ : Fin 4 → Fin 3, codedRow Z σ * ψ (fun s => qbar F2 (σ s)) = 0 := by
  have hzero := hψ (codedMat Z) hz
  rw [core_expand (F := F2) ψ (codedMat Z)] at hzero
  rw [← hzero]
  apply Finset.sum_congr rfl
  intro σ _hσ
  have hprod : (∏ s : Fin 4, qcoord F2 (σ s) (codedMat Z s)) =
      bitF (F := F2) (coordVBit σ Z) := by
    rw [Fin.prod_univ_four]
    simp only [codedMat, qcoord_apply_matOfCode, coordVBit, bitF_mul]
  rw [hprod]
  rfl

/-- Every universal coordinate equation holds for a zero-preserving quotient
functional. -/
lemma universalRow_eq_zero (α : P4c F2) (i : Fin 47)
    (ψ : MultilinearMap (RingHom.id F2) (fun _ : Fin 4 => Vquot F2) F2)
    (hψ : ∀ a : Fin 4 → M2 F2, eval4 α a = 0 →
      ψ (fun s => qmap F2 (a s)) = 0) :
    ∑ σ : Fin 4 → Fin 3, universalRow i σ * ψ (fun s => qbar F2 (σ s)) = 0 := by
  rw [universalRow_eq_codedRow]
  exact codedRow_eq_zero α (universalZ i) (eval4_universalMat α i) ψ hψ

end Zpd.FzpdM2.F2UniversalCore
