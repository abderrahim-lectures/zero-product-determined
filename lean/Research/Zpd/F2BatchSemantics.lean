import Research.Zpd.F2BatchCore

/-! Semantic consequences of a bitsliced row-factor certificate. -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.Squarefree4

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FZPDM2.F2NegCert

/-- The binary coefficient vector stored in one lane. -/
def laneCoeff (c : Fin 24 → Nat) (i : Nat) : Fin 24 → Bool :=
  fun j => Nat.testBit (c j) i

/-- The sparse tensor support stored in one lane. -/
def laneSupp (phi : Fin 256 → Nat) (i : Nat) : List (Fin 256) :=
  suppOfMask (fun q => Nat.testBit (phi q) i)

/-- The row factors proposed for one lane at one first-three-matrix code. -/
def laneSolve (full : Nat) (c : Fin 24 → Nat) (phi : Fin 256 → Nat)
    (a b d : Fin 16) (i : Nat) : Fin 4 → Bool :=
  fun s => Nat.testBit (solveBatched full
    (fun s r => codedPackB c a b d (4 * r.val + s.val))
    (fun r => rawFormBatch phi ![a.val, b.val, d.val, codeUnit r]) s) i

/-- Zero preservation in any lane of a checked parallel certificate. -/
theorem rawForm_zero_of_batchFactorCheck {full : Nat} {c : Fin 24 → Nat}
    {phi : Fin 256 → Nat} (hcheck : batchFactorCheck full c phi = true)
    (i : Nat) (x : Fin 4 → M2 (ZMod 2))
    (hx : eval4 (coeffOfBits4 (F := ZMod 2) (laneCoeff c i)) x = 0) :
    rawForm (laneSupp phi i) x = 0 := by
  let X : Fin 4 → BitMat := fun s => bitsOfM2F2 (x s)
  let codes : Fin 4 → Fin 16 := fun s => codeOfMatF2 (X s)
  have hdecode (s : Fin 4) : decodeCode (codes s).val = x s := by
    change matBits (F := ZMod 2) (matOfCode (codes s).val) = x s
    rw [matOfCode_codeOfMatF2]
    exact matBits_bitsOfM2F2 (x s)
  let y : Fin 4 → M2 (ZMod 2) := Zpd.M2Deg4.tr4
    (decodeCode (codes 0).val) (decodeCode (codes 1).val)
    (decodeCode (codes 2).val) (x 3)
  have hxy : y = x := by
    funext s
    fin_cases s
    · exact hdecode 0
    · exact hdecode 1
    · exact hdecode 2
    · rfl
  have hy : eval4 (coeffOfBits4 (F := ZMod 2) (laneCoeff c i)) y = 0 := by
    rw [hxy]
    exact hx
  have hfactor : ∀ r, rowCombB (laneSolve full c phi (codes 0) (codes 1) (codes 2) i)
      (codedM4 (laneCoeff c i) (codes 0).val (codes 1).val (codes 2).val) r =
      ellBits (laneSupp phi i) (codes 0).val (codes 1).val (codes 2).val r := by
    intro r
    exact batchFactorCheck_spec hcheck (codes 0) (codes 1) (codes 2) r i
  have hz := zero_of_rowFactor (laneCoeff c i) (laneSupp phi i)
    (codes 0).val (codes 1).val (codes 2).val (x 3)
    (laneSolve full c phi (codes 0) (codes 1) (codes 2) i) hy hfactor
  change rawForm (laneSupp phi i) y = 0 at hz
  rw [hxy] at hz
  exact hz

/-- A parallel zero-preservation certificate plus the usual four-row
independence test proves negativity of the selected lane. -/
theorem not_isFZPD4_of_batchChecks (d : NegData) (full : Nat)
    (c : Fin 24 → Nat) (phi : Fin 256 → Nat) (i : Nat)
    (hc : d.coeff = laneCoeff c i) (hs : d.supp = laneSupp phi i)
    (hfactor : batchFactorCheck full c phi = true) (htest : testCheck d = true) :
    ¬ IsFZPD4 (coeffOfBits4 (F := ZMod 2) d.coeff) := by
  have hparts := Zpd.FZPDM2.LieBoundary.bool_and_true htest
  have hleft := Zpd.FZPDM2.LieBoundary.bool_and_true hparts.1
  have hXbit (k : Fin 4) : rawFormBit d.supp (d.X k) = false :=
    Zpd.FZPDM2.LieBoundary.boolEq_true (allFin_spec hleft.1 k)
  have hYbit : rawFormBit d.supp d.Y = true := hleft.2
  have hrelbit := Zpd.FZPDM2.LieBoundary.bitMatEq_true hparts.2
  have hzero : ∀ x, eval4 (coeffOfBits4 (F := ZMod 2) d.coeff) x = 0 →
      rawForm d.supp x = 0 := by
    rw [hc, hs]
    exact rawForm_zero_of_batchFactorCheck hfactor i
  have hX : ∀ k, rawForm d.supp (fun s => decodeCode (d.X k s)) = 0 := by
    intro k
    change rawForm d.supp (fun s => matBits (F := ZMod 2) (matOfCode (d.X k s))) = 0
    rw [rawForm_apply_coded, hXbit k]
    rfl
  have hY : rawForm d.supp (fun s => decodeCode (d.Y s)) = 1 := by
    change rawForm d.supp (fun s => matBits (F := ZMod 2) (matOfCode (d.Y s))) = 1
    rw [rawForm_apply_coded, hYbit]
    rfl
  exact not_isFZPD4_of_witness_relation _ _ _ _ _ hzero hX
    (eval4_relation d hrelbit) hY

end Zpd.FZPDM2.F2NegCert
