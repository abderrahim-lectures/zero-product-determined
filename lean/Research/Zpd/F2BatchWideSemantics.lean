import Research.Zpd.F2BatchWideCore

/-! Semantic negativity from wide parallel row-factor certificates. -/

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

/-- Extract an ordinary row relation from the assembled wide check. -/
lemma batchFactorCheckWide_spec {N : Nat} {c : Fin 24 → Nat}
    (hc : ∀ j, c j < 2 ^ N) {phi : Fin 256 → Nat}
    (h : batchFactorCheckWide N c phi = true) (a b d : Fin 16) (r : Fin 4)
    (i : Nat) (hi : i < N) :
    rowCombB
      (fun s => Nat.testBit (solveBatched (laneMask N)
        (fun s r => wideEntry N (codedPackWide N c a b d) (laneMask N) (4 * r.val + s.val))
        (fun r => rawFormBatch phi ![a.val, b.val, d.val, codeUnit r]) s) i)
      (codedM4 (laneCoeff c i) a.val b.val d.val) r =
    ellBits (laneSupp phi i) a.val b.val d.val r := by
  exact batchFactorCheckWideAt_spec hc (allFin_spec h a) b d r i hi

/-- Zero preservation in a valid lane of the wide certificate. -/
theorem rawForm_zero_of_batchFactorCheckWide {N : Nat} {c : Fin 24 → Nat}
    (hc : ∀ j, c j < 2 ^ N) {phi : Fin 256 → Nat}
    (hcheck : batchFactorCheckWide N c phi = true)
    (i : Nat) (hi : i < N) (x : Fin 4 → M2 (ZMod 2))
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
  have hfactor : ∀ r, rowCombB
      (fun s => Nat.testBit (solveBatched (laneMask N)
        (fun s r => wideEntry N (codedPackWide N c (codes 0) (codes 1) (codes 2))
          (laneMask N) (4 * r.val + s.val))
        (fun r => rawFormBatch phi ![(codes 0).val, (codes 1).val, (codes 2).val,
          codeUnit r]) s) i)
      (codedM4 (laneCoeff c i) (codes 0).val (codes 1).val (codes 2).val) r =
      ellBits (laneSupp phi i) (codes 0).val (codes 1).val (codes 2).val r := by
    intro r
    exact batchFactorCheckWide_spec hc hcheck (codes 0) (codes 1) (codes 2) r i hi
  have hz := zero_of_rowFactor (laneCoeff c i) (laneSupp phi i)
    (codes 0).val (codes 1).val (codes 2).val (x 3)
    (fun s => Nat.testBit (solveBatched (laneMask N)
      (fun s r => wideEntry N (codedPackWide N c (codes 0) (codes 1) (codes 2))
        (laneMask N) (4 * r.val + s.val))
      (fun r => rawFormBatch phi ![(codes 0).val, (codes 1).val, (codes 2).val,
        codeUnit r]) s) i) hy hfactor
  change rawForm (laneSupp phi i) y = 0 at hz
  rw [hxy] at hz
  exact hz

/-- The wide zero-preservation certificate and small independence test imply
negativity of a valid lane. -/
theorem not_isFZPD4_of_batchWideChecks (d : NegData) (N : Nat)
    (c : Fin 24 → Nat) (hc : ∀ j, c j < 2 ^ N) (phi : Fin 256 → Nat)
    (i : Nat) (hi : i < N) (hcoeff : d.coeff = laneCoeff c i)
    (hs : d.supp = laneSupp phi i)
    (hfactor : batchFactorCheckWide N c phi = true) (htest : testCheck d = true) :
    ¬ IsFZPD4 (coeffOfBits4 (F := ZMod 2) d.coeff) := by
  have hparts := Zpd.FZPDM2.LieBoundary.bool_and_true htest
  have hleft := Zpd.FZPDM2.LieBoundary.bool_and_true hparts.1
  have hXbit (k : Fin 4) : rawFormBit d.supp (d.X k) = false :=
    Zpd.FZPDM2.LieBoundary.boolEq_true (allFin_spec hleft.1 k)
  have hYbit : rawFormBit d.supp d.Y = true := hleft.2
  have hrelbit := Zpd.FZPDM2.LieBoundary.bitMatEq_true hparts.2
  have hzero : ∀ x, eval4 (coeffOfBits4 (F := ZMod 2) d.coeff) x = 0 →
      rawForm d.supp x = 0 := by
    rw [hcoeff, hs]
    exact rawForm_zero_of_batchFactorCheckWide hc hfactor i hi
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
