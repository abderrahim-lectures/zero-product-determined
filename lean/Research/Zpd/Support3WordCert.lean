import Research.Zpd.Support3WordTri00
import Research.Zpd.Support3WordTri01
import Research.Zpd.Support3WordTri02
import Research.Zpd.Support3WordTri03
import Research.Zpd.Support3WordTri04
import Research.Zpd.Support3WordTri05
import Research.Zpd.Support3WordTri06
import Research.Zpd.Support3WordTri07
import Research.Zpd.Support3WordTri08
import Research.Zpd.Support3WordTri09
import Research.Zpd.Support3WordTri10
import Research.Zpd.Support3WordTri11
import Research.Zpd.Support3WordTri12
import Research.Zpd.Support3WordTri13
import Research.Zpd.Support3WordTri14
import Research.Zpd.Support3WordTri15

/-!
# Positivity of the support-one stratum over `F₃`

Sixteen independently checked triangular blocks prove the dual pairing for the
single-word representative.  The semantic certificate then gives positivity,
and explicit relabelling/scaling covers every support-one vector.
-/

open scoped BigOperators
open Matrix
open Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

set_option maxHeartbeats 800000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.SupportF3

open Zpd.FzpdM2.Sparse4

local notation "F3" => ZMod 3

/-- Assemble the full triangular check from the sixteen checked row blocks. -/
lemma singleWordCert_fastTri : singleWordCert.fastTriCheck = true := by
  apply TriangularZeroCert.fastTriCheck_of_fastTriRowCheck
  intro i
  by_cases h0 : i.val < 16
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock00 (Nat.zero_le _) h0
  by_cases h1 : i.val < 32
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock01 (Nat.le_of_not_gt h0) h1
  by_cases h2 : i.val < 48
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock02 (Nat.le_of_not_gt h1) h2
  by_cases h3 : i.val < 64
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock03 (Nat.le_of_not_gt h2) h3
  by_cases h4 : i.val < 80
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock04 (Nat.le_of_not_gt h3) h4
  by_cases h5 : i.val < 96
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock05 (Nat.le_of_not_gt h4) h5
  by_cases h6 : i.val < 112
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock06 (Nat.le_of_not_gt h5) h6
  by_cases h7 : i.val < 128
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock07 (Nat.le_of_not_gt h6) h7
  by_cases h8 : i.val < 144
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock08 (Nat.le_of_not_gt h7) h8
  by_cases h9 : i.val < 160
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock09 (Nat.le_of_not_gt h8) h9
  by_cases h10 : i.val < 176
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock10 (Nat.le_of_not_gt h9) h10
  by_cases h11 : i.val < 192
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock11 (Nat.le_of_not_gt h10) h11
  by_cases h12 : i.val < 208
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock12 (Nat.le_of_not_gt h11) h12
  by_cases h13 : i.val < 224
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock13 (Nat.le_of_not_gt h12) h13
  by_cases h14 : i.val < 240
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock14 (Nat.le_of_not_gt h13) h14
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      singleWordCert_fastTriBlock15 (Nat.le_of_not_gt h14) i.isLt

/-- The representative has nonzero coefficient sum. -/
lemma singleWord_sum4_ne : sum4 singleWord ≠ 0 := by
  exact of_decide_eq_true rfl

/-- The 252 checked zeros and nonzero coefficient sum prove positivity. -/
theorem isFZPD4_singleWord : IsFZPD4 singleWord := by
  exact isFZPD4_of_sum4_ne_of_fastCertificate singleWord_sum4_ne singleWordCert
    singleWordCoeff_spec singleWordCert_fastZero singleWordCert_fastDiag singleWordCert_fastTri

/-- Unconditional positivity of every projective representative of support exactly one. -/
theorem isFZPD4_of_supportSize4_eq_one :
    ∀ α : P4c F3, supportSize4 α = 1 → IsFZPD4 α := by
  exact isFZPD4_of_supportSize4_eq_one_of_singleWord isFZPD4_singleWord

end Zpd.FzpdM2.SupportF3

#print axioms Zpd.FzpdM2.SupportF3.singleWordCert_fastTri
#print axioms Zpd.FzpdM2.SupportF3.singleWord_sum4_ne
#print axioms Zpd.FzpdM2.SupportF3.isFZPD4_singleWord
#print axioms Zpd.FzpdM2.SupportF3.isFZPD4_of_supportSize4_eq_one
