import Research.Zpd.Support2O001Tri00
import Research.Zpd.Support2O001Tri01
import Research.Zpd.Support2O001Tri02
import Research.Zpd.Support2O001Tri03
import Research.Zpd.Support2O001Tri04
import Research.Zpd.Support2O001Tri05
import Research.Zpd.Support2O001Tri06
import Research.Zpd.Support2O001Tri07
import Research.Zpd.Support2O001Tri08
import Research.Zpd.Support2O001Tri09
import Research.Zpd.Support2O001Tri10
import Research.Zpd.Support2O001Tri11
import Research.Zpd.Support2O001Tri12
import Research.Zpd.Support2O001Tri13
import Research.Zpd.Support2O001Tri14
import Research.Zpd.Support2O001Tri15

/-!
# Support-two representative positivity

Sixteen independent triangular blocks assemble the checked zero certificate.
-/

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3

set_option maxHeartbeats 800000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.SupportF3

open Zpd.FzpdM2.Sparse4

/-- Assemble all 252 triangular rows without a monolithic reduction. -/
lemma support2O001Cert_fastTri : support2O001Cert.fastTriCheck = true := by
  apply TriangularZeroCert.fastTriCheck_of_fastTriRowCheck
  intro i
  by_cases h0 : i.val < 16
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock00 (Nat.zero_le _) h0
  by_cases h1 : i.val < 32
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock01 (Nat.le_of_not_gt h0) h1
  by_cases h2 : i.val < 48
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock02 (Nat.le_of_not_gt h1) h2
  by_cases h3 : i.val < 64
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock03 (Nat.le_of_not_gt h2) h3
  by_cases h4 : i.val < 80
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock04 (Nat.le_of_not_gt h3) h4
  by_cases h5 : i.val < 96
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock05 (Nat.le_of_not_gt h4) h5
  by_cases h6 : i.val < 112
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock06 (Nat.le_of_not_gt h5) h6
  by_cases h7 : i.val < 128
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock07 (Nat.le_of_not_gt h6) h7
  by_cases h8 : i.val < 144
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock08 (Nat.le_of_not_gt h7) h8
  by_cases h9 : i.val < 160
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock09 (Nat.le_of_not_gt h8) h9
  by_cases h10 : i.val < 176
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock10 (Nat.le_of_not_gt h9) h10
  by_cases h11 : i.val < 192
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock11 (Nat.le_of_not_gt h10) h11
  by_cases h12 : i.val < 208
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock12 (Nat.le_of_not_gt h11) h12
  by_cases h13 : i.val < 224
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock13 (Nat.le_of_not_gt h12) h13
  by_cases h14 : i.val < 240
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock14 (Nat.le_of_not_gt h13) h14
  · exact TriangularZeroCert.fastTriRowCheck_of_block
      support2O001Cert_fastTriBlock15 (Nat.le_of_not_gt h14) i.isLt

/-- The checked zeros and nonzero coefficient sum prove semantic positivity. -/
theorem isFZPD4_support2O001 : IsFZPD4 support2O001 := by
  exact isFZPD4_of_sum4_ne_of_fastCertificate support2O001_sum4_ne support2O001Cert
    support2O001Coeff_spec support2O001Cert_fastZero support2O001Cert_fastDiag support2O001Cert_fastTri

end Zpd.FzpdM2.SupportF3

#print axioms Zpd.FzpdM2.SupportF3.support2O001Cert_fastTri
#print axioms Zpd.FzpdM2.SupportF3.isFZPD4_support2O001
