import Research.Zpd.PaperNullstellensatzM2ProperZeroSplit
import Research.Zpd.PaperNullstellensatzM2DepthFourAudit
import Research.Zpd.PaperNullstellensatzM2TopStratumClosure
import Research.Zpd.PaperNullstellensatzM2HalfDetected

/-!
# P134 integration: degree and matrix-dimension propagation

The normalized mixed-rank predicate at `(d,m) = (7,10)` does more than prove
that single source-theorem instance.  Right suspension descends the associated
pure partition lemma to every smaller degree at matrix size seven, and the
canonical block embedding then raises matrix dimension.  Dimensions at most
six are already closed unconditionally.  Consequently the first depth-four
gap controls every source-theorem instance of degree at most ten.
-/

open scoped BigOperators

namespace Zpd.PaperM2.SourceIntegration

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.ProperZeroSplit

universe u

variable {F : Type u} [Field F]

/-- Right suspension propagates the normalized ten-label closure to every
smaller degree at matrix size seven. -/
theorem partitionLemma_seven_of_zeroFourFiveScalarSync
    (hsync : ZeroFourFiveScalarSync F) {m : ℕ} (hm : m ≤ 10) :
    PartitionLemma F 7 m := by
  have hTen : PartitionLemma F 7 10 :=
    Zpd.PaperM2.DepthFourReduction.partitionLemma_evenBoundary_of_depthFour
      (depthFourPartitionProperty_five_of_zeroFourFiveScalarSync hsync)
  exact Zpd.PaperM2.DepthFourAudit.partitionLemma_of_le_of_succ hm hTen

/-- At matrix size seven, the first normalized mixed-rank closure proves the
corrected source theorem in every degree.  Degrees above ten are outside the
source hypothesis, so no additional partition lemma is needed for them. -/
theorem paper_thm_source_statement_seven_of_zeroFourFiveScalarSync
    (hsync : ZeroFourFiveScalarSync F) (m : ℕ) :
    Zpd.PaperM2.paper_thm_source_statement F 7 m := by
  intro hd hsource
  have hm : m ≤ 10 := by omega
  exact Zpd.PaperM2.DirectAlgebra.paper_thm_source_of_partitionLemma
    (partitionLemma_seven_of_zeroFourFiveScalarSync hsync hm) hd hsource

/-- The first normalized mixed-rank closure proves the corrected source
statement for every matrix dimension and every degree at most ten. -/
theorem paper_thm_source_statement_of_zeroFourFiveScalarSync_of_le_ten
    (hsync : ZeroFourFiveScalarSync F) {d m : ℕ} (hm : m ≤ 10) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  by_cases hd6 : d ≤ 6
  · exact Zpd.PaperM2.Integration.paper_thm_source_of_le_six d m hd6
  · have hd7 : 7 ≤ d := by omega
    have hk2 : 2 ≤ 7 := by omega
    have hsourceSeven : m < 2 * 7 - 3 := by omega
    exact Zpd.PaperM2.BlockAscent.paper_thm_source_of_small_dim F hk2 hd7
      hsourceSeven (paper_thm_source_statement_seven_of_zeroFourFiveScalarSync
        hsync m)

/-- The source theorem is unconditional through degree nine in every matrix
dimension.  Above dimension six this is a numerical specialization of the
canonical half-detected theorem. -/
theorem paper_thm_source_statement_of_le_nine {d m : ℕ} (hm : m ≤ 9) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  by_cases hd6 : d ≤ 6
  · exact Zpd.PaperM2.Integration.paper_thm_source_of_le_six d m hd6
  · have hd7 : 7 ≤ d := by omega
    have hbound : m + m / 2 < 2 * d := by omega
    exact Zpd.PaperM2.HalfDetected.paper_thm_source_statement_of_half_detected_bound
      hbound

/-- At dimension eight or higher, the half-detected numerical inequality also
closes every source degree through ten without any mixed-rank premise. -/
theorem paper_thm_source_statement_of_le_ten_of_eight_le {d m : ℕ}
    (hd : 8 ≤ d) (hm : m ≤ 10) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  have hbound : m + m / 2 < 2 * d := by omega
  exact Zpd.PaperM2.HalfDetected.paper_thm_source_statement_of_half_detected_bound
    hbound

/-- Equivalent depth-four form of the degree-ten integration theorem. -/
theorem paper_thm_source_statement_of_depthFour_five_of_le_ten
    (h4 : Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5)
    {d m : ℕ} (hm : m ≤ 10) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  have hsync : ZeroFourFiveScalarSync F :=
    (depthFourPartitionProperty_five_iff_zeroFourFiveScalarSync).mp h4
  exact paper_thm_source_statement_of_zeroFourFiveScalarSync_of_le_ten hsync hm

end Zpd.PaperM2.SourceIntegration
