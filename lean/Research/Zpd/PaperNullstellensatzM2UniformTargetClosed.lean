import Research.Zpd.PaperNullstellensatzM2ConstructiveSeparator
import Research.Zpd.PaperNullstellensatzM2SeparatorAssembly

/-!
# Uniform-target closure after the constructive separator

This addendum is parameterized only by the copied, self-contained constructive
separator module `ConstructiveSeparator`.  It removes every finite-certificate
premise from the uniform-target and `B4` exclusions.  The full depth-four
wrappers retain only the explicitly defined target-minimal-four exclusion.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SeparatorAssembly

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit

universe u

variable {F : Type u} [Field F]

/-- The constructive three-colouring separator proves the label-independent
separator interface; its run-pattern arguments are simply unused. -/
theorem universalTopCubeSeparator : UniversalTopCubeSeparator F := by
  intro A T _hAcard _hTcard _hinter
  exact Zpd.PaperM2.UniformTarget.topCubeSeparatorCertificate A T

/-- Unconditional `B4` exclusion.  The only input beyond the normalized
configuration is its actual disjoint zero-scalar four-set. -/
theorem false_of_complement_four
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T B : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hBmin : MinimalDetected α B) (hBcard : B.card = 4)
    (hBC : B ⊆ Aᶜ)
    (hB : ∀ σ, partSum β B σ = 0 * partSum α B σ) : False := by
  have hno : ∀ C : Finset (Fin 10), MinimalDetected β C → C.card ≠ 4 :=
    Zpd.PaperM2.NonzeroFourElimination.target_no_minimalDetected_card_four_of_complement_four
      hP hK hconfig hBmin hBcard hBC hB
  exact Zpd.PaperM2.UniformTarget.false_of_uniform_target hP hK hconfig hno

/-- With the constructive separator installed, normalized scalar
synchronization has exactly one remaining input: target-minimal-four
exclusion. -/
theorem zeroFourFiveScalarSync_of_targetMinimalFourExclusion
    (hfour : TargetMinimalFourExclusion F) : ZeroFourFiveScalarSync F := by
  exact zeroFourFiveScalarSync_of_universalTopCubeSeparator
    universalTopCubeSeparator hfour

/-- The depth-four property at the first open even boundary, with the precise
remaining non-uniform target-four premise. -/
theorem depthFourPartitionProperty_five_of_targetMinimalFourExclusion
    (hfour : TargetMinimalFourExclusion F) :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 := by
  exact depthFourPartitionProperty_five_of_universalTopCubeSeparator
    universalTopCubeSeparator hfour

/-- The staircase partition lemma at `(7,10)`, again with only the explicit
non-uniform target-four premise. -/
theorem partitionLemma_seven_ten_of_targetMinimalFourExclusion
    (hfour : TargetMinimalFourExclusion F) :
    Zpd.PaperM2.PartitionKernel.PartitionLemma F 7 10 := by
  exact partitionLemma_seven_ten_of_universalTopCubeSeparator
    universalTopCubeSeparator hfour

/-- Conditional corrected source theorem at `(7,10)`.  The constructive
separator is fully proved; only target-minimal-four exclusion remains. -/
theorem paper_thm_source_statement_seven_ten_of_targetMinimalFourExclusion
    (hfour : TargetMinimalFourExclusion F) :
    Zpd.PaperM2.paper_thm_source_statement F 7 10 := by
  exact paper_thm_source_statement_seven_ten_of_universalTopCubeSeparator
    universalTopCubeSeparator hfour

end Zpd.PaperM2.SeparatorAssembly
