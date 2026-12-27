import Research.Zpd.PaperNullstellensatzM2ZeroTotalInterface
import Research.Zpd.PaperNullstellensatzM2StaircaseDeletion
import Research.Zpd.PaperNullstellensatzM2ParityIntegration

/-!
# Unconditional residual reductions for the source theorem

The retained grid-deletion theorem now proves `ImmediateDeletionProperty`
unconditionally (`immediateDeletionProperty_of_gridDeletion`).  Combining it
with `PaperNullstellensatzM2ZeroTotalInterface` gives the exact unconditional
reduction of `paper_thm_source_statement` to middle-level connectivity
`SourceZeroTotalMiddleConnected`.

The parity-cover package gives a second unconditional sufficient reduction:
any zero-total coefficient vector with a detected set `T` satisfying
`m + |T| < 2 d` closes the source theorem directly.

No connectivity or small-detected-set existence statement is proved here.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F] {m d : ℕ}

/-- Middle connectivity alone, together with the unconditionally proved
retained grid-deletion theorem, implies zero-total source proportionality. -/
theorem zeroTotalSourceProperty_of_sourceMiddle
    (hmid : SourceZeroTotalMiddleConnected F d m)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3) :
    ZeroTotalSourceProperty F d m := by
  apply zeroTotalSourceProperty_of_sourceActive
  · exact sourceZeroTotalActive_of_sourceMiddle hmid
      (immediateDeletionProperty_of_gridDeletion F m)
  · exact hd
  · exact hm
  · exact hsource

/-- The source theorem follows unconditionally from middle-level connectivity:
the P106/P113 retained-grid-deletion bridge supplies
`ImmediateDeletionProperty` over every field. -/
theorem paper_thm_source_of_sourceMiddle_unconditional
    (hmid : SourceZeroTotalMiddleConnected F d m) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  apply paper_thm_source_of_sourceActive
  exact sourceZeroTotalActive_of_sourceMiddle hmid
    (immediateDeletionProperty_of_gridDeletion F m)

/-- A source theorem direct wrapper for the parity/small-detected criterion:
if every nonzero zero-total coefficient vector has a detected set `T` with
`m + |T| < 2 d`, then `paper_thm_source_statement` holds. -/
theorem paper_thm_source_of_smallDetected
    (hsmall : SmallDetectedSourceProperty F d m) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  intro hd hsource f g hZ
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst m
    exact partitionProp_of_lt (by omega) hP
  · by_cases hf : (∑ σ : Equiv.Perm (Fin m), f σ) = 0
    · by_cases hg : (∑ σ : Equiv.Perm (Fin m), g σ) = 0
      · exact zeroTotalSourceProperty_of_smallDetected hd hm hsource hsmall
          f g hZ hf hg
      · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_g_ne_zero
          f g hd hm hsource hP hg
    · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
        f g hd hm hsource hP hf

end Zpd.PaperM2.Integration
