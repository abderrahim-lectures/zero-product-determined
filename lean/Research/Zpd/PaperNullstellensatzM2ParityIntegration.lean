import Research.Zpd.PaperNullstellensatzM2TotalSumReduction
import Research.Zpd.PaperNullstellensatzM2ParityCover

/-!
# Integration of the parity detected-set criterion with the source residual
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F]
variable {m d : ℕ}

/-- The matrix zero-locus version of the small-detected-set criterion. -/
theorem exists_smul_of_zeroLocus_of_detected_parity_bound
    (f g : Zpd.PaperM2.Pm F m)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    {T : Finset (Fin m)} (hTdet : Detected f T) (hcard : (m + T.card) / 2 < d) :
    ∃ lam : F, g = lam • f := by
  exact exists_smul_of_detected_of_parity_bound
    (Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ) hTdet hcard

/-- The division-free matrix zero-locus form of the criterion. -/
theorem exists_smul_of_zeroLocus_of_detected_two_mul_bound
    (f g : Zpd.PaperM2.Pm F m)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    {T : Finset (Fin m)} (hTdet : Detected f T) (hcard : m + T.card < 2 * d) :
    ∃ lam : F, g = lam • f := by
  exact exists_smul_of_zeroLocus_of_detected_parity_bound f g hZ hTdet (by omega)

/-- A sufficient small-detected-set predicate for the residual zero-total
source case.  This is a reduction, not an assertion that the predicate is
necessary. -/
def SmallDetectedSourceProperty (F : Type*) [Field F] (d m : ℕ) : Prop :=
  ∀ f : Zpd.PaperM2.Pm F m, (∑ σ : Equiv.Perm (Fin m), f σ) = 0 → f ≠ 0 →
    ∃ T : Finset (Fin m), Detected f T ∧ m + T.card < 2 * d

/-- Small detected sets close `ZeroTotalSourceProperty`; the zero coefficient
vector is handled separately by the canonical singleton cover. -/
theorem zeroTotalSourceProperty_of_smallDetected (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) (hsmall : SmallDetectedSourceProperty F d m) :
    ZeroTotalSourceProperty F d m := by
  intro f g hZ hfTotal _hgTotal
  by_cases hf : f = 0
  · subst f
    have hP : PartitionProp (0 : Equiv.Perm (Fin m) → F) g d :=
      Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus 0 g hZ
    have hconn : ActiveConnected (0 : Equiv.Perm (Fin m) → F) (min (d - 1) m) := by
      intro W V _hWcard _hVcard hWdet _hVdet
      obtain ⟨σ, hσ⟩ := hWdet
      rw [partSum_zero] at hσ
      exact (hσ rfl).elim
    have hdu : min (d - 1) m < d :=
      lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) Nat.zero_lt_one)
    exact exists_smul_of_activeConnected hdu
      (singletonCover_source hd hm hsource) hconn hP
  · obtain ⟨T, hTdet, hTcard⟩ := hsmall f hfTotal hf
    exact exists_smul_of_zeroLocus_of_detected_two_mul_bound f g hZ hTdet hTcard

end Zpd.PaperM2.Integration
