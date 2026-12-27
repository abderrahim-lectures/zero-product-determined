import Research.Zpd.PaperNullstellensatzM2TopExpansion
import Research.Zpd.PaperNullstellensatzM2LowBoundary
import Research.Zpd.PaperNullstellensatzM2ParityIntegration

/-!
# Top-stratum closure and the first new unconditional matrix size

`PaperNullstellensatzM2TopExpansion` proves that every zero-total vector on
`Fin (2*q)` with no detected set of cardinality `< q` lies in the span of the
standard-slot `q`-cubes `topCube w` (with distinct `slotKey`s), hence has
middle-connected detected `q`-sets.  This module records that corollary in the
`Integration` namespace and uses it to close the source theorem at the even
boundary `(d, m) = (6, 8)` and then at `d ≤ 6` (all fields).
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F]

/-- Top-stratum middle connectivity in detected-set form: a zero-total vector
at the even boundary `m = 2*q` with no detected set of size `< q` has
`MiddleConnected α q (q + 1)`. -/
theorem middleConnected_of_not_detected_card_lt
    {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F}
    (h : ∀ U : Finset (Fin (2 * q)), U.card < q → ¬ Detected α U) :
    MiddleConnected α q (q + 1) :=
  Zpd.PaperM2.CubeFiltration.middleConnected_of_not_detected_card_lt h

/-- The source theorem at the even boundary `(d, m) = (6, 8)`, over every
field.  If `f` has a detected set of size at most `3`, the parity synchronisation
criterion gives proportionality directly.  Otherwise `f` lies in the
low-marginal kernel `K_{<4}`, the top-stratum theorem yields middle
connectivity, immediate deletion gives active connectivity at size `5`, and the
singleton-cover criterion finishes. -/
theorem paper_thm_source_six_even :
    Zpd.PaperM2.paper_thm_source_statement F 6 8 := by
  apply paper_thm_source_of_zeroTotal
  intro f g hZ hf _hg
  have hP : PartitionProp f g 6 :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  by_cases hf0 : f = 0
  · subst f
    have hconn : ActiveConnected (0 : Equiv.Perm (Fin 8) → F) 5 := by
      intro W _V _hWcard _hVcard hWdet _hVdet
      obtain ⟨σ, hσ⟩ := hWdet
      rw [partSum_zero] at hσ
      exact (hσ rfl).elim
    have hcover : SingletonCover 8 5 :=
      singletonCover_source (d := 6) (m := 8) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨lam, hlam⟩ := exists_smul_of_activeConnected
      (F := F) (m := 8) (d := 6) (u := 5) (by norm_num) hcover hconn hP
    refine ⟨0, ?_⟩
    simpa using hlam
  · by_cases hsmall : ∃ H : Finset (Fin 8), Detected f H ∧ H.card ≤ 3
    · obtain ⟨H, hHdet, hHcard⟩ := hsmall
      exact exists_smul_of_detected_of_two_mul_bound (F := F) (m := 8) (d := 6)
        hP hHdet (by omega)
    · push Not at hsmall
      have hK : Zpd.PaperM2.CubeFiltration.LowMarginalKernel (q := 4) f := by
        intro U hU σ
        by_contra hne
        have hdet : Detected f U := ⟨σ, hne⟩
        have hgt : 3 < U.card := hsmall U hdet
        exact by omega
      have hmid : MiddleConnected f 4 5 :=
        Zpd.PaperM2.CubeFiltration.middleConnected_of_lowMarginalKernel (q := 4) hK
      have hdel : ImmediateDetectedDeletion f 4 5 :=
        immediateDetectedDeletion_of_property_apply
          (immediateDeletionProperty_of_gridDeletion F 8) f 5
      have hconn : ActiveConnected f 5 :=
        activeConnected_of_immediateDeletion_of_middleConnected
          (q := 4) (u := 5) (m := 8) (α := f)
          (by norm_num) (by norm_num) (by intro s hs; omega) hdel hmid
      have hcover : SingletonCover 8 5 :=
        singletonCover_source (d := 6) (m := 8) (by norm_num) (by norm_num) (by norm_num)
      exact exists_smul_of_activeConnected
        (F := F) (m := 8) (d := 6) (u := 5) (by norm_num) hcover hconn hP

/-- The corrected source theorem for matrix size `d = 6` in every degree
inside the source range `m < 9`.  The only new boundary case is `m = 8`
(`paper_thm_source_six_even`); `m = 7` is the canonical low odd boundary and
all smaller degrees descend to matrix sizes `k ≤ 5`. -/
theorem paper_thm_source_six (m : ℕ) :
    Zpd.PaperM2.paper_thm_source_statement F 6 m := by
  intro hd hsource f g hZ
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hk2 : 2 ≤ r + 2 := by omega
    have hkd : r + 2 ≤ 6 := by omega
    have hsource_k : m < 2 * (r + 2) - 3 := by omega
    by_cases hle : r + 2 ≤ 5
    · exact Zpd.PaperM2.BlockAscent.paper_thm_source_of_small_dim F hk2 hkd
        hsource_k (Zpd.PaperM2.LowBoundary.paper_thm_source_of_le_five F (r + 2) m hle)
        hd hsource f g hZ
    · have hr4 : r = 4 := by omega
      subst r
      subst m
      exact paper_thm_source_six_even hd hsource f g hZ
  · have hk2 : 2 ≤ r + 3 := by omega
    have hkd : r + 3 ≤ 6 := by omega
    have hsource_k : m < 2 * (r + 3) - 3 := by omega
    by_cases hle : r + 3 ≤ 5
    · exact Zpd.PaperM2.BlockAscent.paper_thm_source_of_small_dim F hk2 hkd
        hsource_k (Zpd.PaperM2.LowBoundary.paper_thm_source_of_le_five F (r + 3) m hle)
        hd hsource f g hZ
    · have hr3 : r = 3 := by omega
      subst r
      subst m
      have hodd : Zpd.PaperM2.paper_thm_source_statement F 6 7 :=
        Zpd.PaperM2.LowBoundary.paper_thm_source_odd_of_q_le_four (F := F) (q := 3)
          (by norm_num)
      exact hodd hd hsource f g hZ

/-- Unconditional source theorem for every matrix size `d ≤ 6`, over every
field.  This supersedes the P115 low-boundary range `d ≤ 5`. -/
theorem paper_thm_source_of_le_six (d m : ℕ) (hd6 : d ≤ 6) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  by_cases hd5 : d ≤ 5
  · exact Zpd.PaperM2.LowBoundary.paper_thm_source_of_le_five F d m hd5
  · have hd6eq : d = 6 := by omega
    subst d
    exact paper_thm_source_six m

end Zpd.PaperM2.Integration
