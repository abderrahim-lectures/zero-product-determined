import Research.Zpd.PaperNullstellensatzM2TotalSumReduction
import Research.Zpd.PaperNullstellensatzM2MiddleLevel
import Research.Zpd.PaperNullstellensatzM2Coarsening

/-!
# Zero-total source interfaces

This canonical module connects the two remaining zero-total routes to the
already-proved source reduction `paper_thm_source_of_zeroTotal`:

* `SourceZeroTotalActive`: active-graph connectivity of every zero-total
  coefficient vector at maximal size `min (d-1) m` in the source range;
* `SourceZeroTotalMiddleConnected` together with the immediate-deletion
  property `ImmediateDeletionProperty` (the detected-corollary form of the
  P106 hyperplane tensor-deletion theorem).

No connectivity or deletion assertion is proved here; the module only records
the exact canonical interfaces and derives `paper_thm_source_statement` from
them without hidden assumptions.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F] {m d : ℕ}

/-- Active connectivity of every zero-total coefficient vector at the maximal
source size `min (d-1) m`, uniformly over the positive source range. -/
def SourceZeroTotalActive (F : Type*) [Field F] (d m : ℕ) : Prop :=
  ∀ (_hd : 2 ≤ d) (_hm : 1 ≤ m) (_hsource : m < 2 * d - 3)
    (f : Zpd.PaperM2.Pm F m),
    (∑ σ : Equiv.Perm (Fin m), f σ) = 0 →
      ActiveConnected f (min (d - 1) m)

/-- Middle-level connectivity of every zero-total coefficient vector at
`m / 2`, again uniformly over the source range. -/
def SourceZeroTotalMiddleConnected (F : Type*) [Field F] (d m : ℕ) : Prop :=
  ∀ (_hd : 2 ≤ d) (_hm : 1 ≤ m) (_hsource : m < 2 * d - 3)
    (f : Zpd.PaperM2.Pm F m),
    (∑ σ : Equiv.Perm (Fin m), f σ) = 0 →
      MiddleConnected f (m / 2) (min (d - 1) m)

/-- Detected-corollary form of the P106 hyperplane tensor-deletion theorem:
above the middle level `m < 2 * |W|`, every detected set `W` has a detected
immediate subset. -/
def ImmediateDeletionProperty (F : Type*) [Field F] (m : ℕ) : Prop :=
  ∀ (f : Zpd.PaperM2.Pm F m) (W : Finset (Fin m)),
    m < 2 * W.card → Detected f W → ∃ a ∈ W, Detected f (W.erase a)

/-- If `m / 2 < s`, then `m < 2 * s`; this is the arithmetic condition under
which immediate deletion applies. -/
lemma lt_two_mul_of_half_lt {m s : ℕ} (h : m / 2 < s) : m < 2 * s := by
  have h' : m < s * 2 := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mp h
  exact lt_of_lt_of_eq h' (Nat.mul_comm s 2)

/-- In the source range, `m / 2 ≤ min (d - 1) m`. -/
lemma half_le_maximal_source {m d : ℕ} (hd : 2 ≤ d) (hsource : m < 2 * d - 3) :
    m / 2 ≤ min (d - 1) m := by
  apply le_min
  · have hlt : m < d * 2 := by omega
    have hdiv : m / 2 < d :=
      (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr hlt
    exact Nat.le_sub_one_of_lt hdiv
  · exact Nat.div_le_self m 2

/-- General immediate deletion on the middle level for any coefficient
vector, obtained from `ImmediateDeletionProperty`. -/
theorem immediateDetectedDeletion_of_property_apply
    (hdel : ImmediateDeletionProperty F m) (α : Equiv.Perm (Fin m) → F) (u : ℕ) :
    ImmediateDetectedDeletion α (m / 2) u := by
  intro W _hW _hmid hlt hdet
  exact hdel α W hlt hdet

/-- Middle connectivity plus the detected immediate-deletion property implies
active connectivity for every zero-total coefficient vector in the source
range. -/
theorem sourceZeroTotalActive_of_sourceMiddle
    (hmid : SourceZeroTotalMiddleConnected F d m)
    (hdel : ImmediateDeletionProperty F m) :
    SourceZeroTotalActive F d m := by
  intro hd hm hsource f hf
  have hqu : m / 2 ≤ min (d - 1) m := half_le_maximal_source hd hsource
  exact activeConnected_of_immediateDeletion_of_middleConnected
    hqu (min_le_right (d - 1) m) (fun s hs => lt_two_mul_of_half_lt hs)
    (immediateDetectedDeletion_of_property_apply hdel f (min (d - 1) m))
    (hmid hd hm hsource f hf)

/-- A zero-total active-connectivity proof gives `ZeroTotalSourceProperty`
inside the source range. -/
theorem zeroTotalSourceProperty_of_sourceActive
    (h : SourceZeroTotalActive F d m) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) :
    ZeroTotalSourceProperty F d m := by
  intro f g hZ hf hg
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  have hu : min (d - 1) m < d := by
    exact lt_of_le_of_lt (min_le_left (d - 1) m)
      (Nat.sub_lt (by omega) Nat.zero_lt_one)
  have hcover : SingletonCover m (min (d - 1) m) :=
    singletonCover_source hd hm hsource
  exact exists_smul_of_activeConnected hu hcover (h hd hm hsource f hf) hP

/-- The source theorem follows from zero-total active connectivity through the
canonical `paper_thm_source_of_zeroTotal` reduction (nonzero total sums are
already discharged there). -/
theorem paper_thm_source_of_sourceActive
    (h : SourceZeroTotalActive F d m) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  intro hd hsource f g hZ
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst m
    exact partitionProp_of_lt (by omega) hP
  · by_cases hf : (∑ σ : Equiv.Perm (Fin m), f σ) = 0
    · by_cases hg : (∑ σ : Equiv.Perm (Fin m), g σ) = 0
      · exact zeroTotalSourceProperty_of_sourceActive h hd hm hsource f g hZ hf hg
      · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_g_ne_zero
          f g hd hm hsource hP hg
    · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
        f g hd hm hsource hP hf

/-- The source theorem follows from middle-level connectivity plus immediate
detected deletion. -/
theorem paper_thm_source_of_sourceMiddle
    (hmid : SourceZeroTotalMiddleConnected F d m)
    (hdel : ImmediateDeletionProperty F m) :
    Zpd.PaperM2.paper_thm_source_statement F d m :=
  paper_thm_source_of_sourceActive (sourceZeroTotalActive_of_sourceMiddle hmid hdel)

end Zpd.PaperM2.Integration
