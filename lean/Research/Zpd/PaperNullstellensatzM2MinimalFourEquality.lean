import Research.Zpd.PaperNullstellensatzM2MinimalUnionClosure
import Research.Zpd.PaperNullstellensatzM2MinimalComplement

/-!
# The equality case in the minimal-four union argument

At the even boundary, two meeting minimal detected four-sets have an allowed
union as soon as `q ≥ 6`.  Thus only a disjoint pair can obstruct the union
argument at `q = 6`.  This file turns that observation into an exact case
decomposition; it does not prove the remaining disjoint-pair branch.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.MinimalFourEquality

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.DepthFourReduction
open Zpd.PaperM2.MinimalUnionClosure

variable {F : Type*} [Field F]

/-- Meeting inclusion-minimal detected four-sets have allowed pairwise unions
at every even boundary with `q ≥ 6`. -/
theorem detectedUnionConnected_of_six_le_of_minimal_four_intersecting
    {q : ℕ} (hq : 6 ≤ q) {α : Equiv.Perm (Fin (2 * q)) → F}
    (hcard : ∀ T : Finset (Fin (2 * q)), MinimalDetected α T → T.card = 4)
    (hinter : ∀ T V : Finset (Fin (2 * q)),
      MinimalDetected α T → MinimalDetected α V → ¬ Disjoint T V) :
    DetectedUnionConnected α (q + 2) := by
  apply detectedUnionConnected_of_minimalDetected_union
  intro T V hTmin hVmin
  have hTcard := hcard T hTmin
  have hVcard := hcard V hVmin
  have hnotdisj := hinter T V hTmin hVmin
  have hinterpos : 0 < (T ∩ V).card := by
    apply Finset.card_pos.mpr
    by_contra hempty
    have hi : T ∩ V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    exact hnotdisj (Finset.disjoint_iff_inter_eq_empty.mpr hi)
  have hsum := Finset.card_union_add_card_inter T V
  have hfinal : (T ∪ V).card < q + 2 := by
    omega; done
  exact hfinal

/-- The pairwise-intersecting uniform minimal-four branch is closed at every
`q ≥ 6`, including the equality case `q = 6`. -/
theorem exists_smul_of_six_le_of_minimal_four_intersecting
    {q : ℕ} (hq : 6 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2))
    (hcard : ∀ T : Finset (Fin (2 * q)), MinimalDetected α T → T.card = 4)
    (hinter : ∀ T V : Finset (Fin (2 * q)),
      MinimalDetected α T → MinimalDetected α V → ¬ Disjoint T V) :
    ∃ lam : F, β = lam • α := by
  have hd : 2 ≤ q + 2 := by
    omega; done
  have hm : 1 ≤ 2 * q := by
    omega; done
  have hsource : 2 * q < 2 * (q + 2) - 3 := by
    omega; done
  have hconn := detectedUnionConnected_of_six_le_of_minimal_four_intersecting
    (F := F) hq hcard hinter
  exact exists_smul_of_unionConnected_source hd hm hsource hP hconn

/-- At `q = 6`, a minimal detected four-set synchronizes with every disjoint
non-four minimal detected set.  The non-four set has at most six labels by the
minimal-complement bound and at least five by the low-margin hypothesis, so
its detected complement is allowed. -/
theorem scalar_eq_of_disjoint_minimal_four_of_nonfour
    {α β : Equiv.Perm (Fin 12) → F}
    (hP : PartitionProp α β 8)
    (hK : Zpd.PaperM2.CubeFiltrationKernel.LowMarginKernel α 4)
    {A D : Finset (Fin 12)}
    (hAmin : MinimalDetected α A) (_hAcard : A.card = 4)
    (hDmin : MinimalDetected α D) (hDne : D.card ≠ 4)
    (hdisj : Disjoint A D) {lamA lamD : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hD : ∀ σ, partSum β D σ = lamD * partSum α D σ) :
    lamA = lamD := by
  have hDlower := four_le_card_of_lowMarginKernel_four (q := 6) hK hDmin
  have hDupper := Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even
    (q := 6) hDmin
  have hCdet : Detected α Dᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hDmin
  have hCcard : Dᶜ.card < 8 := by
    rw [Finset.card_compl, Fintype.card_fin]
    have hfinal : 12 - D.card < 8 := by
      omega; done
    exact hfinal
  obtain ⟨lamC, hC⟩ := hP Dᶜ hCcard
  have hDC : lamD = lamC :=
    Zpd.PaperM2.ComplementBoundary.scalar_eq_compl_of_minimalDetected
      hDmin.1
      (Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hDmin)
      hD hC
  have hAD : A ⊆ Dᶜ := by
    intro x hxA
    exact Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj hxA)
  obtain ⟨σ, hσ⟩ := hAmin.1
  have hAC : lamA = lamC := lam_eq_of_subset hAD hA hC σ hσ
  exact hAC.trans hDC.symm

/-- The remaining uniform-four equality branch at `q = 6`: every minimal
detected set has four labels, and some two are disjoint.  The existence of the
pair is an explicit case hypothesis, not a proved existence theorem. -/
def DisjointUniformFourDepthFourPartitionProperty (F : Type*) [Field F] : Prop :=
  ∀ α β : Equiv.Perm (Fin 12) → F,
    PartitionProp α β 8 →
      Zpd.PaperM2.CubeFiltrationKernel.LowMarginKernel α 4 →
        (∀ T : Finset (Fin 12), MinimalDetected α T → T.card = 4) →
          (∃ T V : Finset (Fin 12), MinimalDetected α T ∧ MinimalDetected α V ∧
            Disjoint T V) →
            ∃ lam : F, β = lam • α

/-- At `q = 6`, the full depth-four property is exactly the conjunction of the
higher-minimal-rank branch and the uniform-four branch containing a disjoint
pair.  Pairwise-meeting uniform-four families need no additional premise. -/
theorem depthFourPartitionProperty_six_iff_higher_and_disjointUniform :
    DepthFourPartitionProperty F 6 ↔
      HigherMinimalDepthFourPartitionProperty F 6 ∧
        DisjointUniformFourDepthFourPartitionProperty F := by
  constructor
  · intro h
    constructor
    · intro α β hP hK _hhigher
      exact h α β hP hK
    · intro α β hP hK _hcard _hdisj
      exact h α β hP hK
  · rintro ⟨hHigher, hDisjoint⟩ α β hP hK
    by_cases hhigher : ∃ T : Finset (Fin 12), MinimalDetected α T ∧ 5 ≤ T.card
    · exact hHigher α β hP hK hhigher
    · push Not at hhigher
      have hcard : ∀ T : Finset (Fin 12), MinimalDetected α T → T.card = 4 := by
        intro T hTmin
        have hlower := four_le_card_of_lowMarginKernel_four hK hTmin
        have hupper := hhigher T hTmin
        have hfinal : T.card = 4 := by
          omega; done
        exact hfinal
      by_cases hdisj : ∃ T V : Finset (Fin 12),
          MinimalDetected α T ∧ MinimalDetected α V ∧ Disjoint T V
      · exact hDisjoint α β hP hK hcard hdisj
      · push Not at hdisj
        have hq : 6 ≤ 6 := Nat.le_refl 6
        exact exists_smul_of_six_le_of_minimal_four_intersecting
          hq hP hcard (fun T V hTmin hVmin => hdisj T V hTmin hVmin)

end Zpd.PaperM2.MinimalFourEquality
