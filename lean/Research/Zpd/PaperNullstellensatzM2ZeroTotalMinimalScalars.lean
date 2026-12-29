import Research.Zpd.PaperNullstellensatzM2FiniteNondegenerate

/-!
# Minimal-block form of the finite nondegenerate shift criterion

On a source-detected block, the scalar supplied by `PartitionProp` is unique.
Refining a detected block to an inclusion-minimal detected subset preserves
that scalar.  Consequently every relevant cancellation ratio already occurs
on a minimal detected allowed block; the permutation witness in P146's
`relevantSourceBlocks` is redundant.

The minimal detected allowed blocks form an antichain.  Sperner's theorem
therefore bounds the number of exceptional shift scalars by
`m.choose (m / 2)`, independently of the coefficient vectors.  The final
zero-total wrapper deliberately retains its `NondegenerateZeroTotalPartitionProperty`
premise: the scalar-avoidance theorem proved here is only a normalization step.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ZeroTotalMinimalScalars

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GenericNondegenerate
open Zpd.PaperM2.FiniteNondegenerate

universe u

variable {F : Type u} [Field F]
variable {m d : ℕ}
variable {α β : Equiv.Perm (Fin m) → F}

/-- A canonical choice of the local partition scalar on an allowed label set.
The value outside the allowed range is irrelevant and is set to zero. -/
noncomputable def chosenPartitionScalar {α β : Equiv.Perm (Fin m) → F} {d : ℕ}
    (hP : PartitionProp α β d) (U : Finset (Fin m)) : F :=
  if hU : U.card < d then Classical.choose (hP U hU) else 0

/-- The chosen scalar satisfies the original block equation on every word. -/
lemma chosenPartitionScalar_spec {α β : Equiv.Perm (Fin m) → F} {d : ℕ}
    (hP : PartitionProp α β d) {U : Finset (Fin m)} (hU : U.card < d) :
    ∀ σ : Equiv.Perm (Fin m),
      partSum β U σ = chosenPartitionScalar hP U * partSum α U σ := by
  unfold chosenPartitionScalar
  rw [dite_eq_left hU]
  exact Classical.choose_spec (hP U hU)

/-- On a nonzero source block, any other block scalar equals the chosen one. -/
lemma chosenPartitionScalar_eq {α β : Equiv.Perm (Fin m) → F} {d : ℕ}
    (hP : PartitionProp α β d) {U : Finset (Fin m)} (hU : U.card < d)
    {lam : F} (hlam : ∀ σ : Equiv.Perm (Fin m),
      partSum β U σ = lam * partSum α U σ)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum α U σ ≠ 0) :
    chosenPartitionScalar hP U = lam := by
  have hchosen := chosenPartitionScalar_spec hP hU
  exact lam_eq_of_subset (Finset.Subset.refl U) hchosen hlam σ hσ

/-- Inclusion-minimal detected sets among the label sets allowed at depth `d`. -/
noncomputable def minimalDetectedLabelSets
    (α : Equiv.Perm (Fin m) → F) (d : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun U => U.card < d ∧ MinimalDetected α U)

/-- The negative local scalars on minimal detected allowed blocks.  This is a
one-label-set indexing set, unlike `relevantSourceBlocks`, which also carries
an arbitrary permutation witness. -/
noncomputable def minimalPartitionScalars {α β : Equiv.Perm (Fin m) → F} {d : ℕ}
    (hP : PartitionProp α β d) : Finset F :=
  (minimalDetectedLabelSets α d).image (fun U => -chosenPartitionScalar hP U)

/-- On a relevant block, its cancellation ratio is the negative of the unique
chosen partition scalar. -/
lemma relevant_ratio_eq_neg_chosenPartitionScalar
    {α β : Equiv.Perm (Fin m) → F} {d : ℕ}
    (hP : PartitionProp α β d) {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hU : U.card < d) (hσ : partSum α U σ ≠ 0) :
    -partSum β U σ / partSum α U σ = -chosenPartitionScalar hP U := by
  apply (div_eq_iff hσ).mpr
  calc
    -partSum β U σ = -(chosenPartitionScalar hP U * partSum α U σ) := by
      rw [chosenPartitionScalar_spec hP hU σ]
    _ = -chosenPartitionScalar hP U * partSum α U σ := (neg_mul _ _).symm

/-- **Exact minimal-block characterization.** Every relevant ratio is moved
from its arbitrary source witness to a minimal detected subset, with the same
scalar by refinement.  Conversely, every minimal detected allowed block and
any of its source witnesses produces a relevant ratio. -/
theorem relevantCancellationScalars_eq_minimalPartitionScalars
    {α β : Equiv.Perm (Fin m) → F} {d : ℕ} (hP : PartitionProp α β d) :
    relevantCancellationScalars α β d = minimalPartitionScalars hP := by
  ext c
  constructor
  · intro hc
    obtain ⟨⟨U, σ⟩, hz, hcval⟩ := Finset.mem_image.mp hc
    have hzdata := Finset.mem_filter.mp hz
    have hU : U.card < d := hzdata.2.1
    have hσ : partSum α U σ ≠ 0 := hzdata.2.2
    have hUdet : Detected α U := ⟨σ, hσ⟩
    obtain ⟨A, hAU, hAmin⟩ := exists_minimalDetected_subset hUdet
    have hAcard : A.card < d :=
      lt_of_le_of_lt (Finset.card_le_card hAU) hU
    obtain ⟨τ, hτ⟩ := hAmin.1
    have hscalar : chosenPartitionScalar hP A = chosenPartitionScalar hP U :=
      lam_eq_of_subset hAU (chosenPartitionScalar_spec hP hAcard)
        (chosenPartitionScalar_spec hP hU) τ hτ
    apply Finset.mem_image.mpr
    refine ⟨A, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAcard, hAmin⟩
    · calc
        -chosenPartitionScalar hP A = -chosenPartitionScalar hP U :=
          congrArg Neg.neg hscalar
        _ = -partSum β U σ / partSum α U σ :=
          (relevant_ratio_eq_neg_chosenPartitionScalar hP hU hσ).symm
        _ = c := hcval
  · intro hc
    obtain ⟨A, hA, hcval⟩ := Finset.mem_image.mp hc
    have hAdata := Finset.mem_filter.mp hA
    obtain ⟨σ, hσ⟩ := hAdata.2.2.1
    apply Finset.mem_image.mpr
    refine ⟨(A, σ), ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ (A, σ), hAdata.2.1, hσ⟩
    · calc
        -partSum β A σ / partSum α A σ = -chosenPartitionScalar hP A :=
          relevant_ratio_eq_neg_chosenPartitionScalar hP hAdata.2.1 hσ
        _ = c := hcval

/-- Avoiding the minimal-block scalars is exactly the same normalization
condition as avoiding P146's relevant ratios. -/
theorem nondegeneratePartitionPair_add_smul_iff_notMem_minimalPartitionScalars
    {α β : Equiv.Perm (Fin m) → F} {d : ℕ} (hP : PartitionProp α β d) {c : F} :
    NondegeneratePartitionPair α (β + c • α) d ↔
      c ∉ minimalPartitionScalars hP := by
  have hset := relevantCancellationScalars_eq_minimalPartitionScalars hP
  rw [nondegeneratePartitionPair_add_smul_iff_notMem_relevant hP, hset]

/-- The exact characterization gives a bound by minimal detected label sets,
with no factor for the permutations occurring in a block. -/
lemma card_relevantCancellationScalars_le_minimalDetectedLabelSets
    {α β : Equiv.Perm (Fin m) → F} {d : ℕ} (hP : PartitionProp α β d) :
    (relevantCancellationScalars α β d).card ≤
      (minimalDetectedLabelSets α d).card := by
  calc
    (relevantCancellationScalars α β d).card =
        (minimalPartitionScalars hP).card :=
      congrArg Finset.card (relevantCancellationScalars_eq_minimalPartitionScalars hP)
    _ ≤ (minimalDetectedLabelSets α d).card := by
      unfold minimalPartitionScalars
      exact Finset.card_image_le

/-- Distinct minimal detected sets cannot be ordered by inclusion: otherwise
the larger one would have a detected proper subset. -/
lemma minimalDetectedLabelSets_antichain (α : Equiv.Perm (Fin m) → F) (d : ℕ) :
    IsAntichain (· ⊆ ·)
      (↑(minimalDetectedLabelSets α d) : Set (Finset (Fin m))) := by
  intro U hU V hV hUVne hUV
  have hUdata := Finset.mem_filter.mp hU
  have hVdata := Finset.mem_filter.mp hV
  have hproper : U ⊂ V := Finset.ssubset_iff_subset_ne.mpr ⟨hUV, hUVne⟩
  exact hVdata.2.2.2 U hproper hUdata.2.2.1

/-- Sperner's theorem bounds the minimal detected family by the middle
binomial coefficient, independently of its coefficients and of `d`. -/
lemma card_minimalDetectedLabelSets_le_choose
    (α : Equiv.Perm (Fin m) → F) (d : ℕ) :
    (minimalDetectedLabelSets α d).card ≤ m.choose (m / 2) := by
  have hbound := (minimalDetectedLabelSets_antichain α d).sperner
  rw [Fintype.card_fin] at hbound
  exact hbound

/-- The relevant exceptional set has at most `m.choose (m / 2)` elements. -/
lemma card_relevantCancellationScalars_le_choose
    {α β : Equiv.Perm (Fin m) → F} {d : ℕ} (hP : PartitionProp α β d) :
    (relevantCancellationScalars α β d).card ≤ m.choose (m / 2) := by
  exact (card_relevantCancellationScalars_le_minimalDetectedLabelSets hP).trans
    (card_minimalDetectedLabelSets_le_choose α d)

/-- At the first open source parameter `(7,10)`, there are at most 252 relevant
exceptional scalars.  The arithmetic evaluation is a named exact step. -/
lemma card_relevantCancellationScalars_le_252_seven_ten
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) :
    (relevantCancellationScalars α β 7).card ≤ 252 := by
  have hbound := card_relevantCancellationScalars_le_choose hP
  have hchoose : (10 : ℕ).choose (10 / 2) = 252 := of_decide_eq_true rfl
  rw [hchoose] at hbound
  exact hbound

/-- At the q=6 source parameter `(8,12)`, there are at most 924 relevant
exceptional scalars, again by exact evaluation of the middle coefficient. -/
lemma card_relevantCancellationScalars_le_924_eight_twelve
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 12) → F}
    (hP : PartitionProp α β 8) :
    (relevantCancellationScalars α β 8).card ≤ 924 := by
  have hbound := card_relevantCancellationScalars_le_choose hP
  have hchoose : (12 : ℕ).choose (12 / 2) = 924 := of_decide_eq_true rfl
  rw [hchoose] at hbound
  exact hbound

/-- A finite field larger than the actual minimal detected family supplies a
nondegenerate target shift. -/
theorem exists_nondegeneratePartitionPair_add_smul_of_minimalDetected_card
    [Fintype F] {α β : Equiv.Perm (Fin m) → F} {d : ℕ}
    (hP : PartitionProp α β d)
    (hcard : (minimalDetectedLabelSets α d).card < Fintype.card F) :
    ∃ c : F, NondegeneratePartitionPair α (β + c • α) d := by
  apply exists_nondegeneratePartitionPair_add_smul_of_exceptional_card hP
  exact lt_of_le_of_lt
    (card_relevantCancellationScalars_le_minimalDetectedLabelSets hP) hcard

/-- Uniform finite-field normalization criterion using the Sperner bound.
This is an existence theorem for a nondegenerate shift, not a proof of the
nondegenerate partition property itself. -/
theorem exists_nondegeneratePartitionPair_add_smul_of_choose_card
    [Fintype F] {α β : Equiv.Perm (Fin m) → F} {d : ℕ}
    (hP : PartitionProp α β d)
    (hcard : m.choose (m / 2) < Fintype.card F) :
    ∃ c : F, NondegeneratePartitionPair α (β + c • α) d := by
  apply exists_nondegeneratePartitionPair_add_smul_of_minimalDetected_card hP
  exact lt_of_le_of_lt (card_minimalDetectedLabelSets_le_choose α d) hcard

/-- Zero-total source reduction with the sharper uniform normalization bound.
The nondegenerate zero-total property remains an explicit, unproved premise. -/
theorem zeroTotalSourceProperty_of_nondegenerate_of_choose_card
    [Fintype F] {d m : ℕ}
    (hcard : m.choose (m / 2) < Fintype.card F)
    (h : NondegenerateZeroTotalPartitionProperty F d m) :
    Zpd.PaperM2.Integration.ZeroTotalSourceProperty F d m := by
  intro f g hZ hf hg
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  obtain ⟨c, hc⟩ := exists_nondegeneratePartitionPair_add_smul_of_choose_card hP hcard
  have hsum : (∑ σ : Equiv.Perm (Fin m), (g + c • f) σ) = 0 :=
    sum_add_smul_eq_zero hf hg
  obtain ⟨lam, hlam⟩ := h f (g + c • f) hc hf hsum
  exact ⟨lam - c, eq_smul_of_add_smul_eq_smul hlam⟩

end Zpd.PaperM2.ZeroTotalMinimalScalars
