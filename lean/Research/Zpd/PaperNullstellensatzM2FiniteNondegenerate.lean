import Research.Zpd.PaperNullstellensatzM2GenericNondegenerate

/-!
# Finite-field nondegenerate normalization

The generic nondegenerate shift avoids only ratios coming from allowed blocks
with nonzero source sum.  Ratios on source-zero blocks are irrelevant to
nondegeneracy.  Isolating this smaller exceptional set gives a constructive
cardinality criterion over finite fields, with no connectivity hypothesis.
The final wrappers recover the original target and preserve zero totals.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FiniteNondegenerate

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GenericNondegenerate

universe u

variable {F : Type u} [Field F]
variable {m d : ℕ}
variable {α β : Equiv.Perm (Fin m) → F}

/-- Label sets whose staircase partitions occur in `PartitionProp α β d`. -/
noncomputable def allowedLabelSets (m d : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun U => U.card < d)

/-- The allowed staircase blocks with nonzero source sum.  Only these blocks
can force the scalar of a nondegenerate shifted pair to vanish. -/
noncomputable def relevantSourceBlocks
    (α : Equiv.Perm (Fin m) → F) (d : ℕ) :
    Finset (Finset (Fin m) × Equiv.Perm (Fin m)) :=
  Finset.univ.filter (fun z => z.1.card < d ∧ partSum α z.1 z.2 ≠ 0)

/-- The shift scalars which can cancel the shifted local scalar on a relevant
source block.  This is smaller than the all-block `cancellationScalars` set. -/
noncomputable def relevantCancellationScalars
    (α β : Equiv.Perm (Fin m) → F) (d : ℕ) : Finset F :=
  (relevantSourceBlocks α d).image
    (fun z => -partSum β z.1 z.2 / partSum α z.1 z.2)

/-- Every relevant exceptional scalar belongs to the original all-block
exceptional set; the converse is not needed and is generally false. -/
lemma relevantCancellationScalars_subset :
    relevantCancellationScalars α β d ⊆ cancellationScalars β α := by
  intro c hc
  obtain ⟨z, _hz, hzc⟩ := Finset.mem_image.mp hc
  apply Finset.mem_image.mpr
  exact ⟨z, Finset.mem_univ z, hzc⟩

/-- The relevant block index set embeds in the product of allowed label sets
and all words, giving a uniform bound independent of the coefficients. -/
lemma card_relevantSourceBlocks_le :
    (relevantSourceBlocks α d).card ≤
      (allowedLabelSets m d).card * m.factorial := by
  have hsub : relevantSourceBlocks α d ⊆
      allowedLabelSets m d ×ˢ
        (Finset.univ : Finset (Equiv.Perm (Fin m))) := by
    intro z hz
    have hzdata := Finset.mem_filter.mp hz
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ z.1, hzdata.2.1⟩
    · exact Finset.mem_univ z.2
  calc
    (relevantSourceBlocks α d).card ≤
        (allowedLabelSets m d ×ˢ
          (Finset.univ : Finset (Equiv.Perm (Fin m)))).card :=
      Finset.card_le_card hsub
    _ = (allowedLabelSets m d).card *
        (Finset.univ : Finset (Equiv.Perm (Fin m))).card :=
      Finset.card_product _ _
    _ = (allowedLabelSets m d).card * m.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Avoiding the relevant ratios makes `β + c • α` nondegenerate.  The proof
uses only the original partition equations and a nonzero source block sum. -/
theorem nondegeneratePartitionPair_add_smul_of_notMem_relevant
    (hP : PartitionProp α β d) {c : F}
    (hc : c ∉ relevantCancellationScalars α β d) :
    NondegeneratePartitionPair α (β + c • α) d := by
  have shift_eq : ∀ (U : Finset (Fin m)) (mu : F),
      (∀ σ : Equiv.Perm (Fin m), partSum β U σ = mu * partSum α U σ) →
      ∀ σ : Equiv.Perm (Fin m),
        partSum (β + c • α) U σ = (mu + c) * partSum α U σ := by
    intro U mu hmu σ
    calc
      partSum (β + c • α) U σ = partSum β U σ + c * partSum α U σ := by
        rw [partSum_add, partSum_smul]
      _ = (mu + c) * partSum α U σ := by
        rw [hmu σ]
        ring
  have hPshift : PartitionProp α (β + c • α) d := by
    intro U hU
    obtain ⟨mu, hmu⟩ := hP U hU
    exact ⟨mu + c, shift_eq U mu hmu⟩
  refine ⟨hPshift, ?_⟩
  intro U hU hdet
  obtain ⟨mu, hmu⟩ := hP U hU
  refine ⟨mu + c, ?_, shift_eq U mu hmu⟩
  intro hzero
  obtain ⟨σ, hσ⟩ := hdet
  have hcneg : c = -mu := by
    linear_combination hzero
  have hceq : c = -partSum β U σ / partSum α U σ := by
    apply (eq_div_iff hσ).mpr
    calc
      c * partSum α U σ = (-mu) * partSum α U σ := by rw [hcneg]
      _ = -(mu * partSum α U σ) := by ring
      _ = -partSum β U σ := by rw [hmu σ]
  apply hc
  apply Finset.mem_image.mpr
  refine ⟨(U, σ), ?_, hceq.symm⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ (U, σ), hU, hσ⟩

/-- Conversely, every relevant exceptional scalar really does obstruct
nondegeneracy: it makes the shifted block zero at the source witness. -/
theorem notMem_relevant_of_nondegeneratePartitionPair_add_smul
    {c : F} (h : NondegeneratePartitionPair α (β + c • α) d) :
    c ∉ relevantCancellationScalars α β d := by
  intro hc
  obtain ⟨⟨U, σ⟩, hz, hcval⟩ := Finset.mem_image.mp hc
  have hzdata := Finset.mem_filter.mp hz
  have hU : U.card < d := hzdata.2.1
  have hσ : partSum α U σ ≠ 0 := hzdata.2.2
  obtain ⟨lam, hlamne, hlam⟩ := h.2 U hU ⟨σ, hσ⟩
  have hnum : -partSum β U σ = c * partSum α U σ :=
    (div_eq_iff hσ).mp hcval
  have hzero : partSum (β + c • α) U σ = 0 := by
    rw [partSum_add, partSum_smul]
    linear_combination -hnum
  have hshift := hlam σ
  rw [hzero] at hshift
  have hprod : lam * partSum α U σ ≠ 0 := mul_ne_zero hlamne hσ
  exact hprod hshift.symm

/-- Exact scalar-transport characterization: under the original partition
relation, `β + c • α` is nondegenerate precisely when `c` avoids the relevant
source-block ratios. -/
theorem nondegeneratePartitionPair_add_smul_iff_notMem_relevant
    (hP : PartitionProp α β d) {c : F} :
    NondegeneratePartitionPair α (β + c • α) d ↔
      c ∉ relevantCancellationScalars α β d := by
  constructor
  · exact notMem_relevant_of_nondegeneratePartitionPair_add_smul
  · exact nondegeneratePartitionPair_add_smul_of_notMem_relevant hP

/-- The number of exceptional scalars is at most the number of relevant
source blocks, because the exceptional set is an image of that block set. -/
lemma card_relevantCancellationScalars_le :
    (relevantCancellationScalars α β d).card ≤
      (relevantSourceBlocks α d).card := by
  exact Finset.card_image_le

/-- If the exceptional scalars do not exhaust a finite field, some target
shift is nondegenerate.  This is the sharpest cardinality form of the exact
avoidance characterization. -/
theorem exists_nondegeneratePartitionPair_add_smul_of_exceptional_card
    [Fintype F] (hP : PartitionProp α β d)
    (hcard : (relevantCancellationScalars α β d).card < Fintype.card F) :
    ∃ c : F, NondegeneratePartitionPair α (β + c • α) d := by
  have hsmall : (relevantCancellationScalars α β d).card <
      (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    exact hcard
  obtain ⟨c, _hcuniv, hc⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hsmall
  exact ⟨c, nondegeneratePartitionPair_add_smul_of_notMem_relevant hP hc⟩

/-- A finite field with more elements than relevant source blocks supplies a
nondegenerate target shift.  This criterion avoids computing the ratio image. -/
theorem exists_nondegeneratePartitionPair_add_smul_of_relevant_card
    [Fintype F] (hP : PartitionProp α β d)
    (hcard : (relevantSourceBlocks α d).card < Fintype.card F) :
    ∃ c : F, NondegeneratePartitionPair α (β + c • α) d := by
  apply exists_nondegeneratePartitionPair_add_smul_of_exceptional_card hP
  exact lt_of_le_of_lt card_relevantCancellationScalars_le hcard

/-- The explicit uniform finite-field criterion: more field elements than
`(#allowed label sets) * m!` guarantee a nondegenerate target shift. -/
theorem exists_nondegeneratePartitionPair_add_smul_of_fintypeCard
    [Fintype F] (hP : PartitionProp α β d)
    (hcard : (allowedLabelSets m d).card * m.factorial < Fintype.card F) :
    ∃ c : F, NondegeneratePartitionPair α (β + c • α) d := by
  apply exists_nondegeneratePartitionPair_add_smul_of_relevant_card hP
  exact lt_of_le_of_lt card_relevantSourceBlocks_le hcard

/-- A zero source has no relevant blocks, so its relevant exceptional set is
empty.  In particular the scalar zero is permitted for the zero pair. -/
lemma relevantCancellationScalars_zero :
    relevantCancellationScalars (0 : Equiv.Perm (Fin m) → F) 0 d = ∅ := by
  have hblocks : relevantSourceBlocks (0 : Equiv.Perm (Fin m) → F) d = ∅ := by
    ext z
    constructor
    · intro hz
      have hne := (Finset.mem_filter.mp hz).2.2
      exact (hne (partSum_zero z.1 z.2)).elim
    · intro hz
      exact (Finset.notMem_empty z hz).elim
  unfold relevantCancellationScalars
  rw [hblocks, Finset.image_empty]

/-- By contrast, the original all-block exceptional set of the zero pair
contains zero: every one of its generators is the division `0 / 0 = 0`. -/
lemma zero_mem_cancellationScalars_zero :
    (0 : F) ∈ cancellationScalars
      (0 : Equiv.Perm (Fin m) → F) 0 := by
  apply Finset.mem_image.mpr
  refine ⟨(∅, 1), Finset.mem_univ _, ?_⟩
  rw [partSum_zero, neg_zero, zero_div]

/-- Under the uniform cardinality bound, nondegenerate instances of the pure
partition lemma imply every instance, by reversing the target shift. -/
theorem partitionLemma_of_nondegenerate_of_fintypeCard
    [Fintype F]
    (hcard : (allowedLabelSets m d).card * m.factorial < Fintype.card F)
    (h : NondegeneratePartitionLemma F d m) : PartitionLemma F d m := by
  intro α β hP
  obtain ⟨c, hc⟩ :=
    exists_nondegeneratePartitionPair_add_smul_of_fintypeCard hP hcard
  obtain ⟨lam, hlam⟩ := h α (β + c • α) hc
  exact ⟨lam - c, eq_smul_of_add_smul_eq_smul hlam⟩

/-- Under the same cardinality bound, the nondegenerate zero-total property
proves the full zero-total source residual; both totals are preserved. -/
theorem zeroTotalSourceProperty_of_nondegenerate_of_fintypeCard
    [Fintype F]
    (hcard : (allowedLabelSets m d).card * m.factorial < Fintype.card F)
    (h : NondegenerateZeroTotalPartitionProperty F d m) :
    Zpd.PaperM2.Integration.ZeroTotalSourceProperty F d m := by
  intro f g hZ hf hg
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  obtain ⟨c, hc⟩ :=
    exists_nondegeneratePartitionPair_add_smul_of_fintypeCard hP hcard
  have hsum : (∑ σ : Equiv.Perm (Fin m), (g + c • f) σ) = 0 :=
    sum_add_smul_eq_zero hf hg
  obtain ⟨lam, hlam⟩ := h f (g + c • f) hc hf hsum
  exact ⟨lam - c, eq_smul_of_add_smul_eq_smul hlam⟩

/-- Source-statement wrapper for the finite-field zero-total reduction.  This
is an interface theorem, not a proof of the nondegenerate premise itself. -/
theorem paper_thm_source_of_nondegenerateZeroTotal_of_fintypeCard
    [Fintype F]
    (hcard : (allowedLabelSets m d).card * m.factorial < Fintype.card F)
    (h : NondegenerateZeroTotalPartitionProperty F d m) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  apply Zpd.PaperM2.Integration.paper_thm_source_of_zeroTotal
  exact zeroTotalSourceProperty_of_nondegenerate_of_fintypeCard hcard h

end Zpd.PaperM2.FiniteNondegenerate
