import Research.Zpd.PaperNullstellensatzM2GenericCombination
import Research.Zpd.PaperNullstellensatzM2CubeFiltration
import Research.Zpd.PaperNullstellensatzM2SparseSupport
import Research.Zpd.PaperNullstellensatzM2GlobalRatioAssembly
import Research.Zpd.PaperNullstellensatzM2DirectAlgebra
import Research.Zpd.PaperNullstellensatzM2TotalSumReduction

/-!
# Generic removal of zero partition scalars

Over an infinite field, a target vector can be shifted by a generic scalar
multiple of its source vector.  The shift preserves `PartitionProp`, avoids
every finite block-cancellation scalar, and makes the local scalar nonzero on
every detected allowed partition.  Proportionality of the shifted pair is
equivalent to proportionality of the original pair.

This gives a genuine reduction of the unrestricted pure `PartitionLemma`: it
suffices to treat nondegenerate pairs, for which detected allowed partitions
coincide and the partition relation is symmetric.  The same shift preserves
zero totals, giving the analogous reduction for the corrected source theorem.
No middle-connectivity or residual-existence hypothesis is assumed.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.GenericNondegenerate

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F]
variable {m d : ℕ}
variable {α β : Equiv.Perm (Fin m) → F}

/-- A partition pair is nondegenerate when every detected allowed partition
has a nonzero local scalar.  Undetected allowed partitions carry no
proportionality requirement beyond the original `PartitionProp`. -/
def NondegeneratePartitionPair
    (α β : Equiv.Perm (Fin m) → F) (d : ℕ) : Prop :=
  PartitionProp α β d ∧
    ∀ U : Finset (Fin m), U.card < d → Detected α U →
      ∃ lam : F, lam ≠ 0 ∧
        ∀ σ : Equiv.Perm (Fin m), partSum β U σ = lam * partSum α U σ

/-- In a nondegenerate pair, source and target detect exactly the same allowed
partitions. -/
theorem detected_iff_of_nondegeneratePartitionPair
    (h : NondegeneratePartitionPair α β d) {U : Finset (Fin m)}
    (hU : U.card < d) : Detected β U ↔ Detected α U := by
  constructor
  · rintro ⟨σ, hσ⟩
    by_contra hnot
    have hzero : partSum α U σ = 0 := by
      by_contra hne
      exact hnot ⟨σ, hne⟩
    obtain ⟨lam, hlam⟩ := h.1 U hU
    rw [hlam σ, hzero, mul_zero] at hσ
    exact hσ rfl
  · intro hdet
    obtain ⟨lam, hlamne, hlam⟩ := h.2 U hU hdet
    obtain ⟨σ, hσ⟩ := hdet
    refine ⟨σ, ?_⟩
    rw [hlam σ]
    exact mul_ne_zero hlamne hσ

/-- Nondegeneracy makes the local scalars invertible, so both the partition
relation and the nondegeneracy condition hold in the opposite order. -/
theorem nondegeneratePartitionPair_symm
    (h : NondegeneratePartitionPair α β d) :
    NondegeneratePartitionPair β α d := by
  have hsymm : PartitionProp β α d := by
    intro U hU
    by_cases hdet : Detected α U
    · obtain ⟨lam, hlamne, hlam⟩ := h.2 U hU hdet
      refine ⟨lam⁻¹, ?_⟩
      intro σ
      rw [hlam σ, ← mul_assoc, inv_mul_cancel₀ hlamne, one_mul]
    · refine ⟨0, ?_⟩
      intro σ
      have hzero : partSum α U σ = 0 := by
        by_contra hne
        exact hdet ⟨σ, hne⟩
      rw [hzero, zero_mul]
  refine ⟨hsymm, ?_⟩
  intro U hU hdet
  have hdetα : Detected α U :=
    (detected_iff_of_nondegeneratePartitionPair h hU).mp hdet
  obtain ⟨lam, hlamne, hlam⟩ := h.2 U hU hdetα
  refine ⟨lam⁻¹, inv_ne_zero hlamne, ?_⟩
  intro σ
  rw [hlam σ, ← mul_assoc, inv_mul_cancel₀ hlamne, one_mul]

/-- Nondegenerate pairs have the same inclusion-minimal detected sets at each
allowed cardinality. -/
theorem minimalDetected_iff_of_nondegeneratePartitionPair
    (h : NondegeneratePartitionPair α β d) {U : Finset (Fin m)}
    (hU : U.card < d) : MinimalDetected β U ↔ MinimalDetected α U := by
  have transport : ∀ {γ δ : Equiv.Perm (Fin m) → F},
      NondegeneratePartitionPair γ δ d → MinimalDetected δ U →
        MinimalDetected γ U := by
    intro γ δ hpair hmin
    refine ⟨(detected_iff_of_nondegeneratePartitionPair hpair hU).mp hmin.1, ?_⟩
    intro A hA hAdet
    have hAcard : A.card < d :=
      lt_of_le_of_lt (Finset.card_le_card hA.subset) hU
    exact hmin.2 A hA
      ((detected_iff_of_nondegeneratePartitionPair hpair hAcard).mpr hAdet)
  constructor
  · exact transport h
  · exact transport (nondegeneratePartitionPair_symm h)

/-- In the source range, nondegenerate pairs have exactly the same
inclusion-minimal detected sets, with no separate cardinality premise. -/
theorem minimalDetected_iff_of_nondegeneratePartitionPair_source
    (hsource : m < 2 * d - 3) (h : NondegeneratePartitionPair α β d)
    {U : Finset (Fin m)} : MinimalDetected β U ↔ MinimalDetected α U := by
  constructor
  · intro hmin
    have hU : U.card < d := card_lt_of_minimalDetected_source hsource hmin
    exact (minimalDetected_iff_of_nondegeneratePartitionPair h hU).mp hmin
  · intro hmin
    have hU : U.card < d := card_lt_of_minimalDetected_source hsource hmin
    exact (minimalDetected_iff_of_nondegeneratePartitionPair h hU).mpr hmin

/-- Nondegeneracy transports the low-margin kernel condition at every depth
bounded by the partition depth. -/
theorem lowMarginKernel_iff_of_nondegeneratePartitionPair
    (h : NondegeneratePartitionPair α β d) {t : ℕ} (ht : t ≤ d) :
    LowMarginKernel β t ↔ LowMarginKernel α t := by
  have transport : ∀ {γ δ : Equiv.Perm (Fin m) → F},
      NondegeneratePartitionPair γ δ d → LowMarginKernel δ t →
        LowMarginKernel γ t := by
    intro γ δ hpair hK U hU σ
    have hUcard : U.card < d := lt_of_lt_of_le hU ht
    by_contra hne
    have hdetγ : Detected γ U := ⟨σ, hne⟩
    have hdetδ : Detected δ U :=
      (detected_iff_of_nondegeneratePartitionPair hpair hUcard).mpr hdetγ
    obtain ⟨τ, hτ⟩ := hdetδ
    exact hτ (hK U hU τ)
  constructor
  · exact transport h
  · exact transport (nondegeneratePartitionPair_symm h)

/-- In the source range, nondegeneracy upgrades the usual support inclusion to
pointwise support equality.  An isolating allowed partition makes the nonzero
local scalar a nonzero scalar at each individual word. -/
theorem apply_ne_zero_iff_of_nondegeneratePartitionPair_source
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (h : NondegeneratePartitionPair α β d) {σ : Equiv.Perm (Fin m)} :
    β σ ≠ 0 ↔ α σ ≠ 0 := by
  constructor
  · intro hβ hαzero
    exact hβ (Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
      hd hsource h.1 hαzero)
  · intro hα
    have hdpos : 0 < d := lt_of_lt_of_le Nat.zero_lt_two hd
    have hsub : d - 1 < d := Nat.sub_lt hdpos Nat.zero_lt_one
    have hmin : min (d - 1) m < d :=
      lt_of_le_of_lt (min_le_left (d - 1) m) hsub
    have hcover : SingletonCover m (min (d - 1) m) :=
      singletonCover_source hd hm hsource
    obtain ⟨U, hUcard, hisol⟩ := hcover σ
    have hU : U.card < d := by
      rw [hUcard]
      exact hmin
    have hdet : Detected α U := detected_of_isolates hisol hα
    obtain ⟨lam, hlamne, hlam⟩ := h.2 U hU hdet
    have hformula := hlam σ
    rw [partSum_of_singleton β hisol, partSum_of_singleton α hisol] at hformula
    rw [hformula]
    exact mul_ne_zero hlamne hα

/-- The finite coefficient supports of a nondegenerate source-range pair are
identical. -/
theorem wordSupport_eq_of_nondegeneratePartitionPair_source
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (h : NondegeneratePartitionPair α β d) :
    wordSupport β = wordSupport α := by
  ext σ
  simp only [mem_wordSupport]
  exact apply_ne_zero_iff_of_nondegeneratePartitionPair_source
    hd hm hsource h

/-- No zero pointwise ratio color occurs on the common support of a
nondegenerate source-range pair. -/
theorem zero_notMem_ratioColors_of_nondegeneratePartitionPair_source
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (h : NondegeneratePartitionPair α β d) :
    0 ∉ Zpd.PaperM2.GlobalRatioAssembly.ratioColors α β := by
  intro hzero
  obtain ⟨σ, hσ, hratio⟩ := Finset.mem_image.mp hzero
  have hα : α σ ≠ 0 := mem_wordSupport.mp hσ
  have hβ : β σ ≠ 0 :=
    (apply_ne_zero_iff_of_nondegeneratePartitionPair_source
      hd hm hsource h).mpr hα
  have hdiv : β σ / α σ ≠ 0 := div_ne_zero hβ hα
  exact hdiv hratio

/-- Outside the finite cancellation set, shifting the target preserves the
partition equations and makes every scalar at a detected allowed partition
nonzero. -/
theorem nondegeneratePartitionPair_add_smul_of_notMem
    (hP : PartitionProp α β d) {c : F}
    (hc : c ∉ cancellationScalars β α) :
    NondegeneratePartitionPair α (β + c • α) d := by
  have hPshift : PartitionProp α (β + c • α) d := by
    intro U hU
    obtain ⟨lam, hlam⟩ := hP U hU
    refine ⟨lam + c, ?_⟩
    intro σ
    rw [partSum_add, partSum_smul, hlam σ]
    ring
  refine ⟨hPshift, ?_⟩
  intro U hU hdet
  obtain ⟨lam, hlam⟩ := hPshift U hU
  refine ⟨lam, ?_, hlam⟩
  intro hlamzero
  obtain ⟨σ, hσ⟩ := hdet
  have hne : partSum (β + c • α) U σ ≠ 0 :=
    partSum_add_smul_ne_zero_of_notMem_cancellationScalars
      β α hc (Or.inr hσ)
  rw [hlam σ, hlamzero, zero_mul] at hne
  exact hne rfl

/-- Every partition pair over an infinite field has a generic target shift
which is nondegenerate. -/
theorem exists_nondegeneratePartitionPair_add_smul [Infinite F]
    (hP : PartitionProp α β d) :
    ∃ c : F, NondegeneratePartitionPair α (β + c • α) d := by
  obtain ⟨c, _hcuniv, hc⟩ :=
    Set.infinite_univ.exists_notMem_finset (cancellationScalars β α)
  exact ⟨c, nondegeneratePartitionPair_add_smul_of_notMem hP hc⟩

/-- Recover the original target from proportionality of a shifted target. -/
lemma eq_smul_of_add_smul_eq_smul {c lam : F}
    (h : β + c • α = lam • α) : β = (lam - c) • α := by
  funext σ
  have hσ := congrFun h σ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hσ ⊢
  linear_combination hσ

/-- The pure partition lemma with a nondegeneracy premise on its input pairs. -/
def NondegeneratePartitionLemma (F : Type u) [Field F] (d m : ℕ) : Prop :=
  ∀ α β : Equiv.Perm (Fin m) → F,
    NondegeneratePartitionPair α β d → ∃ lam : F, β = lam • α

/-- Over an infinite field, the unrestricted pure partition lemma reduces to
its nondegenerate special case. -/
theorem partitionLemma_of_nondegenerate [Infinite F]
    (h : NondegeneratePartitionLemma F d m) : PartitionLemma F d m := by
  intro α β hP
  obtain ⟨c, hc⟩ := exists_nondegeneratePartitionPair_add_smul hP
  obtain ⟨lam, hlam⟩ := h α (β + c • α) hc
  exact ⟨lam - c, eq_smul_of_add_smul_eq_smul hlam⟩

/-- It suffices to prove the nondegenerate pure partition lemma over infinite
fields; the existing scalar-extension descent handles every other field. -/
theorem partitionLemma_of_nondegenerate_infiniteFields
    (h : ∀ (L : Type u) [Field L] [Infinite L],
      NondegeneratePartitionLemma L d m) : PartitionLemma F d m := by
  apply Zpd.PaperM2.DirectAlgebra.partitionLemma_of_infiniteFields
  intro L _instL _instInfinite
  exact partitionLemma_of_nondegenerate (h L)

/-- The nondegenerate pure residual problem with both coefficient totals zero. -/
def NondegenerateZeroTotalPartitionProperty
    (F : Type u) [Field F] (d m : ℕ) : Prop :=
  ∀ α β : Equiv.Perm (Fin m) → F,
    NondegeneratePartitionPair α β d →
    (∑ σ : Equiv.Perm (Fin m), α σ) = 0 →
    (∑ σ : Equiv.Perm (Fin m), β σ) = 0 →
    ∃ lam : F, β = lam • α

/-- A generic target shift preserves vanishing of both coefficient totals. -/
lemma sum_add_smul_eq_zero {c : F}
    (hα : (∑ σ : Equiv.Perm (Fin m), α σ) = 0)
    (hβ : (∑ σ : Equiv.Perm (Fin m), β σ) = 0) :
    (∑ σ : Equiv.Perm (Fin m), (β + c • α) σ) = 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, hα, hβ, mul_zero, add_zero]

/-- Over an infinite field, the source theorem's zero-total residual reduces
to nondegenerate pure partition pairs with zero totals. -/
theorem zeroTotalSourceProperty_of_nondegenerate [Infinite F]
    (h : NondegenerateZeroTotalPartitionProperty F d m) :
    Zpd.PaperM2.Integration.ZeroTotalSourceProperty F d m := by
  intro f g hZ hf hg
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  obtain ⟨c, hc⟩ := exists_nondegeneratePartitionPair_add_smul hP
  have hsum : (∑ σ : Equiv.Perm (Fin m), (g + c • f) σ) = 0 :=
    sum_add_smul_eq_zero hf hg
  obtain ⟨lam, hlam⟩ := h f (g + c • f) hc hf hsum
  exact ⟨lam - c, eq_smul_of_add_smul_eq_smul hlam⟩

/-- Consequently, over an infinite field the corrected source theorem follows
from the nondegenerate zero-total pure partition property. -/
theorem paper_thm_source_of_nondegenerateZeroTotal [Infinite F]
    (h : NondegenerateZeroTotalPartitionProperty F d m) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  apply Zpd.PaperM2.Integration.paper_thm_source_of_zeroTotal
  exact zeroTotalSourceProperty_of_nondegenerate h

/-- The nondegenerate zero-total property over all infinite fields settles the
pure zero-total partition problem over an arbitrary field.  Scalar extension
preserves both totals and the partition equations; injectivity of the algebra
map descends the resulting scalar. -/
theorem exists_smul_of_zeroTotal_of_nondegenerate_infiniteFields
    (h : ∀ (L : Type u) [Field L] [Infinite L],
      NondegenerateZeroTotalPartitionProperty L d m)
    (hP : PartitionProp α β d)
    (hα : (∑ σ : Equiv.Perm (Fin m), α σ) = 0)
    (hβ : (∑ σ : Equiv.Perm (Fin m), β σ) = 0) :
    ∃ lam : F, β = lam • α := by
  let K := AlgebraicClosure F
  have hPext : PartitionProp
      (Zpd.PaperM2.FieldExtension.scalarExtend K α)
      (Zpd.PaperM2.FieldExtension.scalarExtend K β) d :=
    Zpd.PaperM2.DirectAlgebra.partitionProp_scalarExtend hP
  have hαext : (∑ σ : Equiv.Perm (Fin m),
      Zpd.PaperM2.FieldExtension.scalarExtend K α σ) = 0 :=
    Zpd.PaperM2.FieldExtension.sum_scalarExtend_eq_zero α hα
  have hβext : (∑ σ : Equiv.Perm (Fin m),
      Zpd.PaperM2.FieldExtension.scalarExtend K β σ) = 0 :=
    Zpd.PaperM2.FieldExtension.sum_scalarExtend_eq_zero β hβ
  obtain ⟨c, hc⟩ := exists_nondegeneratePartitionPair_add_smul hPext
  have hsum : (∑ σ : Equiv.Perm (Fin m),
      (Zpd.PaperM2.FieldExtension.scalarExtend K β +
        c • Zpd.PaperM2.FieldExtension.scalarExtend K α) σ) = 0 :=
    sum_add_smul_eq_zero hαext hβext
  obtain ⟨lam, hlam⟩ := h K _ _ hc hαext hsum
  apply Zpd.PaperM2.DirectAlgebra.exists_smul_of_scalarExtend (K := K)
  exact ⟨lam - c, eq_smul_of_add_smul_eq_smul hlam⟩

/-- The nondegenerate zero-total property over all infinite fields proves the
zero-total source residual over every field. -/
theorem zeroTotalSourceProperty_of_nondegenerate_infiniteFields
    (h : ∀ (L : Type u) [Field L] [Infinite L],
      NondegenerateZeroTotalPartitionProperty L d m) :
    Zpd.PaperM2.Integration.ZeroTotalSourceProperty F d m := by
  intro f g hZ hf hg
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  exact exists_smul_of_zeroTotal_of_nondegenerate_infiniteFields h hP hf hg

/-- Full all-field assembly: proving only the nondegenerate zero-total pure
partition property over infinite fields proves the corrected source theorem
over every field, with no additional middle-connectivity hypothesis. -/
theorem paper_thm_source_of_nondegenerateZeroTotal_infiniteFields
    (h : ∀ (L : Type u) [Field L] [Infinite L],
      NondegenerateZeroTotalPartitionProperty L d m) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  apply Zpd.PaperM2.Integration.paper_thm_source_of_zeroTotal
  exact zeroTotalSourceProperty_of_nondegenerate_infiniteFields h

end Zpd.PaperM2.GenericNondegenerate
