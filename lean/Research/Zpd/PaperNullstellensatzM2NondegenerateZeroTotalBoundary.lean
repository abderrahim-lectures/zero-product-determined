import Research.Zpd.PaperNullstellensatzM2NondegenerateUnconditional

/- Arithmetic side conditions are named, with an explicit terminal `done`. -/
set_option linter.unusedTactic false

/-!
# Zero-total nondegenerate boundaries suffice

In the positive source range, the nondegenerate zero-total property is
actually equivalent to the nondegenerate pure partition property.  If the
source total is nonzero, the canonical pencil theorem closes the pair.  If
only the target total is nonzero, nondegenerate symmetry gives the same
theorem in the opposite order; the resulting scalar is nonzero because a zero
source forces a zero target.  The remaining case is exactly the zero-total
hypothesis.

Consequently the corrected source theorem follows from zero-total
nondegenerate even boundaries over infinite fields.  The `(7,10)` boundary
can separately be discharged by `TargetMinimalFourExclusion`, also only over
infinite fields, leaving the higher zero-total boundaries `q ≥ 6`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.NondegenerateZeroTotalBoundary

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GenericNondegenerate

universe u

variable {F : Type u} [Field F]
variable {m d : ℕ}

/-- Zero-total nondegenerate scalarity implies all nondegenerate scalarity in
the positive source range.  The target-only nonzero-total branch uses the
inverse of the scalar obtained after swapping the two vectors. -/
theorem nondegeneratePartitionLemma_of_zeroTotal
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (h : NondegenerateZeroTotalPartitionProperty F d m) :
    NondegeneratePartitionLemma F d m := by
  intro γ δ hpair
  by_cases hγtotal : (∑ σ : Equiv.Perm (Fin m), γ σ) = 0
  · by_cases hδtotal : (∑ σ : Equiv.Perm (Fin m), δ σ) = 0
    · exact h γ δ hpair hγtotal hδtotal
    · obtain ⟨lam, hlam⟩ :=
        Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
          δ γ hd hm hsource (nondegeneratePartitionPair_symm hpair).1 hδtotal
      have hlamne : lam ≠ 0 := by
        intro hlamzero
        have hγzero : γ = 0 := by
          rw [hlam, hlamzero, zero_smul]
        have hpairZero : NondegeneratePartitionPair
            (0 : Equiv.Perm (Fin m) → F) δ d := by
          rw [← hγzero]
          exact hpair
        have hδzero : δ = 0 :=
          Zpd.PaperM2.NondegenerateUnconditional.eq_zero_of_nondegeneratePartitionPair_zero_source
            hd hm hsource hpairZero
        apply hδtotal
        rw [hδzero]
        apply Finset.sum_eq_zero
        intro σ _hσ
        rfl
      refine ⟨lam⁻¹, ?_⟩
      rw [hlam, smul_smul, inv_mul_cancel₀ hlamne, one_smul]
  · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
      γ δ hd hm hsource hpair.1 hγtotal

/-- The two nondegenerate properties are equivalent in the positive source
range.  Thus requiring zero totals does not lose any pure nondegenerate
instances: the other total cases already have canonical proofs. -/
theorem nondegenerateZeroTotalPartitionProperty_iff_nondegeneratePartitionLemma
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3) :
    NondegenerateZeroTotalPartitionProperty F d m ↔
      NondegeneratePartitionLemma F d m := by
  constructor
  · exact nondegeneratePartitionLemma_of_zeroTotal hd hm hsource
  · intro h γ δ hpair _hγtotal _hδtotal
    exact h γ δ hpair

/-- Over an infinite field, generic target normalization upgrades the
zero-total nondegenerate property to the unrestricted pure partition lemma. -/
theorem partitionLemma_of_nondegenerateZeroTotal [Infinite F]
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (h : NondegenerateZeroTotalPartitionProperty F d m) :
    PartitionLemma F d m := by
  apply Zpd.PaperM2.GenericNondegenerate.partitionLemma_of_nondegenerate
  exact nondegeneratePartitionLemma_of_zeroTotal hd hm hsource h

/-- Scalar-extension descent removes the infinite-field hypothesis from the
conclusion while retaining it only on the supplied zero-total properties. -/
theorem partitionLemma_of_nondegenerateZeroTotal_infiniteFields
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (h : ∀ (L : Type u) [Field L] [Infinite L],
      NondegenerateZeroTotalPartitionProperty L d m) :
    PartitionLemma F d m := by
  apply Zpd.PaperM2.DirectAlgebra.partitionLemma_of_infiniteFields
  intro L _instL _instInfinite
  exact partitionLemma_of_nondegenerateZeroTotal hd hm hsource (h L)

/-- Through degree ten, `TargetMinimalFourExclusion` is needed only over
infinite fields.  The exceptional `(7,10)` result descends through an
algebraic closure; every other case is the unconditional P148 pure theorem. -/
theorem partitionLemma_of_le_ten_of_targetMinimalFourExclusion_infiniteFields
    (hfour : ∀ (L : Type u) [Field L] [Infinite L],
      Zpd.PaperM2.SeparatorAssembly.TargetMinimalFourExclusion L)
    (hm : m ≤ 10) (hsource : m < 2 * d - 3) : PartitionLemma F d m := by
  by_cases hboundary : d = 7 ∧ m = 10
  · obtain ⟨rfl, rfl⟩ := hboundary
    apply Zpd.PaperM2.DirectAlgebra.partitionLemma_of_infiniteFields
    intro L _instL _instInfinite
    exact Zpd.PaperM2.SeparatorAssembly.partitionLemma_seven_ten_of_targetMinimalFourExclusion
      (hfour L)
  · exact Zpd.PaperM2.NondegenerateUnconditional.partitionLemma_of_le_ten_of_ne_seven_ten
      hm hsource hboundary

/-- **Sharper full-source reduction.**  It suffices to prove the zero-total
nondegenerate property at every open even boundary, and only over infinite
fields.  Each such boundary becomes a pure theorem by the equivalence above;
the canonical even-boundary assembly finishes every source-range pair over
every field. -/
theorem paper_thm_source_statement_of_nondegenerateZeroTotal_evenBoundary
    (hZero : ∀ (L : Type u) [Field L] [Infinite L] (q : ℕ),
      5 ≤ q → NondegenerateZeroTotalPartitionProperty L (q + 2) (2 * q)) :
    ∀ (L : Type u) [Field L] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement L d m := by
  apply Zpd.PaperM2.DepthFourAudit.paper_thm_source_statement_of_evenBoundary
  intro L _instL q hq
  apply Zpd.PaperM2.DirectAlgebra.partitionLemma_of_infiniteFields
  intro M _instM _instInfinite
  have hd : 2 ≤ q + 2 := by omega; done
  have hm : 1 ≤ 2 * q := by omega; done
  have hsource : 2 * q < 2 * (q + 2) - 3 := by omega; done
  exact partitionLemma_of_nondegenerateZeroTotal hd hm hsource (hZero M q hq)

/-- **Split residual gap.**  The first open boundary is controlled by target
minimal-four exclusion over infinite fields.  Thereafter only the zero-total
nondegenerate even boundaries `q ≥ 6` over infinite fields remain. -/
theorem paper_thm_source_statement_of_targetMinimalFourExclusion_and_higherZeroTotal
    (hfour : ∀ (L : Type u) [Field L] [Infinite L],
      Zpd.PaperM2.SeparatorAssembly.TargetMinimalFourExclusion L)
    (hZero : ∀ (L : Type u) [Field L] [Infinite L] (q : ℕ),
      6 ≤ q → NondegenerateZeroTotalPartitionProperty L (q + 2) (2 * q)) :
    ∀ (L : Type u) [Field L] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement L d m := by
  apply paper_thm_source_statement_of_nondegenerateZeroTotal_evenBoundary
  intro M _instM _instInfinite q hq
  by_cases hqFive : q = 5
  · subst q
    intro γ δ hpair _hγtotal _hδtotal
    exact (Zpd.PaperM2.SeparatorAssembly.partitionLemma_seven_ten_of_targetMinimalFourExclusion
      (hfour M)) γ δ hpair.1
  · have hqSix : 6 ≤ q := by omega; done
    exact hZero M q hqSix

end Zpd.PaperM2.NondegenerateZeroTotalBoundary
