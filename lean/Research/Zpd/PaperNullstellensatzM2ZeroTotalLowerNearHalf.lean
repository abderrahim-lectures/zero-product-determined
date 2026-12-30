import Research.Zpd.PaperNullstellensatzM2NearHalfMinimalAssembly
import Research.Zpd.PaperNullstellensatzM2TotalSumReduction

/- Named arithmetic certificates use an explicit terminal `done`. -/
set_option linter.unusedTactic false

/-!
# P154: an independent zero-total reduction and a source-direction audit

At the even boundary, the staircase-pencil theorem closes every pair having a
nonzero source or target total.  In the remaining zero-total case, P149's
pointwise obstruction supplies the lower and near-half minimal-detected
witnesses whenever the pair is not proportional.  Thus the canonical
`DepthFourPartitionProperty` is equivalent to a single explicitly scoped
zero-total residual property.  No nondegeneracy or infinite-field hypothesis
is used.

The final theorem separately formalizes the literal printed direction of
Theorem 4.5 and refutes it in every applicable source-range pair `(d,m)`.
This does not refute the corrected statement `g = lam • f`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ZeroTotalLowerNearHalf

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.DepthFourReduction
open Zpd.PaperM2.NearHalfMinimalAssembly

universe u

variable {F : Type u} [Field F]

/-- The exact remaining depth-four case after the nonzero-total and geometric
closures.  Every premise is explicit: both totals vanish, and the source has
one lower and one near-half inclusion-minimal detected set. -/
def ZeroTotalLowerNearHalfDepthFourPartitionProperty
    (F : Type u) [Field F] (q : ℕ) : Prop :=
  ∀ α β : Equiv.Perm (Fin (2 * q)) → F,
    PartitionProp α β (q + 2) → LowMarginKernel α 4 →
      (∑ σ, α σ) = 0 → (∑ σ, β σ) = 0 →
        Zpd.PaperM2.DepthThreeLower.HasLowerMinimalDetected (q := q) α →
          NearHalfMinimalDetected α → ∃ lam : F, β = lam • α

/-- The full depth-four property is exactly its zero-total lower/near-half
case.  In the reverse direction, non-proportionality supplies both geometric
witnesses, and either nonzero total is closed by the canonical pencil
theorem. -/
theorem depthFourPartitionProperty_iff_zeroTotal_lowerNearHalf {q : ℕ}
    (hq : 1 ≤ q) :
    DepthFourPartitionProperty F q ↔
      ZeroTotalLowerNearHalfDepthFourPartitionProperty F q := by
  constructor
  · intro h α β hP hK _hsumα _hsumβ _hlower _hnear
    exact h α β hP hK
  · intro h α β hP hK
    by_cases hdone : ∃ lam : F, β = lam • α
    · exact hdone
    · have hgeometry :=
        hasLower_and_nearHalf_of_not_exists_smul hq hP hdone
      have hd : 2 ≤ q + 2 := by omega; done
      have hm : 1 ≤ 2 * q := by omega; done
      have hsource : 2 * q < 2 * (q + 2) - 3 := by omega; done
      by_cases hsumα : (∑ σ, α σ) = 0
      · by_cases hsumβ : (∑ σ, β σ) = 0
        · exact h α β hP hK hsumα hsumβ hgeometry.1 hgeometry.2
        · have hproportion : ∃ lam : F, β = lam • α :=
            Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_g_ne_zero
              α β hd hm hsource hP hsumβ
          exact (hdone hproportion).elim
      · have hproportion : ∃ lam : F, β = lam • α :=
          Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
            α β hd hm hsource hP hsumα
        exact (hdone hproportion).elim

/-- The same residual is also exactly equivalent to the full even-boundary
pure partition lemma.  The forward direction forgets all extra hypotheses;
the reverse direction uses the preceding depth-four equivalence and the
canonical small-detected closure. -/
theorem partitionLemma_evenBoundary_iff_zeroTotal_lowerNearHalf {q : ℕ}
    (hq : 1 ≤ q) :
    PartitionLemma F (q + 2) (2 * q) ↔
      ZeroTotalLowerNearHalfDepthFourPartitionProperty F q := by
  constructor
  · intro h α β hP _hK _hsumα _hsumβ _hlower _hnear
    exact h α β hP
  · intro h
    apply partitionLemma_evenBoundary_of_depthFour
    exact (depthFourPartitionProperty_iff_zeroTotal_lowerNearHalf hq).mpr h

/-- Consequently the corrected source theorem follows from the explicitly
zero-total lower/near-half residual at every open even boundary.  This is a
conditional reduction: the residual property itself is not asserted. -/
theorem paper_thm_source_statement_of_zeroTotal_lowerNearHalf
    (hres : ∀ (L : Type u) [Field L] (q : ℕ), 5 ≤ q →
      ZeroTotalLowerNearHalfDepthFourPartitionProperty L q) :
    ∀ (L : Type u) [Field L] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement L d m := by
  apply Zpd.PaperM2.DepthFourAudit.paper_thm_source_statement_of_depthFour
  intro L _instL q hq
  have hq1 : 1 ≤ q := by omega; done
  exact (depthFourPartitionProperty_iff_zeroTotal_lowerNearHalf (F := L) hq1).mpr
    (hres L q hq)

/-- The conclusion literally printed in source Theorem 4.5.  It differs from
canonical `paper_thm_source_statement` only by reversing the scalar multiple. -/
noncomputable def PrintedSourceStatement (F : Type u) [Field F] (d m : ℕ) : Prop :=
  2 ≤ d → m < 2 * d - 3 → ∀ f g : Zpd.PaperM2.Pm F m,
    Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g →
      ∃ lam : F, f = lam • g

/-- The printed `f = lam • g` direction is false in every applicable case.
Take a nonzero coefficient vector for `f` and `g = 0`; the zero-locus
inclusion is automatic, but no scalar multiple of zero equals `f`. -/
theorem printedSourceStatement_false_of_sourceRange {d m : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3) :
    ¬ PrintedSourceStatement F d m := by
  intro hprinted
  let f : Zpd.PaperM2.Pm F m := fun σ => if σ = 1 then 1 else 0
  have hZ : Zpd.PaperM2.ZPm F m d f ⊆
      Zpd.PaperM2.ZPm F m d (0 : Zpd.PaperM2.Pm F m) := by
    intro x _hx
    change Zpd.PaperM2.evalPm F m d (0 : Zpd.PaperM2.Pm F m) x = 0
    unfold Zpd.PaperM2.evalPm
    apply Finset.sum_eq_zero
    intro σ _hσ
    change (0 : F) • Zpd.PaperM2.wordEvalPm F m d σ x = 0
    exact zero_smul F _
  obtain ⟨lam, hlam⟩ := hprinted hd hsource f (0 : Zpd.PaperM2.Pm F m) hZ
  have hcoef := congrFun hlam (1 : Equiv.Perm (Fin m))
  have hf : f (1 : Equiv.Perm (Fin m)) = (1 : F) := by
    dsimp only [f]
    rw [ite_eq_left rfl]
  have hright : (lam • (0 : Zpd.PaperM2.Pm F m))
      (1 : Equiv.Perm (Fin m)) = 0 := by
    change lam * (0 : F) = 0
    exact mul_zero lam
  rw [hf, hright] at hcoef
  exact one_ne_zero hcoef

end Zpd.PaperM2.ZeroTotalLowerNearHalf
