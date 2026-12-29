import Research.Zpd.PaperNullstellensatzM2TargetFourFiveScalar

set_option linter.unusedTactic false
set_option maxRecDepth 100000

/-!
# Complement descent for a new five-set scalar at `(7,10)`

P150 controls five-set scalars when the third four-set class is saturated.
This module proves a different, unsaturated normal form.  If a minimal
five-set has a scalar which no minimal four-set carries, then its complement
is itself minimal detected and carries that same scalar.  Thus every genuinely
new five-set scalar occurs on a complementary pair of minimal five-sets.

The target-four corollary retains all scalar-separation premises explicitly.
It does not exclude a target-minimal four-set or synchronize the remaining
scalars.  A finite witness at the end shows that two third profiles are
compatible with such a complementary pair at the level of label incidence.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TargetFourComplementDescent

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar
open Zpd.PaperM2.TargetFourThirdScalar
open Zpd.PaperM2.TargetFourFiveScalar
open Zpd.PaperM2.TargetFourStratum

universe u

/-- **Complement descent for a scalar absent from the minimal four-stratum.**

Let `V` be source-minimal detected of cardinality five, with local scalar
`lamV`.  Assume that no source-minimal four-set has local scalar `lamV`.
Then `Vᶜ` is source-minimal detected and has local scalar `lamV` as well.

The proof chooses a minimal detected `W ⊆ Vᶜ`.  Disjointness synchronizes the
scalars of `V` and `W`.  The low-margin kernel leaves only `|W| = 4` or `5`;
the first alternative contradicts the hypothesis, and the second forces
`W = Vᶜ`.  No assumption is made about saturation of any third scalar class.
-/
theorem minimalDetected_compl_of_no_minimal_four_scalar
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {V : Finset (Fin 10)} {lamV : F}
    (hVmin : MinimalDetected α V) (hVcard : V.card = 5)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hno : ∀ W : Finset (Fin 10), MinimalDetected α W → W.card = 4 →
      ¬ (∀ σ, partSum β W σ = lamV * partSum α W σ)) :
    MinimalDetected α Vᶜ ∧
      (∀ σ, partSum β Vᶜ σ = lamV * partSum α Vᶜ σ) := by
  -- Complement detection supplies a minimal detected block disjoint from `V`.
  have hVCdet : Detected α Vᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hVmin
  obtain ⟨W, hWsub, hWmin⟩ := exists_minimalDetected_subset hVCdet
  have hdisj : Disjoint V W := by
    apply Finset.disjoint_left.mpr
    intro x hxV hxW
    exact (Finset.mem_compl.mp (hWsub hxW)) hxV
  -- The disjoint short link transports `lamV` to the chosen block `W`.
  have hWbounds := card_bounds_of_lowMarginKernel_four hK hWmin
  have hWallowed : W.card < 7 := by
    have hfinal : W.card < 7 := by omega; done
    exact hfinal
  obtain ⟨lamW, hW0⟩ := hP W hWallowed
  have hlam : lamV = lamW :=
    scalar_eq_of_shortLink hP hK hVmin hWmin (Or.inl hdisj) hV hW0
  have hW : ∀ σ, partSum β W σ = lamV * partSum α W σ := by
    intro σ
    rw [hW0 σ, ← hlam]
  have hVCcard : Vᶜ.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hVcard]
  have hWcards : W.card = 4 ∨ W.card = 5 := by
    have hfinal : W.card = 4 ∨ W.card = 5 := by omega; done
    exact hfinal
  rcases hWcards with hWfour | hWfive
  · exact (hno W hWmin hWfour hW).elim
  · have hWeq : W = Vᶜ := by
      apply Finset.eq_of_subset_of_card_le hWsub
      rw [hWfive, hVCcard]
    rw [← hWeq]
    exact ⟨hWmin, hW⟩

/-- **Target-four specialization for a fourth five-set scalar.**

In the normalized target-minimal-four configuration, fix a representative
`E` of the third four-set scalar `lam3`.  After choosing the distinguished
nonzero scalar `lamC`, suppose `lam3` and `lamV` are both nonzero and that
`lam3`, `lamV`, and `lamC` are pairwise separated as displayed.  P149's
uniqueness of the third four-set scalar then proves that `lamV` is absent
from the whole minimal four-stratum.  Consequently `Vᶜ` is minimal detected
with the same scalar `lamV`.

The implications in the conclusion are intentional: the unresolved scalar
separations are not hidden in an existence premise, and no exclusion is
claimed when they fail.
-/
theorem exists_compl_minimal_of_fourth_five_scalar_of_target_minimalDetected_four
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C E V : Finset (Fin 10)} {mu lam3 lamV : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4)
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4)
    (hE : ∀ σ, partSum β E σ = lam3 * partSum α E σ)
    (hVmin : MinimalDetected α V) (hVcard : V.card = 5)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    ∃ lamC : F, lamC ≠ 0 ∧ MinimalDetected α C ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      (lam3 ≠ 0 → lam3 ≠ lamC → lamV ≠ 0 → lamV ≠ lamC → lamV ≠ lam3 →
        MinimalDetected α Vᶜ ∧
          (∀ σ, partSum β Vᶜ σ = lamV * partSum α Vᶜ σ)) := by
  obtain ⟨lamC, hlamC, hCmin, hC, hunique⟩ :=
    exists_unique_third_scalar_of_target_minimalDetected_four
      hP hK hconfig hCminβ hCcard
  refine ⟨lamC, hlamC, hCmin, hC, ?_⟩
  intro hlam30 hlam3C hlamV0 hlamVC hlamV3
  apply minimalDetected_compl_of_no_minimal_four_scalar hP hK hVmin hVcard hV
  intro W hWmin hWcard hW
  have heq : lamV = lam3 := hunique hWmin hWcard hEmin hEcard hW hE
    hlamV0 hlamVC hlam30 hlam3C
  exact hlamV3 heq

attribute [-instance] Classical.propDecidable

/-- The finite short-link predicate is computationally decidable after unfolding. -/
instance decidableNearOrDisjoint {ι : Type*} [DecidableEq ι]
    (A B : Finset ι) : Decidable (NearOrDisjoint A B) := by
  unfold NearOrDisjoint
  infer_instance

/-- **Sharp unsaturated incidence obstruction.**

For the canonical self-dual geometry, take two distinct third profiles
`E = {3,6,7,8}` and `F = {3,6,7,9}`.  The five-set `V = {1,2,4,6,7}`
and its complement both meet `A`, `C`, `E`, and `F` in exactly two labels.
Neither is short-linked to `A`, `C`, `E`, `F`, `B`, or `D`.  The remaining
third profile `{3,6,8,9}` meets them in one and three labels respectively.

Thus the two-profile unsaturated case has exact label-level models of a
complementary fifth-profile pair.  This is not a coefficient model and does
not refute the paper; it shows precisely why pairwise short-link avoidance
and complement descent alone cannot prove five-set scalar exclusion.
-/
theorem canonical_two_profile_fifth_incidence_obstruction :
    let V : Finset (Fin 10) := {1, 2, 4, 6, 7}
    TargetFourGeometry canonicalA canonicalB canonicalC canonicalD ∧
      ThirdProfile canonicalA canonicalB canonicalC canonicalD {3, 6, 7, 8} ∧
      ThirdProfile canonicalA canonicalB canonicalC canonicalD {3, 6, 7, 9} ∧
      ({3, 6, 7, 8} : Finset (Fin 10)) ≠ {3, 6, 7, 9} ∧
      V.card = 5 ∧ Vᶜ.card = 5 ∧
      (canonicalA ∩ V).card = 2 ∧ (canonicalC ∩ V).card = 2 ∧
      (({3, 6, 7, 8} : Finset (Fin 10)) ∩ V).card = 2 ∧
      (({3, 6, 7, 9} : Finset (Fin 10)) ∩ V).card = 2 ∧
      (canonicalA ∩ Vᶜ).card = 2 ∧ (canonicalC ∩ Vᶜ).card = 2 ∧
      (({3, 6, 7, 8} : Finset (Fin 10)) ∩ Vᶜ).card = 2 ∧
      (({3, 6, 7, 9} : Finset (Fin 10)) ∩ Vᶜ).card = 2 ∧
      ¬ NearOrDisjoint canonicalA V ∧ ¬ NearOrDisjoint canonicalC V ∧
      ¬ NearOrDisjoint ({3, 6, 7, 8} : Finset (Fin 10)) V ∧
      ¬ NearOrDisjoint ({3, 6, 7, 9} : Finset (Fin 10)) V ∧
      ¬ NearOrDisjoint canonicalB V ∧ ¬ NearOrDisjoint canonicalD V ∧
      ¬ NearOrDisjoint canonicalA Vᶜ ∧ ¬ NearOrDisjoint canonicalC Vᶜ ∧
      ¬ NearOrDisjoint ({3, 6, 7, 8} : Finset (Fin 10)) Vᶜ ∧
      ¬ NearOrDisjoint ({3, 6, 7, 9} : Finset (Fin 10)) Vᶜ ∧
      ¬ NearOrDisjoint canonicalB Vᶜ ∧ ¬ NearOrDisjoint canonicalD Vᶜ ∧
      (({3, 6, 8, 9} : Finset (Fin 10)) ∩ V).card = 1 ∧
      (({3, 6, 8, 9} : Finset (Fin 10)) ∩ Vᶜ).card = 3 :=
  of_decide_eq_true rfl

/-- **Exact fifth-profile census.**  Among all `2^10` label sets, 54 are
five-sets meeting both distinguished four-sets in two labels.  Imposing the
same split-two incidence with one, two, or all three third profiles leaves
respectively 24, 8, and 0 survivors.  In particular the P150 saturation
obstruction is sharp at the finite-incidence level, while one- and two-profile
classes genuinely require additional coefficient information.
-/
theorem canonical_thirdProfile_fifth_census :
    let E0 : Finset (Fin 10) := {3, 6, 7, 8}
    let E1 : Finset (Fin 10) := {3, 6, 7, 9}
    let E2 : Finset (Fin 10) := {3, 6, 8, 9}
    let base : Finset (Fin 10) → Prop := fun V =>
      V.card = 5 ∧ (canonicalA ∩ V).card = 2 ∧ (canonicalC ∩ V).card = 2
    (Finset.univ.filter base).card = 54 ∧
      (Finset.univ.filter (fun V => base V ∧ (E0 ∩ V).card = 2)).card = 24 ∧
      (Finset.univ.filter (fun V => base V ∧
        (E0 ∩ V).card = 2 ∧ (E1 ∩ V).card = 2)).card = 8 ∧
      (Finset.univ.filter (fun V => base V ∧
        (E0 ∩ V).card = 2 ∧ (E1 ∩ V).card = 2 ∧
          (E2 ∩ V).card = 2)).card = 0 :=
  of_decide_eq_true rfl

attribute [instance] Classical.propDecidable

end Zpd.PaperM2.TargetFourComplementDescent
