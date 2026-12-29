import Research.Zpd.PaperNullstellensatzM2FourCubeTwoPairCoefficient
import Research.Zpd.PaperNullstellensatzM2RepeatedMatching

/-!
# Arbitrary matching-classes in the repeated-pair residual

P145 proves minimum-transversal cancellation for two pairs of signed cubes.
This module lifts that argument to two arbitrary finite lists of signed cubes,
each list having one common label matching.  The proof keeps every term and
allows arbitrary internal cancellation inside either list.

On a set which does not cover the second matching, detection of the whole sum
is exactly detection of the first list.  Distinct equal-cardinality pair
matchings supply a minimum transversal of the first matching which misses the
second.  Higher detection of the total forces the first whole list to be
undetected there, and the canonical mate-exchange theorem transports this
non-detection to every minimum transversal.  Exchanging the lists proves the
same statement for the second list.

Only detection on common covers remains undetermined.  In particular, this is
not a detection-union assertion and it does not assume cross-matching
cancellation on a common cover.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TwoMatchingClassResidual

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.TwoCubeCancellation
open Zpd.PaperM2.SupportSurgery
open Zpd.PaperM2.ThreeCubeCombination
open Zpd.PaperM2.RepeatedMatching
open Zpd.PaperM2.MinimumTransversal
open Zpd.PaperM2.FourCubeTwoPairCoefficient
open Zpd.PaperM2.FourCubeGeometry

universe u
variable {F : Type u} [Field F]

/-- A finite matching-class is a list of signed cubes all of whose label
matchings equal the displayed matching `P`.  No support or coefficient
noncancellation condition is hidden in this definition. -/
def CommonMatchingClass {m t : ℕ} (P : Finset (Finset (Fin m)))
    (Cs : List (CubeTerm F m t)) : Prop :=
  ∀ C ∈ Cs, cubePairs C.edges C.base = P

/-- If a common-matching expansion is detected, its matching is covered.
Consequently the expansion is undetected on every set which misses that
matching. -/
theorem not_detected_evalList_of_not_pairCover {m t : ℕ}
    {P : Finset (Finset (Fin m))} {Cs : List (CubeTerm F m t)}
    (hclass : CommonMatchingClass P Cs)
    (hcoeff : ∀ C ∈ Cs, C.coeff ≠ 0) {U : Finset (Fin m)}
    (hU : ¬ PairCover P U) : ¬ Detected (evalList Cs) U := by
  intro hdet
  apply hU
  exact pairCover_of_detected_evalList_of_common_matching hclass hcoeff hdet

/-- **Left proper-cover normal form.**  Away from a cover of the second
matching, the second expansion has zero block sums.  Thus the total is
detected exactly when the first expansion is detected, with no hypothesis on
whether the first matching is covered. -/
theorem detected_evalList_add_iff_left_of_not_pairCover_right {m t : ℕ}
    {Q : Finset (Finset (Fin m))} {Cs Ds : List (CubeTerm F m t)}
    (hDclass : CommonMatchingClass Q Ds)
    (hDcoeff : ∀ D ∈ Ds, D.coeff ≠ 0) {U : Finset (Fin m)}
    (hU : ¬ PairCover Q U) :
    Detected (evalList Cs + evalList Ds) U ↔ Detected (evalList Cs) U := by
  have hDnot : ¬ Detected (evalList Ds) U :=
    not_detected_evalList_of_not_pairCover hDclass hDcoeff hU
  constructor
  · intro hdet
    rcases detected_add_cases hdet with hCdet | hDdet
    · exact hCdet
    · exact (hDnot hDdet).elim
  · intro hCdet
    exact detected_add_left_of_not_detected_right hCdet hDnot

/-- **Right proper-cover normal form.**  This is the symmetric version of the
left normal form: away from a `P`-cover, total detection is exactly detection
of the second expansion. -/
theorem detected_evalList_add_iff_right_of_not_pairCover_left {m t : ℕ}
    {P : Finset (Finset (Fin m))} {Cs Ds : List (CubeTerm F m t)}
    (hCclass : CommonMatchingClass P Cs)
    (hCcoeff : ∀ C ∈ Cs, C.coeff ≠ 0) {U : Finset (Fin m)}
    (hU : ¬ PairCover P U) :
    Detected (evalList Cs + evalList Ds) U ↔ Detected (evalList Ds) U := by
  have hCnot : ¬ Detected (evalList Cs) U :=
    not_detected_evalList_of_not_pairCover hCclass hCcoeff hU
  constructor
  · intro hdet
    rcases detected_add_cases hdet with hCdet | hDdet
    · exact (hCnot hCdet).elim
    · exact hDdet
  · intro hDdet
    exact detected_add_right_of_not_detected_left hCnot hDdet

/-- Distinct equal-cardinality pair matchings have a minimum transversal of
the first which is not a cover of the second.  Otherwise the canonical
minimum-cover characterization would identify the two matchings. -/
theorem exists_minimumTransversal_not_pairCover_of_ne {m : ℕ}
    {P Q : Finset (Finset (Fin m))} (hP : PairMatching P) (hQ : PairMatching Q)
    (hcard : P.card = Q.card) (hne : P ≠ Q) :
    ∃ T : Finset (Fin m), T.card = P.card ∧ PairCover P T ∧ ¬ PairCover Q T := by
  by_contra hnone
  push Not at hnone
  have hQeqP : Q = P := pairMatching_eq_of_forall_minimumCover hP hQ hcard hnone
  exact hne hQeqP.symm

/-- **Arbitrary-list left cancellation.**  Higher detection of the sum of two
matching-classes forces the entire left class to be undetected on every
minimum transversal of its own matching.  At one such transversal missing the
right matching, the right class is undetected; detection of the left class
would therefore detect the total at the forbidden cardinality.  Mate exchange
transports this single non-detection to all minimum transversals. -/
theorem not_detected_leftClass_on_minimumTransversals {m t : ℕ}
    {P Q : Finset (Finset (Fin m))} {Cs Ds : List (CubeTerm F m t)}
    (hP : PairMatching P) (hQ : PairMatching Q) (hcard : P.card = Q.card)
    (hne : P ≠ Q) (hCclass : CommonMatchingClass P Cs)
    (hDclass : CommonMatchingClass Q Ds)
    (hDcoeff : ∀ D ∈ Ds, D.coeff ≠ 0)
    (hhigher : ∀ T : Finset (Fin m),
      Detected (evalList Cs + evalList Ds) T → P.card < T.card) :
    ∀ T : Finset (Fin m), T.card = P.card → PairCover P T →
      ¬ Detected (evalList Cs) T := by
  obtain ⟨T₀, hT₀card, hT₀P, hT₀Q⟩ :=
    exists_minimumTransversal_not_pairCover_of_ne hP hQ hcard hne
  have hDnot₀ : ¬ Detected (evalList Ds) T₀ :=
    not_detected_evalList_of_not_pairCover hDclass hDcoeff hT₀Q
  have hCnot₀ : ¬ Detected (evalList Cs) T₀ := by
    intro hCdet
    have htotal : Detected (evalList Cs + evalList Ds) T₀ :=
      detected_add_left_of_not_detected_right hCdet hDnot₀
    have hgt := hhigher T₀ htotal
    rw [hT₀card] at hgt
    exact (Nat.lt_irrefl P.card) hgt
  intro T hTcard hTP
  have huniform := detected_evalList_iff_of_common_matching_of_minimalCover
    Cs hCclass hP hT₀card hTcard hT₀P hTP
  intro hCdet
  exact hCnot₀ (huniform.mpr hCdet)

/-- The exact residual proved for two arbitrary matching-classes.  The first
two fields give minimum-transversal cancellation of each whole class.  The
next two fields identify total detection away from one of the matching-cover
families.  The last field says that a detected set covers at least one of the
two matchings.  No statement about cancellation on common covers is included. -/
def MatchingClassResidual {m t : ℕ} (P Q : Finset (Finset (Fin m)))
    (Cs Ds : List (CubeTerm F m t)) : Prop :=
  (∀ T : Finset (Fin m), T.card = P.card → PairCover P T →
    ¬ Detected (evalList Cs) T) ∧
  (∀ T : Finset (Fin m), T.card = Q.card → PairCover Q T →
    ¬ Detected (evalList Ds) T) ∧
  (∀ U : Finset (Fin m), ¬ PairCover Q U →
    (Detected (evalList Cs + evalList Ds) U ↔ Detected (evalList Cs) U)) ∧
  (∀ U : Finset (Fin m), ¬ PairCover P U →
    (Detected (evalList Cs + evalList Ds) U ↔ Detected (evalList Ds) U)) ∧
  (∀ U : Finset (Fin m), Detected (evalList Cs + evalList Ds) U →
    PairCover P U ∨ PairCover Q U)

/-- **Two-matching-class residual theorem.**  Higher detection proves the
entire residual above for arbitrary finite expansions, arbitrary depth and
arbitrary equal matching cardinality.  The proof of right cancellation is the
left theorem after swapping the two lists and rewriting their sum. -/
theorem twoMatchingClassResidual_of_higherDetected {m t : ℕ}
    {P Q : Finset (Finset (Fin m))} {Cs Ds : List (CubeTerm F m t)}
    (hP : PairMatching P) (hQ : PairMatching Q) (hcard : P.card = Q.card)
    (hne : P ≠ Q) (hCclass : CommonMatchingClass P Cs)
    (hDclass : CommonMatchingClass Q Ds)
    (hCcoeff : ∀ C ∈ Cs, C.coeff ≠ 0) (hDcoeff : ∀ D ∈ Ds, D.coeff ≠ 0)
    (hhigher : ∀ T : Finset (Fin m),
      Detected (evalList Cs + evalList Ds) T → P.card < T.card) :
    MatchingClassResidual P Q Cs Ds := by
  have hleft := not_detected_leftClass_on_minimumTransversals
    hP hQ hcard hne hCclass hDclass hDcoeff hhigher
  have hhigherSwap : ∀ T : Finset (Fin m),
      Detected (evalList Ds + evalList Cs) T → Q.card < T.card := by
    intro T hdet
    have hdet' : Detected (evalList Cs + evalList Ds) T := by
      rw [add_comm]
      exact hdet
    have hgt := hhigher T hdet'
    rw [← hcard]
    exact hgt
  have hright := not_detected_leftClass_on_minimumTransversals
    hQ hP hcard.symm (Ne.symm hne) hDclass hCclass hCcoeff hhigherSwap
  refine ⟨hleft, hright, ?_, ?_, ?_⟩
  · intro U hUQ
    exact detected_evalList_add_iff_left_of_not_pairCover_right
      hDclass hDcoeff hUQ
  · intro U hUP
    exact detected_evalList_add_iff_right_of_not_pairCover_left
      hCclass hCcoeff hUP
  · intro U hdet
    rcases detected_add_cases hdet with hCdet | hDdet
    · exact Or.inl (pairCover_of_detected_evalList_of_common_matching
        hCclass hCcoeff hCdet)
    · exact Or.inr (pairCover_of_detected_evalList_of_common_matching
        hDclass hDcoeff hDdet)

/-- **Four-cube specialization.**  Taking both matching-classes to be lists of
length two recovers the P145 cancellation theorem for the genuine repeated-pair
alternative.  This corollary is a check that the arbitrary-list theorem has
exactly the intended four-cube meaning. -/
theorem not_detected_matePairs_on_minimumTransversals_of_twoPairs
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hEG : cubePairs E.edges E.base = cubePairs G.edges G.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    (∀ T : Finset (Fin (2 * q)), T.card = (cubePairs C.edges C.base).card →
      PairCover (cubePairs C.edges C.base) T → ¬ Detected (eval C + eval D) T) ∧
    (∀ T : Finset (Fin (2 * q)), T.card = (cubePairs E.edges E.base).card →
      PairCover (cubePairs E.edges E.base) T → ¬ Detected (eval E + eval G) T) := by
  let P : Finset (Finset (Fin (2 * q))) := cubePairs C.edges C.base
  let Q : Finset (Finset (Fin (2 * q))) := cubePairs E.edges E.base
  have hP : PairMatching P := pairMatching_cubePairs C.disjoint C.base
  have hQ : PairMatching Q := pairMatching_cubePairs E.disjoint E.base
  have hcard : P.card = Q.card := by
    dsimp only [P, Q]
    exact (card_cubePairs_three C).trans (card_cubePairs_three E).symm
  have hCclass : CommonMatchingClass P [C, D] := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · rfl
    · exact hCD.symm
  have hDclass : CommonMatchingClass Q [E, G] := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · rfl
    · exact hEG.symm
  have hCcoeff : ∀ X ∈ [C, D], X.coeff ≠ 0 := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact hC
    · exact hD
  have hDcoeff : ∀ X ∈ [E, G], X.coeff ≠ 0 := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact hE
    · exact hG
  have hhigherList : ∀ T : Finset (Fin (2 * q)),
      Detected (evalList [C, D] + evalList [E, G]) T → P.card < T.card := by
    intro T hdet
    have hdet' : Detected (eval C + eval D + eval E + eval G) T := by
      simpa only [evalList_cons, evalList_nil, add_zero, add_assoc] using hdet
    have hgt := hhigher T hdet'
    dsimp only [P]
    rw [card_cubePairs_three C]
    exact hgt
  have hres := twoMatchingClassResidual_of_higherDetected
    hP hQ hcard hCE hCclass hDclass hCcoeff hDcoeff hhigherList
  constructor
  · intro T hTcard hTcover
    have hnot := hres.1 T hTcard hTcover
    simpa only [evalList_cons, evalList_nil, add_zero] using hnot
  · intro T hTcard hTcover
    have hnot := hres.2.1 T hTcard hTcover
    simpa only [evalList_cons, evalList_nil, add_zero] using hnot

end Zpd.PaperM2.TwoMatchingClassResidual
