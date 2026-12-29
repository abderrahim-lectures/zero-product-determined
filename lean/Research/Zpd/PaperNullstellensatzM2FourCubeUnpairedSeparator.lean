import Research.Zpd.PaperNullstellensatzM2FourCubeCoefficientResidual
import Research.Zpd.PaperNullstellensatzM2RecursiveJointPrivacy

/-!
# Detection from the unpaired moves in the four-cube two-pair branch

P145 reduced the genuine two-pair alternative to two `UnpairedBaseMove`s.
Minimum transversals cannot see those moves.  This module uses the moved
labels themselves instead.  A moved base position supplies a label which is
unpaired in both mates and occupies different base positions.  The canonical
unpaired-separation theorem then makes the mate pair detected on every common
cover containing that label.

On a cover of exactly one of the two distinct matchings, the other mate pair
has zero block sum.  Hence the whole four-cube sum is detected there.  This is
new detection information away from common covers; no detection-union claim
is made on common covers, where cross-matching cancellation is still allowed.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeUnpairedSeparator

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.TwoCubeCancellation
open Zpd.PaperM2.RepeatedMatching
open Zpd.PaperM2.RecursiveJointPrivacy
open Zpd.PaperM2.SupportSurgery
open Zpd.PaperM2.ThreeCubeCombination
open Zpd.PaperM2.FourCubeTwoPairCoefficient
open Zpd.PaperM2.FourCubeResidual

universe u
variable {F : Type u} [Field F]

/-- `r` is a free-label separator between two cubes: it is unpaired in both
cubes, but its base position changes.  Every support word therefore puts `r`
at those respective fixed positions. -/
def FreeLabelSeparator {m t : ℕ} (C D : CubeTerm F m t) (r : Fin m) : Prop :=
  (∀ e ∈ C.edges, r ≠ C.base e.pos ∧ r ≠ C.base e.succ) ∧
  (∀ e ∈ D.edges, r ≠ D.base e.pos ∧ r ≠ D.base e.succ) ∧
  C.base.symm r ≠ D.base.symm r

/-- An unpaired base move produces a free-label separator.  Take the label
which the first base word puts at the moved position.  It is unpaired in the
first cube by definition, and equality of the label matchings transfers that
property to the second cube. -/
theorem exists_freeLabelSeparator_of_unpairedBaseMove {m t : ℕ}
    (C D : CubeTerm F m t)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hmove : UnpairedBaseMove C D) :
    ∃ r : Fin m, FreeLabelSeparator C D r := by
  obtain ⟨i, hiout, hidiff⟩ := hmove
  let r : Fin m := C.base i
  have hfreeC : ∀ e ∈ C.edges, r ≠ C.base e.pos ∧ r ≠ C.base e.succ := by
    intro e he
    constructor
    · intro hr
      apply (hiout e he).1
      apply C.base.injective
      exact hr
    · intro hr
      apply (hiout e he).2
      apply C.base.injective
      exact hr
  have hfreeD : ∀ e ∈ D.edges, r ≠ D.base e.pos ∧ r ≠ D.base e.succ :=
    free_right_of_cubePairs_eq hCD hfreeC
  have hposition : C.base.symm r ≠ D.base.symm r := by
    intro heq
    apply hidiff
    have hCi : C.base.symm r = i := Equiv.symm_apply_apply C.base i
    have hDi : D.base.symm r = i := by rw [← heq, hCi]
    have hvalue : D.base i = r := by
      rw [← hDi]
      exact Equiv.apply_symm_apply D.base r
    exact hvalue.symm
  exact ⟨r, hfreeC, hfreeD, hposition⟩

/-- A free-label separator makes a signed mate pair detected on every common
cover containing the separator.  The distinguished cube's base word survives:
no support word of the other cube can occupy the same retained-label block,
because they disagree at the retained separator. -/
theorem detected_pair_of_freeLabelSeparator {m t : ℕ}
    (C D : CubeTerm F m t) {r : Fin m}
    (hsep : FreeLabelSeparator C D r) (hC : C.coeff ≠ 0)
    {U : Finset (Fin m)} (hUcover : PairCover (cubePairs C.edges C.base) U)
    (hrU : r ∈ U) :
    Detected (eval C + eval D) U := by
  have hCcover : EdgeCover C.edges C.base U :=
    edgeCover_of_pairCover_cubePairs hUcover
  have hRU : ({r} : Finset (Fin m)) ⊆ U := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst x
    exact hrU
  have hfree : ∀ X ∈ [D], ∀ s ∈ ({r} : Finset (Fin m)),
      ∀ e ∈ X.edges, s ≠ X.base e.pos ∧ s ≠ X.base e.succ := by
    intro X hX s hs
    rw [List.mem_singleton] at hX
    subst X
    rw [Finset.mem_singleton] at hs
    subst s
    exact hsep.2.1
  have hseparate : ∀ X ∈ [D], ∃ s ∈ ({r} : Finset (Fin m)),
      X.base.symm s ≠ C.base.symm s := by
    intro X hX
    rw [List.mem_singleton] at hX
    subst X
    exact ⟨r, Finset.mem_singleton_self r, hsep.2.2.symm⟩
  have hdet := detected_eval_add_evalList_of_unpaired_base_separation
    C [D] {r} hRU hC hCcover hfree hseparate
  simpa only [evalList_cons, evalList_nil, add_zero] using hdet

/-- Convert an `UnpairedBaseMove` directly into detection on every common
cover containing the moved label supplied by
`exists_freeLabelSeparator_of_unpairedBaseMove`. -/
theorem detected_pair_of_unpairedBaseMove {m t : ℕ}
    (C D : CubeTerm F m t)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hC : C.coeff ≠ 0) (hmove : UnpairedBaseMove C D) :
    ∃ r : Fin m, ∀ U : Finset (Fin m),
      PairCover (cubePairs C.edges C.base) U → r ∈ U →
        Detected (eval C + eval D) U := by
  obtain ⟨r, hsep⟩ := exists_freeLabelSeparator_of_unpairedBaseMove C D hCD hmove
  exact ⟨r, fun U hU hr => detected_pair_of_freeLabelSeparator C D hsep hC hU hr⟩

/-- If a detected mate pair has one common matching, every detected set for
that pair covers the matching.  This is just the list form of detection of a
constituent, stated for use on the other side of a two-pair sum. -/
theorem pairCover_of_detected_pair {m t : ℕ} (C D : CubeTerm F m t)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) {U : Finset (Fin m)}
    (hdet : Detected (eval C + eval D) U) :
    PairCover (cubePairs C.edges C.base) U := by
  have hmatch : ∀ X ∈ [C, D], cubePairs X.edges X.base = cubePairs C.edges C.base := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · rfl
    · exact hCD.symm
  have hcoeff : ∀ X ∈ [C, D], X.coeff ≠ 0 := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact hC
    · exact hD
  apply pairCover_of_detected_evalList_of_common_matching hmatch hcoeff
  simpa only [evalList_cons, evalList_nil, add_zero] using hdet

/-- **Proper-cover detection on the left.**  If the left mate pair has a
free-label separator and the right matching is not covered, then the full
four-cube sum is detected.  The left pair survives unchanged and the right
pair contributes zero. -/
theorem detected_fourCube_of_left_separator_of_not_pairCover_right {m t : ℕ}
    (C D E G : CubeTerm F m t) {r : Fin m}
    (hEG : cubePairs E.edges E.base = cubePairs G.edges G.base)
    (hsep : FreeLabelSeparator C D r) (hC : C.coeff ≠ 0)
    (hE : E.coeff ≠ 0) (hG : G.coeff ≠ 0)
    {U : Finset (Fin m)} (hUleft : PairCover (cubePairs C.edges C.base) U)
    (hUright : ¬ PairCover (cubePairs E.edges E.base) U) (hrU : r ∈ U) :
    Detected (eval C + eval D + eval E + eval G) U := by
  have hleft : Detected (eval C + eval D) U :=
    detected_pair_of_freeLabelSeparator C D hsep hC hUleft hrU
  have hright : ¬ Detected (eval E + eval G) U := by
    intro hdet
    exact hUright (pairCover_of_detected_pair E G hEG hE hG hdet)
  have hsum : Detected ((eval C + eval D) + (eval E + eval G)) U :=
    detected_add_left_of_not_detected_right hleft hright
  simpa only [add_assoc] using hsum

/-- **Proper-cover detection on the right**, obtained by exchanging the two
mate pairs in `detected_fourCube_of_left_separator_of_not_pairCover_right`. -/
theorem detected_fourCube_of_right_separator_of_not_pairCover_left {m t : ℕ}
    (C D E G : CubeTerm F m t) {s : Fin m}
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hsep : FreeLabelSeparator E G s) (hC : C.coeff ≠ 0)
    (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    {U : Finset (Fin m)} (hUright : PairCover (cubePairs E.edges E.base) U)
    (hUleft : ¬ PairCover (cubePairs C.edges C.base) U) (hsU : s ∈ U) :
    Detected (eval C + eval D + eval E + eval G) U := by
  have hdet := detected_fourCube_of_left_separator_of_not_pairCover_right
    E G C D hCD hsep hE hC hD hUright hUleft hsU
  have heq : eval E + eval G + eval C + eval D =
      eval C + eval D + eval E + eval G := by
    abel
  rwa [heq] at hdet

/-- Every detected set of the four-cube sum covers at least one of the two
matchings.  Otherwise all four constituents have zero block sums. -/
theorem pairCover_or_pairCover_of_detected_fourCube {m t : ℕ}
    (C D E G : CubeTerm F m t)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hEG : cubePairs E.edges E.base = cubePairs G.edges G.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) {U : Finset (Fin m)}
    (hdet : Detected (eval C + eval D + eval E + eval G) U) :
    PairCover (cubePairs C.edges C.base) U ∨
      PairCover (cubePairs E.edges E.base) U := by
  rcases detected_add_cases hdet with hleft | hGsingle
  · rcases detected_add_cases hleft with hCDpair | hEsingle
    · exact Or.inl (pairCover_of_detected_pair C D hCD hC hD hCDpair)
    · have hEunsigned : Detected (cubeVec (F := F) E.edges E.base) U :=
        detected_cubeVec_of_detected_eval E hE hEsingle
      exact Or.inr ((matchingDetected_cubeVec E.disjoint E.base U).mp hEunsigned)
  · have hGunsigned : Detected (cubeVec (F := F) G.edges G.base) U :=
      detected_cubeVec_of_detected_eval G hG hGsingle
    have hGcover : PairCover (cubePairs G.edges G.base) U :=
      (matchingDetected_cubeVec G.disjoint G.base U).mp hGunsigned
    exact Or.inr (hEG ▸ hGcover)

/-- The proper-cover detection data available in a two-pair expansion.  The
first two fields give separator labels which force detection away from common
covers.  The third field bounds every detected set by the union of the two
matching-cover families. -/
def ProperCoverDetection {m t : ℕ} (C D E G : CubeTerm F m t) : Prop :=
  (∃ r : Fin m, ∀ U : Finset (Fin m),
    PairCover (cubePairs C.edges C.base) U →
    ¬ PairCover (cubePairs E.edges E.base) U → r ∈ U →
      Detected (eval C + eval D + eval E + eval G) U) ∧
  (∃ s : Fin m, ∀ U : Finset (Fin m),
    PairCover (cubePairs E.edges E.base) U →
    ¬ PairCover (cubePairs C.edges C.base) U → s ∈ U →
      Detected (eval C + eval D + eval E + eval G) U) ∧
  (∀ U : Finset (Fin m), Detected (eval C + eval D + eval E + eval G) U →
    PairCover (cubePairs C.edges C.base) U ∨
      PairCover (cubePairs E.edges E.base) U)

/-- The exact proper-cover detection interface supplied by both unpaired
moves.  On a proper left cover, retaining the left separator detects the whole
sum; on a proper right cover, retaining the right separator does the same.
Every detected set lies in the union of the two matching-cover families.
There is deliberately no assertion about common covers. -/
theorem properCoverDetection_of_unpairedBaseMoves {m t : ℕ}
    (C D E G : CubeTerm F m t)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hEG : cubePairs E.edges E.base = cubePairs G.edges G.base)
    (hmoveLeft : UnpairedBaseMove C D) (hmoveRight : UnpairedBaseMove E G)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) : ProperCoverDetection C D E G := by
  obtain ⟨r, hrsep⟩ := exists_freeLabelSeparator_of_unpairedBaseMove C D hCD hmoveLeft
  obtain ⟨s, hssep⟩ := exists_freeLabelSeparator_of_unpairedBaseMove E G hEG hmoveRight
  refine ⟨⟨r, fun U hUP hUQ hrU =>
    detected_fourCube_of_left_separator_of_not_pairCover_right
      C D E G hEG hrsep hC hE hG hUP hUQ hrU⟩, ⟨s, ?_⟩, ?_⟩
  · intro U hUQ hUP hsU
    exact detected_fourCube_of_right_separator_of_not_pairCover_left
      C D E G hCD hssep hC hD hE hUQ hUP hsU
  · intro U hdet
    exact pairCover_or_pairCover_of_detected_fourCube C D E G hCD hEG hC hD hE hG hdet

/-- **Sharpened genuine two-pair residual.**  The P145 alternative between
middle connectivity and two unpaired moves is strengthened here: in the second
case we also obtain the complete proper-cover detection interface.  This does
not prove middle connectivity on common covers, and it does not prove any of
`TargetMinimalFourExclusion`, `DepthFourPartitionProperty`, `PartitionLemma`,
or `paper_thm_source_statement`. -/
theorem middleConnected_or_properCoverDetection_of_twoPairs {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hEG : cubePairs E.edges E.base = cubePairs G.edges G.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) ∨
      ProperCoverDetection C D E G := by
  rcases middleConnected_or_unpairedBaseMoves_of_twoPairs
    C D E G hhigher hCD hEG hCE hC hD hE hG with hconn | hmoves
  · exact Or.inl hconn
  · exact Or.inr (properCoverDetection_of_unpairedBaseMoves
      C D E G hCD hEG hmoves.1 hmoves.2 hC hD hE hG)

/-- The full four-cube coefficient residual with the new proper-cover
interface attached to every repeated-pair alternative.  The original P145
matching equalities, matching inequalities, and unpaired moves are all kept,
so this predicate literally implies `FourCubeCoefficientResidual`. -/
def FourCubeProperCoverResidual {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) : Prop :=
  ((cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base) ∧
    NoTripleCommonPosImage C D E G) ∨
  (cubePairs C.edges C.base = cubePairs D.edges D.base ∧
    cubePairs E.edges E.base = cubePairs G.edges G.base ∧
    cubePairs C.edges C.base ≠ cubePairs E.edges E.base ∧
    UnpairedBaseMove C D ∧ UnpairedBaseMove E G ∧
    ProperCoverDetection C D E G) ∨
  (cubePairs C.edges C.base = cubePairs E.edges E.base ∧
    cubePairs D.edges D.base = cubePairs G.edges G.base ∧
    cubePairs C.edges C.base ≠ cubePairs D.edges D.base ∧
    UnpairedBaseMove C E ∧ UnpairedBaseMove D G ∧
    ProperCoverDetection C E D G) ∨
  (cubePairs C.edges C.base = cubePairs G.edges G.base ∧
    cubePairs D.edges D.base = cubePairs E.edges E.base ∧
    cubePairs C.edges C.base ≠ cubePairs D.edges D.base ∧
    UnpairedBaseMove C G ∧ UnpairedBaseMove D E ∧
    ProperCoverDetection C G D E)

/-- Forget only the new detection interface and recover the exact P145
coefficient residual. -/
theorem coefficientResidual_of_properCoverResidual {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hres : FourCubeProperCoverResidual C D E G) :
    FourCubeCoefficientResidual C D E G := by
  rcases hres with hcommon | hleft | hmiddle | hright
  · exact Or.inl hcommon
  · exact Or.inr (Or.inl ⟨hleft.1, hleft.2.1, hleft.2.2.1,
      hleft.2.2.2.1, hleft.2.2.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hmiddle.1, hmiddle.2.1, hmiddle.2.2.1,
      hmiddle.2.2.2.1, hmiddle.2.2.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hright.1, hright.2.1, hright.2.2.1,
      hright.2.2.2.1, hright.2.2.2.2.1⟩))

/-- **Full higher-detected four-cube strengthening.**  P145's unified
coefficient residual is extended by proper-cover detection in each of the
three genuine repeated-pair geometries.  The common-matching alternative is
unchanged.  This remains an intermediate residual theorem, not a proof of
unrestricted four-cube connectivity or of the source Nullstellensatz. -/
theorem middleConnected_or_properCoverResidual_of_higherDetected_fourCube {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) ∨
      FourCubeProperCoverResidual C D E G := by
  rcases middleConnected_or_coefficientResidual_of_higherDetected_fourCube
    C D E G hhigher hC hD hE hG with hconn | hres
  · exact Or.inl hconn
  · rcases hres with hcommon | hleft | hmiddle | hright
    · exact Or.inr (Or.inl hcommon)
    · have hproper := properCoverDetection_of_unpairedBaseMoves
        C D E G hleft.1 hleft.2.1 hleft.2.2.2.1 hleft.2.2.2.2 hC hD hE hG
      exact Or.inr (Or.inr (Or.inl ⟨hleft.1, hleft.2.1, hleft.2.2.1,
        hleft.2.2.2.1, hleft.2.2.2.2, hproper⟩))
    · have hproper := properCoverDetection_of_unpairedBaseMoves
        C E D G hmiddle.1 hmiddle.2.1 hmiddle.2.2.2.1 hmiddle.2.2.2.2
        hC hE hD hG
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hmiddle.1, hmiddle.2.1,
        hmiddle.2.2.1, hmiddle.2.2.2.1, hmiddle.2.2.2.2, hproper⟩)))
    · have hproper := properCoverDetection_of_unpairedBaseMoves
        C G D E hright.1 hright.2.1 hright.2.2.2.1 hright.2.2.2.2
        hC hG hD hE
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hright.1, hright.2.1,
        hright.2.2.1, hright.2.2.2.1, hright.2.2.2.2, hproper⟩)))

end Zpd.PaperM2.FourCubeUnpairedSeparator
