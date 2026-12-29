import Research.Zpd.PaperNullstellensatzM2FourCubeExternalFlipGrid
import Research.Zpd.PaperNullstellensatzM2TwoMatchingClassResidual

/-!
# Common covers for two separated external-flip matching classes

P148 treats common covers of two arbitrary matching classes as the unresolved
part of `MatchingClassResidual`.  This module proves an exact common-cover
result for two opposite external-flip pairs whose matchings may be different.
The geometric hypotheses retain both matchings and both paired geometries.

There are two independent ingredients.  If neither moved label is retained,
external-edge invariance makes each opposite pair cancel blockwise.  On an
augmented cover of either matching, a retained-position joint-privacy
hypothesis makes the corresponding anchor cube survive all three competitors.
Thus detection is exactly the union of the two augmented matching-cover
families.  Canonical matching completion then proves middle connectivity,
including paths through common covers.

No detection union is inferred from minimum-transversal cancellation or from
separators alone: the blockwise cancellation and coverwise joint privacy are
both explicit premises.  No assertion is made that the general sharp residual
satisfies the displayed external-flip geometry.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TwoMatchingExternalFlipGrid

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.TwoCubeCancellation
open Zpd.PaperM2.FourCubeUnpairedSeparator
open Zpd.PaperM2.FourCubeExternalFlipGrid
open Zpd.PaperM2.LongCubeRecursive
open Zpd.PaperM2.RecursiveJointPrivacy

universe u
variable {F : Type u} [Field F]

/-- Two opposite external-flip pairs with possibly different label matchings.
The same position edge is external to both cubes, and it carries the same two
labels in the two anchor words.  The mate equalities retain the signs and the
flipped base words exactly. -/
def TwoMatchingGrid {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (P Q : Finset (Finset (Fin (2 * q)))) (e : Edge (2 * q)) : Prop :=
  (cubePairs C.edges C.base = P ∧ cubePairs D.edges D.base = P ∧
    cubePairs E.edges E.base = Q ∧ cubePairs G.edges G.base = Q) ∧
  D = oppositeFlip C e ∧ G = oppositeFlip E e ∧
  (∀ f ∈ C.edges, EdgeDisjoint e f) ∧ (∀ f ∈ E.edges, EdgeDisjoint e f) ∧
  E.base e.pos = C.base e.pos ∧ E.base e.succ = C.base e.succ

/-- The common-matching grid from P148 is the diagonal case `P = Q` of the
new two-matching geometry. -/
theorem twoMatchingExternalFlipGrid_of_externalFlipGrid {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    {P : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hgrid : ExternalFlipGrid C D E G P e) :
    TwoMatchingGrid C D E G P P e := by
  exact hgrid

/-- The two moved-pair expressions coincide because the external edge carries
the same labels in the two anchor words. -/
lemma movedPair_right_eq_left {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    {P Q : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hgrid : TwoMatchingGrid C D E G P Q e) :
    movedPair E e = movedPair C e := by
  rcases hgrid with ⟨_, _, _, _, _, hEpos, hEsucc⟩
  unfold movedPair
  rw [hEpos, hEsucc]

/-- **Left-anchor survival.**  On a cover of the left matching augmented by
its moved pair, the flipped mate is separated at a retained moved label.
The displayed `GridSeparated` premise separates the other two competitors at
retained positions.  Joint privacy therefore detects the whole sum without
assuming anything about cancellation on a common cover. -/
lemma detected_of_leftOppositeFlip_of_gridSeparated {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    {P : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hCP : cubePairs C.edges C.base = P)
    (hDP : cubePairs D.edges D.base = P)
    (hD : D = oppositeFlip C e)
    (heC : ∀ f ∈ C.edges, EdgeDisjoint e f)
    (hC : C.coeff ≠ 0) {U : Finset (Fin (2 * q))}
    (hU : PairCover (insert (movedPair C e) P) U)
    (hsep : GridSeparated C E G U) :
    Detected (eval C + eval D + eval E + eval G) U := by
  subst D
  have hUP : PairCover P U := by
    intro p hp
    exact hU p (Finset.mem_insert_of_mem hp)
  have hQmoved : (movedPair C e ∩ U).Nonempty := by
    apply hU (movedPair C e)
    exact Finset.mem_insert_self _ _
  have hCcover : EdgeCover C.edges C.base U := by
    apply Zpd.PaperM2.TwoCubeCancellation.edgeCover_of_pairCover_cubePairs
    rw [hCP]
    exact hUP
  have hCbase : cubeVec (F := F) C.edges C.base C.base ≠ 0 := by
    rw [cubeVec_base C.edges C.disjoint C.base]
    exact one_ne_zero
  have hEmem : E ∈ [E, G] := List.mem_cons_self
  have hGmem : G ∈ [E, G] := List.mem_cons_of_mem E List.mem_cons_self
  have hprivate : JointPositionPrivate [oppositeFlip C e, E, G] U C.base := by
    apply jointPositionPrivate_of_posImage_incompatible U.toList
    · intro r hr
      exact Finset.mem_toList.mp hr
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · obtain ⟨r, hrU, hr⟩ :=
          oppositeFlip_separated C e (hCP.trans hDP.symm) heC hQmoved
        exact ⟨r, Finset.mem_toList.mpr hrU, hr⟩
      · obtain ⟨r, hrU, hr⟩ := hsep _ hEmem
        exact ⟨r, Finset.mem_toList.mpr hrU, hr⟩
      · obtain ⟨r, hrU, hr⟩ := hsep _ hGmem
        exact ⟨r, Finset.mem_toList.mpr hrU, hr⟩
  have hdet :=
    Zpd.PaperM2.JointPositionCancellation.detected_eval_add_evalList_of_jointPrivate
      C [oppositeFlip C e, E, G] hC hCcover hCbase hprivate
  have hsum : eval C + evalList [oppositeFlip C e, E, G] =
      eval C + eval (oppositeFlip C e) + eval E + eval G := by
    simp only [evalList_cons, evalList_nil, add_zero]
    abel
  rwa [hsum] at hdet

/-- Detection from the left augmented cover is the left-anchor survival lemma
with the geometric fields taken from the two-matching grid. -/
lemma detected_twoMatchingExternalFlipGrid_of_leftCover {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    {P Q : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hgrid : TwoMatchingGrid C D E G P Q e)
    (hC : C.coeff ≠ 0) {U : Finset (Fin (2 * q))}
    (hU : PairCover (insert (movedPair C e) P) U)
    (hsep : GridSeparated C E G U) :
    Detected (eval C + eval D + eval E + eval G) U := by
  rcases hgrid with ⟨⟨hCP, hDP, _, _⟩, hD, _, heC, _, _, _⟩
  exact detected_of_leftOppositeFlip_of_gridSeparated
    C D E G hCP hDP hD heC hC hU hsep

/-- Detection from the right augmented cover uses the right anchor and then
restores the original order of the four summands. -/
lemma detected_twoMatchingExternalFlipGrid_of_rightCover {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    {P Q : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hgrid : TwoMatchingGrid C D E G P Q e)
    (hE : E.coeff ≠ 0) {U : Finset (Fin (2 * q))}
    (hU : PairCover (insert (movedPair C e) Q) U)
    (hsep : GridSeparated E C D U) :
    Detected (eval C + eval D + eval E + eval G) U := by
  have hmove := movedPair_right_eq_left C D E G hgrid
  have hUE : PairCover (insert (movedPair E e) Q) U := by
    rwa [hmove]
  rcases hgrid with ⟨⟨_, _, hEP, hGP⟩, _, hG, _, heE, _, _⟩
  have hdet := detected_of_leftOppositeFlip_of_gridSeparated
    E G C D hEP hGP hG heE hE hUE hsep
  have hsum : eval E + eval G + eval C + eval D =
      eval C + eval D + eval E + eval G := by
    abel
  rwa [hsum] at hdet

/-- If both moved labels are absent, each opposite external-flip pair has zero
block sum.  Adding the two equations proves blockwise cancellation of the
whole two-matching sum. -/
lemma partSum_twoMatchingExternalFlipGrid_eq_zero {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    {P Q : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hgrid : TwoMatchingGrid C D E G P Q e)
    {U : Finset (Fin (2 * q))}
    (hpos : C.base e.pos ∉ U) (hsucc : C.base e.succ ∉ U)
    (σ : Equiv.Perm (Fin (2 * q))) :
    partSum (eval C + eval D + eval E + eval G) U σ = 0 := by
  rcases hgrid with ⟨_, rfl, rfl, heC, heE, hEpos, hEsucc⟩
  have hleft := partSum_add_oppositeFlip_eq_zero C heC hpos hsucc σ
  have hright := partSum_add_oppositeFlip_eq_zero E heE
    (by rwa [hEpos]) (by rwa [hEsucc]) σ
  rw [show eval C + eval (oppositeFlip C e) + eval E + eval (oppositeFlip E e) =
    (eval C + eval (oppositeFlip C e)) + (eval E + eval (oppositeFlip E e)) by
      abel]
  rw [partSum_add, hleft, hright, add_zero]

/-- Every detected set covers at least one of the two original matchings.
This is the ordinary common-matching support bound; no cancellation on the
complementary matching is needed. -/
lemma pairCover_or_pairCover_of_detected_twoMatchingExternalFlipGrid {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    {P Q : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hgrid : TwoMatchingGrid C D E G P Q e)
    (hC : C.coeff ≠ 0) (hE : E.coeff ≠ 0)
    {U : Finset (Fin (2 * q))}
    (hdet : Detected (eval C + eval D + eval E + eval G) U) :
    PairCover P U ∨ PairCover Q U := by
  rcases hgrid with ⟨⟨hCP, hDP, hEP, hGP⟩, hD, hG, _, _, _, _⟩
  have hDcoeff : D.coeff ≠ 0 := by
    rw [hD]
    exact neg_ne_zero.mpr hC
  have hGcoeff : G.coeff ≠ 0 := by
    rw [hG]
    exact neg_ne_zero.mpr hE
  have hcover := pairCover_or_pairCover_of_detected_fourCube
    C D E G (hCP.trans hDP.symm) (hEP.trans hGP.symm)
    hC hDcoeff hE hGcoeff hdet
  rw [hCP, hEP] at hcover
  exact hcover

/-- A detected set retains at least one moved label.  Otherwise the blockwise
external-flip cancellation equation contradicts the defining nonzero block
sum of `Detected`. -/
lemma nonempty_movedPair_inter_of_detected_twoMatchingExternalFlipGrid {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    {P Q : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hgrid : TwoMatchingGrid C D E G P Q e)
    {U : Finset (Fin (2 * q))}
    (hdet : Detected (eval C + eval D + eval E + eval G) U) :
    (movedPair C e ∩ U).Nonempty := by
  by_contra hno
  have hpos : C.base e.pos ∉ U := by
    intro hpos
    apply hno
    refine ⟨C.base e.pos, Finset.mem_inter.mpr ⟨?_, hpos⟩⟩
    exact Finset.mem_insert_self _ _
  have hsucc : C.base e.succ ∉ U := by
    intro hsucc
    apply hno
    refine ⟨C.base e.succ, Finset.mem_inter.mpr ⟨?_, hsucc⟩⟩
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨σ, hσ⟩ := hdet
  apply hσ
  exact partSum_twoMatchingExternalFlipGrid_eq_zero
    C D E G hgrid hpos hsucc σ

/-- **Exact two-matching common-cover theorem.**  Detection is equivalent to
covering one original matching and meeting the common moved pair.  In
particular, a common cover of the two augmented matchings is detected by either
anchor-survival theorem; no cross-matching cancellation is assumed. -/
theorem detected_twoMatchingExternalFlipGrid_iff {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    {P Q : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hgrid : TwoMatchingGrid C D E G P Q e)
    (hC : C.coeff ≠ 0) (hE : E.coeff ≠ 0) (U : Finset (Fin (2 * q)))
    (hsepLeft : PairCover (insert (movedPair C e) P) U →
      GridSeparated C E G U)
    (hsepRight : PairCover (insert (movedPair C e) Q) U →
      GridSeparated E C D U) :
    Detected (eval C + eval D + eval E + eval G) U ↔
      PairCover (insert (movedPair C e) P) U ∨
        PairCover (insert (movedPair C e) Q) U := by
  constructor
  · intro hdet
    have hmoved :=
      nonempty_movedPair_inter_of_detected_twoMatchingExternalFlipGrid
        C D E G hgrid hdet
    have hcover := pairCover_or_pairCover_of_detected_twoMatchingExternalFlipGrid
      C D E G hgrid hC hE hdet
    rcases hcover with hP | hQ
    · left
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hmoved
      · exact hP p hp
    · right
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hmoved
      · exact hQ p hp
  · intro hcover
    rcases hcover with hP | hQ
    · exact detected_twoMatchingExternalFlipGrid_of_leftCover
        C D E G hgrid hC hP (hsepLeft hP)
    · exact detected_twoMatchingExternalFlipGrid_of_rightCover
        C D E G hgrid hE hQ (hsepRight hQ)

/-- Adjoining the external moved pair to either original matching gives a pair
matching.  The two moved labels are disjoint from every original label pair. -/
lemma pairMatching_insert_movedPair_of_external {q : ℕ}
    (C : CubeTerm F (2 * q) 3)
    {P : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hCP : cubePairs C.edges C.base = P)
    (heC : ∀ f ∈ C.edges, EdgeDisjoint e f) :
    PairMatching (insert (movedPair C e) P) := by
  have hP : PairMatching P := by
    rw [← hCP]
    exact pairMatching_cubePairs C.disjoint C.base
  have hfreePos := not_eq_base_endpoints_of_external C heC (Or.inl rfl)
  have hfreeSucc := not_eq_base_endpoints_of_external C heC (Or.inr rfl)
  have hpos : C.base e.pos ∉ matchingLabels P := by
    intro hmem
    obtain ⟨p, hp, hxp⟩ := mem_matchingLabels_iff.mp hmem
    rw [← hCP] at hp
    obtain ⟨f, hf, rfl⟩ := mem_cubePairs.mp hp
    rw [edgeLabelPair_eq_pair] at hxp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
    rcases hxp with hxp | hxp
    · exact (hfreePos f hf).1 hxp
    · exact (hfreePos f hf).2 hxp
  have hsucc : C.base e.succ ∉ matchingLabels P := by
    intro hmem
    obtain ⟨p, hp, hxp⟩ := mem_matchingLabels_iff.mp hmem
    rw [← hCP] at hp
    obtain ⟨f, hf, rfl⟩ := mem_cubePairs.mp hp
    rw [edgeLabelPair_eq_pair] at hxp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
    rcases hxp with hxp | hxp
    · exact (hfreeSucc f hf).1 hxp
    · exact (hfreeSucc f hf).2 hxp
  have hne : C.base e.pos ≠ C.base e.succ := by
    intro h
    exact Edge.pos_ne_succ e (C.base.injective h)
  exact pairMatching_insert_pair hP hpos hsucc hne

/-- The right augmented matching, expressed with the left anchor's moved
labels, is also a pair matching. -/
lemma pairMatching_insert_leftMovedPair_right {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    {P Q : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hgrid : TwoMatchingGrid C D E G P Q e) :
    PairMatching (insert (movedPair C e) Q) := by
  have hright := pairMatching_insert_movedPair_of_external
    E hgrid.1.2.2.1 hgrid.2.2.2.2.1
  have hmove := movedPair_right_eq_left C D E G hgrid
  rwa [hmove] at hright

/-- **Middle connectivity across common covers.**  The exact detection theorem
presents the sum as a two-family matching-cover union.  Matching completion
supplies a common middle cover of the two augmented matchings, and the
canonical matching-family graph theorem finishes the proof. -/
theorem middleConnected_twoMatchingExternalFlipGrid {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    {P Q : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hgrid : TwoMatchingGrid C D E G P Q e)
    (hC : C.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hsepLeft : ∀ U : Finset (Fin (2 * q)),
      PairCover (insert (movedPair C e) P) U → GridSeparated C E G U)
    (hsepRight : ∀ U : Finset (Fin (2 * q)),
      PairCover (insert (movedPair C e) Q) U → GridSeparated E C D U) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) := by
  apply Zpd.PaperM2.PartitionKernel.middleConnected_of_pairMatchingFamilyDetected
    (Ms := {insert (movedPair C e) P, insert (movedPair C e) Q})
  · intro R hR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl
    · exact pairMatching_insert_movedPair_of_external C hgrid.1.1 hgrid.2.2.2.1
    · exact pairMatching_insert_leftMovedPair_right C D E G hgrid
  · intro U
    rw [detected_twoMatchingExternalFlipGrid_iff
      C D E G hgrid hC hE U (hsepLeft U) (hsepRight U)]
    constructor
    · intro hcover
      rcases hcover with hP | hQ
      · exact ⟨insert (movedPair C e) P, Finset.mem_insert_self _ _, hP⟩
      · exact ⟨insert (movedPair C e) Q,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hQ⟩
    · rintro ⟨R, hR, hcover⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl
      · exact Or.inl hcover
      · exact Or.inr hcover


/-- Coverwise retained-position separation reduces to minimum transversals.
Every larger cover contains such a transversal, and the separating label is
then retained in the larger cover as well. -/
lemma gridSeparated_of_minimumTransversals {q : ℕ}
    (C E G : CubeTerm F (2 * q) 3)
    {R : Finset (Finset (Fin (2 * q)))} (hR : PairMatching R)
    (hsep : ∀ T : Finset (Fin (2 * q)), T.card = R.card → PairCover R T →
      GridSeparated C E G T)
    {U : Finset (Fin (2 * q))} (hU : PairCover R U) :
    GridSeparated C E G U := by
  obtain ⟨T, hTU, hTcard, hTcover⟩ :=
    Zpd.PaperM2.CubeSurvival.exists_pairCover_subset_card hR hU
  intro X hX
  obtain ⟨r, hrT, hr⟩ := hsep T hTcard hTcover X hX
  exact ⟨r, hTU hrT, hr⟩

/-- Finite-minimum-transversal form of the connectivity theorem.  The two
augmented pair matchings make the displayed all-cover hypotheses equivalent to
the checks on their minimum transversals. -/
theorem middleConnected_twoMatchingExternalFlipGrid_of_minimumTransversals {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    {P Q : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hgrid : TwoMatchingGrid C D E G P Q e)
    (hC : C.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hsepLeft : ∀ T : Finset (Fin (2 * q)),
      T.card = (insert (movedPair C e) P).card →
      PairCover (insert (movedPair C e) P) T → GridSeparated C E G T)
    (hsepRight : ∀ T : Finset (Fin (2 * q)),
      T.card = (insert (movedPair C e) Q).card →
      PairCover (insert (movedPair C e) Q) T → GridSeparated E C D T) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) := by
  apply middleConnected_twoMatchingExternalFlipGrid C D E G hgrid hC hE
  · intro U hU
    exact gridSeparated_of_minimumTransversals C E G
      (pairMatching_insert_movedPair_of_external C hgrid.1.1 hgrid.2.2.2.1)
      hsepLeft hU
  · intro U hU
    exact gridSeparated_of_minimumTransversals E C D
      (pairMatching_insert_leftMovedPair_right C D E G hgrid) hsepRight hU


/-- A retained position differs from both endpoints of a competitor edge
precisely when it lies outside that paired label's position image.  This is the
paired-label counterpart of the unpaired separator used in P148. -/
lemma base_not_mem_posImage_of_paired_of_ne {m t : ℕ}
    (C D : CubeTerm F m t) {e : Edge m} (he : e ∈ D.edges) {r : Fin m}
    (hr : r = D.base e.pos ∨ r = D.base e.succ)
    (hne : (C.base.symm r).val ≠ e.pos.val ∧
      (C.base.symm r).val ≠ e.succ.val) :
    (C.base.symm r).val ∉ posImage (F := F) D.edges D.base r := by
  rw [posImage_eq_of_paired D.disjoint D.base he hr]
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hpos | hsucc
  · exact hne.1 hpos
  · exact hne.2 hsucc

section DistinctMatchingWitness

/-- First adjacent position edge of the explicit nonvacuity witness. -/
def witnessEdge0 : Edge 8 :=
  ⟨⟨0, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- Second adjacent position edge of the explicit nonvacuity witness. -/
def witnessEdge1 : Edge 8 :=
  ⟨⟨2, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- Third adjacent position edge of the explicit nonvacuity witness. -/
def witnessEdge2 : Edge 8 :=
  ⟨⟨4, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- External adjacent edge carrying labels `6` and `7`. -/
def witnessExternal : Edge 8 :=
  ⟨⟨6, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- The three generating edges, shared by the two distinct label geometries. -/
def witnessEdges : List (Edge 8) := [witnessEdge0, witnessEdge1, witnessEdge2]

/-- The three generating position edges are pairwise disjoint. -/
lemma witnessEdges_disjoint : DisjointEdges witnessEdges := by
  unfold witnessEdges DisjointEdges
  constructor
  · constructor
    · constructor
      · trivial
      · intro f hf
        exact (List.not_mem_nil hf).elim
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst f
      unfold EdgeDisjoint witnessEdge1 witnessEdge2
      exact Or.inl (of_decide_eq_true rfl)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · unfold EdgeDisjoint witnessEdge0 witnessEdge1
      exact Or.inl (of_decide_eq_true rfl)
    · unfold EdgeDisjoint witnessEdge0 witnessEdge2
      exact Or.inl (of_decide_eq_true rfl)

/-- The external edge is disjoint from every generating position edge. -/
lemma witnessExternal_external : ∀ f ∈ witnessEdges, EdgeDisjoint witnessExternal f := by
  intro f hf
  simp only [witnessEdges, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · unfold EdgeDisjoint witnessExternal witnessEdge0
    exact Or.inr (of_decide_eq_true rfl)
  · unfold EdgeDisjoint witnessExternal witnessEdge1
    exact Or.inr (of_decide_eq_true rfl)
  · unfold EdgeDisjoint witnessExternal witnessEdge2
    exact Or.inr (of_decide_eq_true rfl)

/-- The second base word is the involution exchanging positions `1,2` and
`3,4`; positions `6,7` still carry labels `6,7`. -/
def witnessBaseE : Equiv.Perm (Fin 8) where
  toFun := ![0, 2, 1, 4, 3, 5, 6, 7]
  invFun := ![0, 2, 1, 4, 3, 5, 6, 7]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- Left anchor cube, based at the identity word. -/
def witnessC : CubeTerm (ZMod 2) 8 3 :=
  { coeff := 1
    edges := witnessEdges
    base := 1
    disjoint := witnessEdges_disjoint
    length_eq := rfl }

/-- Left opposite mate, obtained by the external flip. -/
def witnessD : CubeTerm (ZMod 2) 8 3 := oppositeFlip witnessC witnessExternal

/-- Right anchor cube with a different label matching on the same positions. -/
def witnessE : CubeTerm (ZMod 2) 8 3 :=
  { coeff := 1
    edges := witnessEdges
    base := witnessBaseE
    disjoint := witnessEdges_disjoint
    length_eq := rfl }

/-- Right opposite mate, obtained by the same external flip. -/
def witnessG : CubeTerm (ZMod 2) 8 3 := oppositeFlip witnessE witnessExternal

/-- Left label matching. -/
def witnessP : Finset (Finset (Fin 8)) := {{0, 1}, {2, 3}, {4, 5}}

/-- Right label matching, deliberately different from `witnessP`. -/
def witnessQ : Finset (Finset (Fin 8)) := {{0, 2}, {1, 4}, {3, 5}}

/-- The four explicit cubes form a two-matching external-flip grid. -/
lemma witness_twoMatchingGrid :
    TwoMatchingGrid (q := 4) witnessC witnessD witnessE witnessG witnessP witnessQ
      witnessExternal := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl
  · exact witnessExternal_external
  · exact witnessExternal_external
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl

/-- The new geometry is genuinely off the old diagonal branch. -/
lemma witnessP_ne_witnessQ : witnessP ≠ witnessQ := by
  exact of_decide_eq_true rfl


/-- On every left augmented cover, one of labels `2,3` is retained.  Either
label separates the identity anchor from both right-hand cubes: the second
base puts `2` on the first edge and `3` on the third edge. -/
lemma witness_gridSeparated_left {T : Finset (Fin 8)}
    (hT : PairCover (insert (movedPair witnessC witnessExternal) witnessP) T) :
    GridSeparated (q := 4) witnessC witnessE witnessG T := by
  have hP : PairCover witnessP T := by
    intro p hp
    exact hT p (Finset.mem_insert_of_mem hp)
  obtain ⟨r, hr⟩ := hP ({2, 3} : Finset (Fin 8)) (by
    exact of_decide_eq_true rfl)
  have hrT : r ∈ T := (Finset.mem_inter.mp hr).2
  have hrpair : r = 2 ∨ r = 3 := by
    have hrmem := (Finset.mem_inter.mp hr).1
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hrmem
  intro X hX
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl
  · rcases hrpair with rfl | rfl
    · refine ⟨2, hrT, ?_⟩
      apply base_not_mem_posImage_of_paired_of_ne witnessC witnessE
        (e := witnessEdge0)
      · exact List.mem_cons_self
      · exact Or.inr (of_decide_eq_true rfl)
      · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    · refine ⟨3, hrT, ?_⟩
      apply base_not_mem_posImage_of_paired_of_ne witnessC witnessE
        (e := witnessEdge2)
      · exact List.mem_cons_of_mem witnessEdge0
          (List.mem_cons_of_mem witnessEdge1 List.mem_cons_self)
      · exact Or.inl (of_decide_eq_true rfl)
      · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
  · rcases hrpair with rfl | rfl
    · refine ⟨2, hrT, ?_⟩
      apply base_not_mem_posImage_of_paired_of_ne witnessC witnessG
        (e := witnessEdge0)
      · exact List.mem_cons_self
      · exact Or.inr (of_decide_eq_true rfl)
      · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    · refine ⟨3, hrT, ?_⟩
      apply base_not_mem_posImage_of_paired_of_ne witnessC witnessG
        (e := witnessEdge2)
      · exact List.mem_cons_of_mem witnessEdge0
          (List.mem_cons_of_mem witnessEdge1 List.mem_cons_self)
      · exact Or.inl (of_decide_eq_true rfl)
      · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- On every right augmented cover, one of labels `1,4` is retained.  Either
label separates the second anchor from both left-hand cubes: the second base
puts `1` on the second edge and `4` on the second edge as well, while the
identity base puts them on the first and third edges respectively. -/
lemma witness_gridSeparated_right {T : Finset (Fin 8)}
    (hT : PairCover (insert (movedPair witnessC witnessExternal) witnessQ) T) :
    GridSeparated (q := 4) witnessE witnessC witnessD T := by
  have hQ : PairCover witnessQ T := by
    intro p hp
    exact hT p (Finset.mem_insert_of_mem hp)
  obtain ⟨r, hr⟩ := hQ ({1, 4} : Finset (Fin 8)) (by
    exact of_decide_eq_true rfl)
  have hrT : r ∈ T := (Finset.mem_inter.mp hr).2
  have hrpair : r = 1 ∨ r = 4 := by
    have hrmem := (Finset.mem_inter.mp hr).1
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hrmem
  intro X hX
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl
  · rcases hrpair with rfl | rfl
    · refine ⟨1, hrT, ?_⟩
      apply base_not_mem_posImage_of_paired_of_ne witnessE witnessC
        (e := witnessEdge0)
      · exact List.mem_cons_self
      · exact Or.inr (of_decide_eq_true rfl)
      · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    · refine ⟨4, hrT, ?_⟩
      apply base_not_mem_posImage_of_paired_of_ne witnessE witnessC
        (e := witnessEdge2)
      · exact List.mem_cons_of_mem witnessEdge0
          (List.mem_cons_of_mem witnessEdge1 List.mem_cons_self)
      · exact Or.inl (of_decide_eq_true rfl)
      · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
  · rcases hrpair with rfl | rfl
    · refine ⟨1, hrT, ?_⟩
      apply base_not_mem_posImage_of_paired_of_ne witnessE witnessD
        (e := witnessEdge0)
      · exact List.mem_cons_self
      · exact Or.inr (of_decide_eq_true rfl)
      · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    · refine ⟨4, hrT, ?_⟩
      apply base_not_mem_posImage_of_paired_of_ne witnessE witnessD
        (e := witnessEdge2)
      · exact List.mem_cons_of_mem witnessEdge0
          (List.mem_cons_of_mem witnessEdge1 List.mem_cons_self)
      · exact Or.inl (of_decide_eq_true rfl)
      · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- **Nonvacuity of the distinct-matching theorem.**  The explicit `ZMod 2`
witness has unequal original matchings and a connected detected middle graph.
The two separator checks use only the matching-cover hypotheses, so the finite
minimum-transversal version applies directly. -/
theorem witness_distinct_matching_middleConnected :
    witnessP ≠ witnessQ ∧
      MiddleConnected (eval witnessC + eval witnessD + eval witnessE + eval witnessG)
        4 (4 + 1) := by
  refine ⟨witnessP_ne_witnessQ, ?_⟩
  apply middleConnected_twoMatchingExternalFlipGrid_of_minimumTransversals
    (q := 4) (P := witnessP) (Q := witnessQ) (e := witnessExternal)
    witnessC witnessD witnessE witnessG witness_twoMatchingGrid one_ne_zero one_ne_zero
  · intro T _hTcard hT
    exact witness_gridSeparated_left hT
  · intro T _hTcard hT
    exact witness_gridSeparated_right hT


/-- Exact detection for the explicit unequal-matching witness, obtained by
specializing the general common-cover theorem to its two retained-pair
separators. -/
theorem detected_witness_iff (T : Finset (Fin 8)) :
    Detected (eval witnessC + eval witnessD + eval witnessE + eval witnessG) T ↔
      PairCover (insert (movedPair witnessC witnessExternal) witnessP) T ∨
        PairCover (insert (movedPair witnessC witnessExternal) witnessQ) T := by
  exact detected_twoMatchingExternalFlipGrid_iff
    (q := 4) (P := witnessP) (Q := witnessQ) (e := witnessExternal)
    witnessC witnessD witnessE witnessG witness_twoMatchingGrid
    one_ne_zero one_ne_zero T
    (fun hT => witness_gridSeparated_left hT)
    (fun hT => witness_gridSeparated_right hT)

/-- The explicit witness satisfies higher detection.  Each side of the exact
cover union contains a minimum transversal of an augmented four-pair matching,
so every detected retained set has at least four labels. -/
theorem higherDetected_witness :
    ∀ T : Finset (Fin 8),
      Detected (eval witnessC + eval witnessD + eval witnessE + eval witnessG) T →
        3 < T.card := by
  have hPmatch : PairMatching (insert (movedPair witnessC witnessExternal) witnessP) :=
    pairMatching_insert_movedPair_of_external
      (q := 4) (P := witnessP) (e := witnessExternal) witnessC
      witness_twoMatchingGrid.1.1 witness_twoMatchingGrid.2.2.2.1
  have hQmatch : PairMatching (insert (movedPair witnessC witnessExternal) witnessQ) :=
    pairMatching_insert_leftMovedPair_right
      (q := 4) (P := witnessP) (Q := witnessQ) (e := witnessExternal)
      witnessC witnessD witnessE witnessG witness_twoMatchingGrid
  have hPcard : (insert (movedPair witnessC witnessExternal) witnessP).card = 4 := by
    exact of_decide_eq_true rfl
  have hQcard : (insert (movedPair witnessC witnessExternal) witnessQ).card = 4 := by
    exact of_decide_eq_true rfl
  have hleft : ∀ T : Finset (Fin 8),
      PairCover (insert (movedPair witnessC witnessExternal) witnessP) T → 3 < T.card := by
    intro T hT
    obtain ⟨S, hST, hScard, _hScover⟩ :=
      Zpd.PaperM2.CubeSurvival.exists_pairCover_subset_card hPmatch hT
    have hthree : 3 < (insert (movedPair witnessC witnessExternal) witnessP).card := by
      rw [hPcard]
      exact Nat.lt_succ_self 3
    exact hthree.trans_le (hScard ▸ Finset.card_le_card hST)
  have hright : ∀ T : Finset (Fin 8),
      PairCover (insert (movedPair witnessC witnessExternal) witnessQ) T → 3 < T.card := by
    intro T hT
    obtain ⟨S, hST, hScard, _hScover⟩ :=
      Zpd.PaperM2.CubeSurvival.exists_pairCover_subset_card hQmatch hT
    have hthree : 3 < (insert (movedPair witnessC witnessExternal) witnessQ).card := by
      rw [hQcard]
      exact Nat.lt_succ_self 3
    exact hthree.trans_le (hScard ▸ Finset.card_le_card hST)
  intro T hdet
  rcases (detected_witness_iff T).mp hdet with hP | hQ
  · exact hleft T hP
  · exact hright T hQ

end DistinctMatchingWitness

end Zpd.PaperM2.TwoMatchingExternalFlipGrid
