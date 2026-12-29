import Research.Zpd.PaperNullstellensatzM2FourCubeMixedGridObstruction
import Research.Zpd.PaperNullstellensatzM2MatchingCompletion

/-!
# Exact connectivity for a separated external-flip four-cube grid

Two opposite signed pairs of depth-three cubes are obtained by flipping the
same external adjacent edge.  The two pairs may have different paired-label
position geometries.  A coverwise retained-position separator between the two
geometries is kept as an explicit hypothesis; no free-label-only reduction is
asserted.

On a set missing both moved labels, external-edge invariance makes each
opposite pair cancel.  On a cover of the common matching and the moved-label
pair, the distinguished base word is joint-private, so the sum is detected.
Thus detection is exactly a one-matching cover family and the detected middle
graph is connected.  The argument works over every field.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeExternalFlipGrid

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.FourCubeSharpResidual
open Zpd.PaperM2.LongCubeRecursive
open Zpd.PaperM2.RecursiveJointPrivacy

universe u
variable {F : Type u} [Field F]

/-- The opposite signed cube obtained by flipping an adjacent position edge.
The edge need not be external; the cancellation lemmas below impose that
additional geometric hypothesis explicitly. -/
def oppositeFlip {m t : ℕ} (C : CubeTerm F m t) (e : Edge m) : CubeTerm F m t :=
  { C with coeff := -C.coeff, base := C.base * edgePerm e }

/-- The two labels moved by the external flip. -/
def movedPair {m t : ℕ} (C : CubeTerm F m t) (e : Edge m) : Finset (Fin m) :=
  {C.base e.pos, C.base e.succ}

/-- The geometric part of an external-flip grid.  Both opposite pairs use the
same adjacent edge and that edge carries the same two labels in `C` and `E`.
All four cubes retain the explicit common label matching `P`. -/
def ExternalFlipGrid {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (P : Finset (Finset (Fin (2 * q)))) (e : Edge (2 * q)) : Prop :=
  (cubePairs C.edges C.base = P ∧ cubePairs D.edges D.base = P ∧
    cubePairs E.edges E.base = P ∧ cubePairs G.edges G.base = P) ∧
  D = oppositeFlip C e ∧ G = oppositeFlip E e ∧
  (∀ f ∈ C.edges, EdgeDisjoint e f) ∧ (∀ f ∈ E.edges, EdgeDisjoint e f) ∧
  E.base e.pos = C.base e.pos ∧ E.base e.succ = C.base e.succ

/-- The remaining separator between the two paired geometries.  The labels
used for `E` and `G` may differ and may be paired; they only have to belong to
the particular cover `U`. -/
def GridSeparated {q : ℕ} (C E G : CubeTerm F (2 * q) 3)
    (U : Finset (Fin (2 * q))) : Prop :=
  ∀ X ∈ [E, G], ∃ r ∈ U,
    (C.base.symm r).val ∉ posImage (F := F) X.edges X.base r

/-- A moved label is unpaired in a cube when the flipped edge is external. -/
lemma not_eq_base_endpoints_of_external {m t : ℕ} (C : CubeTerm F m t)
    {e : Edge m} (he : ∀ f ∈ C.edges, EdgeDisjoint e f) {r : Fin m}
    (hr : r = C.base e.pos ∨ r = C.base e.succ) (f : Edge m) (hf : f ∈ C.edges) :
    r ≠ C.base f.pos ∧ r ≠ C.base f.succ := by
  have hdis := he f hf
  rcases hr with rfl | rfl
  · constructor
    · intro h
      exact (edgeDisjoint_pos_ne hdis) (C.base.injective h)
    · intro h
      exact (edgeDisjoint_pos_ne_succ hdis) (C.base.injective h)
  · constructor
    · intro h
      exact (edgeDisjoint_succ_ne_pos hdis) (C.base.injective h)
    · intro h
      exact (edgeDisjoint_succ_ne_succ hdis) (C.base.injective h)

/-- General arbitrary-field form of the retained-position separator at an
unpaired label.  Equal label matchings transfer unpairedness to the competitor. -/
lemma base_not_mem_posImage_of_unpaired {m t : ℕ} (C D : CubeTerm F m t)
    (hP : cubePairs C.edges C.base = cubePairs D.edges D.base) {r : Fin m}
    (hfree : ∀ f ∈ C.edges, r ≠ C.base f.pos ∧ r ≠ C.base f.succ)
    (hne : C.base.symm r ≠ D.base.symm r) :
    (C.base.symm r).val ∉ posImage (F := F) D.edges D.base r := by
  have hfreeD := free_right_of_cubePairs_eq hP hfree
  rw [posImage_eq_of_unpaired D.disjoint D.base hfreeD]
  simp only [Finset.mem_singleton]
  intro hval
  exact hne (Fin.ext hval)

/-- The first moved label has its two base positions exchanged by
`oppositeFlip`. -/
lemma oppositeFlip_symm_pos {m t : ℕ} (C : CubeTerm F m t) (e : Edge m) :
    (oppositeFlip C e).base.symm (C.base e.pos) = e.succ := by
  apply (oppositeFlip C e).base.injective
  rw [Equiv.apply_symm_apply]
  change C.base e.pos = (C.base * edgePerm e) e.succ
  rw [Equiv.Perm.mul_apply, edgePerm_apply_succ]

/-- The second moved label has its two base positions exchanged by
`oppositeFlip`. -/
lemma oppositeFlip_symm_succ {m t : ℕ} (C : CubeTerm F m t) (e : Edge m) :
    (oppositeFlip C e).base.symm (C.base e.succ) = e.pos := by
  apply (oppositeFlip C e).base.injective
  rw [Equiv.apply_symm_apply]
  change C.base e.succ = (C.base * edgePerm e) e.pos
  rw [Equiv.Perm.mul_apply, edgePerm_apply_pos]

/-- On a cover meeting the moved pair, the flipped mate is separated from the
distinguished base word at the retained moved label. -/
lemma oppositeFlip_separated {m t : ℕ} (C : CubeTerm F m t) (e : Edge m)
    (hP : cubePairs C.edges C.base = cubePairs (oppositeFlip C e).edges
      (oppositeFlip C e).base)
    (he : ∀ f ∈ C.edges, EdgeDisjoint e f) {U : Finset (Fin m)}
    (hU : (movedPair C e ∩ U).Nonempty) :
    ∃ r ∈ U, (C.base.symm r).val ∉
      posImage (F := F) (oppositeFlip C e).edges (oppositeFlip C e).base r := by
  obtain ⟨r, hr⟩ := hU
  have hrdata := Finset.mem_inter.mp hr
  have hrpair : r = C.base e.pos ∨ r = C.base e.succ := by
    simpa only [movedPair, Finset.mem_insert, Finset.mem_singleton] using hrdata.1
  have hfree := not_eq_base_endpoints_of_external C he hrpair
  rcases hrpair with rfl | rfl
  · refine ⟨C.base e.pos, hrdata.2, ?_⟩
    apply base_not_mem_posImage_of_unpaired C (oppositeFlip C e) hP
      (not_eq_base_endpoints_of_external C he (Or.inl rfl))
    rw [Equiv.symm_apply_apply, oppositeFlip_symm_pos]
    exact Edge.pos_ne_succ e
  · refine ⟨C.base e.succ, hrdata.2, ?_⟩
    apply base_not_mem_posImage_of_unpaired C (oppositeFlip C e) hP
      (not_eq_base_endpoints_of_external C he (Or.inr rfl))
    rw [Equiv.symm_apply_apply, oppositeFlip_symm_succ]
    exact (Edge.pos_ne_succ e).symm

/-- An opposite external-flip pair cancels on every block when both moved
labels are unretained. -/
lemma partSum_add_oppositeFlip_eq_zero {m t : ℕ} (C : CubeTerm F m t)
    {e : Edge m} (he : ∀ f ∈ C.edges, EdgeDisjoint e f) {U : Finset (Fin m)}
    (hpos : C.base e.pos ∉ U) (hsucc : C.base e.succ ∉ U)
    (σ : Equiv.Perm (Fin m)) :
    partSum (eval C + eval (oppositeFlip C e)) U σ = 0 := by
  have hflip : partSum (cubeVec (F := F) (oppositeFlip C e).edges
      (oppositeFlip C e).base) U σ = partSum (cubeVec (F := F) C.edges C.base) U σ := by
    exact partSum_cubeVec_base_mul_externalEdge C.disjoint he C.base hpos hsucc σ
  rw [partSum_add]
  unfold eval
  rw [partSum_smul, partSum_smul]
  change C.coeff * partSum (cubeVec (F := F) C.edges C.base) U σ +
    (-C.coeff) * partSum (cubeVec (F := F) (oppositeFlip C e).edges
      (oppositeFlip C e).base) U σ = 0
  rw [hflip, neg_mul]
  exact add_neg_cancel (C.coeff * partSum (cubeVec (F := F) C.edges C.base) U σ)

/-- List form of the four-cube sum used in the grid theorems. -/
lemma evalList_four {m t : ℕ} (C D E G : CubeTerm F m t) :
    evalList [C, D, E, G] = eval C + eval D + eval E + eval G := by
  simp only [evalList_cons, evalList_nil, add_zero]
  abel

/-- The external grid sum cancels completely when neither moved label is
retained. -/
lemma partSum_externalFlipGrid_eq_zero {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    {P : Finset (Finset (Fin (2 * q)))} {e : Edge (2 * q)}
    (hgrid : ExternalFlipGrid C D E G P e) {U : Finset (Fin (2 * q))}
    (hpos : C.base e.pos ∉ U) (hsucc : C.base e.succ ∉ U)
    (σ : Equiv.Perm (Fin (2 * q))) :
    partSum (eval C + eval D + eval E + eval G) U σ = 0 := by
  rcases hgrid with ⟨hmatch, rfl, rfl, heC, heE, hEpos, hEsucc⟩
  have hleft := partSum_add_oppositeFlip_eq_zero C heC hpos hsucc σ
  have hright := partSum_add_oppositeFlip_eq_zero E heE
    (by rwa [hEpos]) (by rwa [hEsucc]) σ
  rw [show eval C + eval (oppositeFlip C e) + eval E + eval (oppositeFlip E e) =
    (eval C + eval (oppositeFlip C e)) + (eval E + eval (oppositeFlip E e)) by abel]
  rw [partSum_add, hleft, hright, add_zero]

/-- Covering the common matching and the moved pair detects the whole grid.
The flipped mate is separated at the moved label, while `E` and `G` use the
explicit coverwise separator. -/
lemma detected_externalFlipGrid_of_pairCover {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) {P : Finset (Finset (Fin (2 * q)))}
    {e : Edge (2 * q)} (hgrid : ExternalFlipGrid C D E G P e)
    (hC : C.coeff ≠ 0) {U : Finset (Fin (2 * q))}
    (hU : PairCover (insert (movedPair C e) P) U)
    (hsep : GridSeparated C E G U) :
    Detected (eval C + eval D + eval E + eval G) U := by
  rcases hgrid with ⟨⟨hCP, hDP, hEP, hGP⟩, hD, hG, heC, heE, hEpos, hEsucc⟩
  subst D
  subst G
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
  unfold GridSeparated at hsep
  have hEmem : E ∈ [E, oppositeFlip E e] := List.mem_cons_self
  have hGmem : oppositeFlip E e ∈ [E, oppositeFlip E e] :=
    List.mem_cons_of_mem E List.mem_cons_self
  have hprivate : JointPositionPrivate [oppositeFlip C e, E, oppositeFlip E e] U C.base := by
    apply jointPositionPrivate_of_posImage_incompatible U.toList
    · intro r hr
      exact Finset.mem_toList.mp hr
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · obtain ⟨r, hrU, hr⟩ := oppositeFlip_separated C e (hCP.trans hDP.symm) heC hQmoved
        exact ⟨r, Finset.mem_toList.mpr hrU, hr⟩
      · obtain ⟨r, hrU, hr⟩ := hsep _ hEmem
        exact ⟨r, Finset.mem_toList.mpr hrU, hr⟩
      · obtain ⟨r, hrU, hr⟩ := hsep _ hGmem
        exact ⟨r, Finset.mem_toList.mpr hrU, hr⟩
  have hdet := Zpd.PaperM2.JointPositionCancellation.detected_eval_add_evalList_of_jointPrivate
    C [oppositeFlip C e, E, oppositeFlip E e] hC hCcover hCbase hprivate
  have hsum : eval C + evalList [oppositeFlip C e, E, oppositeFlip E e] =
      eval C + eval (oppositeFlip C e) + eval E + eval (oppositeFlip E e) := by
    simp only [evalList_cons, evalList_nil, add_zero]
    abel
  rwa [hsum] at hdet

/-- **Exact detection for a separated external-flip grid.**  Detection is
equivalent to covering the original three pairs together with the moved pair. -/
theorem detected_externalFlipGrid_iff {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) {P : Finset (Finset (Fin (2 * q)))}
    {e : Edge (2 * q)} (hgrid : ExternalFlipGrid C D E G P e)
    (hC : C.coeff ≠ 0) (hE : E.coeff ≠ 0) (U : Finset (Fin (2 * q)))
    (hsep : PairCover (insert (movedPair C e) P) U → GridSeparated C E G U) :
    Detected (eval C + eval D + eval E + eval G) U ↔
      PairCover (insert (movedPair C e) P) U := by
  constructor
  · intro hdet
    rcases hgrid with ⟨⟨hCP, hDP, hEP, hGP⟩, hD, hG, heC, heE, hEpos, hEsucc⟩
    have hmatch : ∀ X ∈ [C, D, E, G], cubePairs X.edges X.base = P := by
      intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl | rfl
      · exact hCP
      · exact hDP
      · exact hEP
      · exact hGP
    have hcoeff : ∀ X ∈ [C, D, E, G], X.coeff ≠ 0 := by
      intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl | rfl
      · exact hC
      · rw [hD]
        exact neg_ne_zero.mpr hC
      · exact hE
      · rw [hG]
        exact neg_ne_zero.mpr hE
    have hdetList : Detected (evalList [C, D, E, G]) U := by
      rwa [evalList_four]
    have hUP : PairCover P U :=
      Zpd.PaperM2.RepeatedMatching.pairCover_of_detected_evalList_of_common_matching
        hmatch hcoeff hdetList
    have hQmoved : (movedPair C e ∩ U).Nonempty := by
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
      exact partSum_externalFlipGrid_eq_zero C D E G
        ⟨⟨hCP, hDP, hEP, hGP⟩, hD, hG, heC, heE, hEpos, hEsucc⟩ hpos hsucc σ
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hQmoved
    · exact hUP p hp
  · intro hU
    exact detected_externalFlipGrid_of_pairCover C D E G hgrid hC hU (hsep hU)

/-- The moved pair is disjoint from every original label pair, so adjoining it
to the common matching again gives a pair matching. -/
lemma pairMatching_insert_movedPair {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) {P : Finset (Finset (Fin (2 * q)))}
    {e : Edge (2 * q)} (hgrid : ExternalFlipGrid C D E G P e) :
    PairMatching (insert (movedPair C e) P) := by
  rcases hgrid with ⟨⟨hCP, hDP, hEP, hGP⟩, hD, hG, heC, heE, hEpos, hEsucc⟩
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

/-- **Middle connectivity of a separated external-flip grid.**  No higher-
detection premise is needed: the exact detection theorem identifies one pair-
matching cover family, and canonical matching completion finishes the proof. -/
theorem middleConnected_externalFlipGrid {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) {P : Finset (Finset (Fin (2 * q)))}
    {e : Edge (2 * q)} (hgrid : ExternalFlipGrid C D E G P e)
    (hC : C.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hsep : ∀ U : Finset (Fin (2 * q)),
      PairCover (insert (movedPair C e) P) U → GridSeparated C E G U) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) := by
  apply Zpd.PaperM2.PartitionKernel.middleConnected_of_pairMatchingFamilyDetected
    (Ms := {insert (movedPair C e) P})
  · intro R hR
    rw [Finset.mem_singleton] at hR
    subst R
    exact pairMatching_insert_movedPair C D E G hgrid
  · intro U
    constructor
    · intro hdet
      refine ⟨insert (movedPair C e) P, Finset.mem_singleton_self _, ?_⟩
      exact (detected_externalFlipGrid_iff C D E G hgrid hC hE U (hsep U)).mp hdet
    · rintro ⟨R, hR, hcover⟩
      rw [Finset.mem_singleton] at hR
      subst R
      exact (detected_externalFlipGrid_iff C D E G hgrid hC hE U (hsep U)).mpr hcover

section MixedGridInstance

open Zpd.PaperM2.FourCubeMixedGridObstruction

/-- The P147 mixed-grid example is an external-flip grid after placing the two
`A` cubes first and the two `B` cubes second.  Negating one is the identity in
characteristic two, so both opposite-pair equations hold literally. -/
lemma mixed_externalFlipGrid :
    ExternalFlipGrid (q := 4) mixedC mixedE mixedD mixedG mixedCubePairs mixedGap := by
  have hneg : (-(1 : ZMod 2)) = 1 := of_decide_eq_true rfl
  have hflipA : mixedE = oppositeFlip mixedC mixedGap := by
    unfold mixedE mixedC mixedCube oppositeFlip
    rw [mixedBaseAFlip_eq_flip, hneg]
  have hflipB : mixedG = oppositeFlip mixedD mixedGap := by
    unfold mixedG mixedD mixedCube oppositeFlip
    rw [mixedBaseBFlip_eq_flip, hneg]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hflipA, hflipB, mixedGap_external, mixedGap_external,
    ?_, ?_⟩
  · exact cubePairs_mixedBaseA
  · exact cubePairs_mixedBaseAFlip
  · exact cubePairs_mixedBaseB
  · exact cubePairs_mixedBaseBFlip
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl

/-- The paired label `0` or `1` supplies the required separator on every cover
of the original matching.  The moved-pair part of the augmented cover is not
needed for these two competitors. -/
lemma mixed_gridSeparated {U : Finset (Fin 8)}
    (hU : PairCover (insert (movedPair mixedC mixedGap) mixedCubePairs) U) :
    GridSeparated (q := 4) mixedC mixedD mixedG U := by
  have hUP : PairCover mixedCubePairs U := by
    intro p hp
    exact hU p (Finset.mem_insert_of_mem hp)
  intro X hX
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl
  · obtain ⟨r, hr⟩ := hUP ({0, 1} : Finset (Fin 8)) (by
      unfold mixedCubePairs
      exact of_decide_eq_true rfl)
    have hrdata := Finset.mem_inter.mp hr
    have hrpair : r = 0 ∨ r = 1 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
    exact ⟨r, hrdata.2, baseA_not_mem_posImage_baseB hrpair⟩
  · obtain ⟨r, hr⟩ := hUP ({0, 1} : Finset (Fin 8)) (by
      unfold mixedCubePairs
      exact of_decide_eq_true rfl)
    have hrdata := Finset.mem_inter.mp hr
    have hrpair : r = 0 ∨ r = 1 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
    exact ⟨r, hrdata.2, baseA_not_mem_posImage_baseBFlip hrpair⟩

/-- The general grid theorem applies to the reordered P147 cubes while their
paired-label position-image disagreement remains an explicit conclusion. -/
theorem mixedGrid_externalFlip_middleConnected_with_paired_disagreement :
    MiddleConnected (eval mixedC + eval mixedE + eval mixedD + eval mixedG) 4 (4 + 1) ∧
      ∃ r : Fin 8, PairedAt mixedC.edges mixedC.base r ∧
        posImage (F := ZMod 2) mixedC.edges mixedC.base r ≠
          posImage (F := ZMod 2) mixedD.edges mixedD.base r := by
  refine ⟨?_, mixed_paired_disagreement⟩
  exact middleConnected_externalFlipGrid (q := 4) mixedC mixedE mixedD mixedG
    mixed_externalFlipGrid one_ne_zero one_ne_zero (fun U hU => mixed_gridSeparated hU)

/-- In the original P147 order, the same general theorem recovers connectivity
of `mixedSum`. -/
theorem middleConnected_mixedSum_of_externalFlipGrid : MiddleConnected mixedSum 4 (4 + 1) := by
  have hconn := mixedGrid_externalFlip_middleConnected_with_paired_disagreement.1
  have hsum : eval mixedC + eval mixedE + eval mixedD + eval mixedG =
      eval mixedC + eval mixedD + eval mixedE + eval mixedG := by abel
  rw [hsum] at hconn
  rw [mixedSum_eq_four]
  exact hconn

end MixedGridInstance

end Zpd.PaperM2.FourCubeExternalFlipGrid
