import Research.Zpd.PaperNullstellensatzM2FourCubeSharpResidual
import Research.Zpd.PaperNullstellensatzM2LongCubeRecursive

/-!
# A mixed paired/free four-cube obstruction at the sharp residual

The sharp P146 common-matching residual cannot be sharpened by asserting that
all position-image disagreements occur at unpaired labels.  Four explicit
coefficient-one depth-three cubes over `ZMod 2` have pairwise-distinct global
position images and no detected triple, but two of them disagree at the paired
label `0`.

The example is nevertheless completely benign for middle connectivity.  Its
detected sets are exactly the covers of the original three label pairs together
with the additional free-label pair `{6,7}`.  If neither free label is retained,
an external-edge flip pairs up equal block sums, which cancel in characteristic
two.  If one free label is retained, a joint-private block survives.  Thus the
example certifies a precise obstruction to a proposed strengthening, not a
counterexample to `HigherLongLowerDepthThreeMiddleConnected` or to the source
theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeMixedGridObstruction

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.FourCubePairImageResidual
open Zpd.PaperM2.FourCubeSharpResidual
open Zpd.PaperM2.LongCubeRecursive
open Zpd.PaperM2.RecursiveJointPrivacy
open Zpd.PaperM2.TwoCubeConnectivity

/-- First generating position edge. -/
def mixedEdge0 : Edge 8 :=
  ⟨⟨0, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- Second generating position edge. -/
def mixedEdge1 : Edge 8 :=
  ⟨⟨4, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- Third generating position edge. -/
def mixedEdge3 : Edge 8 :=
  ⟨⟨6, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- The three disjoint position edges used by every cube. -/
def mixedEdges : List (Edge 8) := [mixedEdge0, mixedEdge1, mixedEdge3]

/-- The generating edges form a disjoint-edge list. -/
lemma mixedEdges_disjoint : DisjointEdges mixedEdges := by
  unfold mixedEdges DisjointEdges
  constructor
  · constructor
    · constructor
      · trivial
      · intro f hf
        exact (List.not_mem_nil hf).elim
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst f
      unfold EdgeDisjoint mixedEdge1 mixedEdge3
      exact Or.inl (of_decide_eq_true rfl)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · unfold EdgeDisjoint mixedEdge0 mixedEdge1
      exact Or.inl (of_decide_eq_true rfl)
    · unfold EdgeDisjoint mixedEdge0 mixedEdge3
      exact Or.inl (of_decide_eq_true rfl)

/-- Base word of the first paired geometry, with free labels in their original
order. -/
def mixedBaseA : Equiv.Perm (Fin 8) where
  toFun := ![3, 2, 6, 7, 5, 4, 1, 0]
  invFun := ![7, 6, 1, 0, 5, 4, 2, 3]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- Base word of the second paired geometry, with free labels in their original
order. -/
def mixedBaseB : Equiv.Perm (Fin 8) where
  toFun := ![3, 2, 6, 7, 1, 0, 5, 4]
  invFun := ![5, 4, 1, 0, 7, 6, 2, 3]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- The first base after swapping its two free labels. -/
def mixedBaseAFlip : Equiv.Perm (Fin 8) where
  toFun := ![3, 2, 7, 6, 5, 4, 1, 0]
  invFun := ![7, 6, 1, 0, 5, 4, 3, 2]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- The second base after swapping its two free labels. -/
def mixedBaseBFlip : Equiv.Perm (Fin 8) where
  toFun := ![3, 2, 7, 6, 1, 0, 5, 4]
  invFun := ![5, 4, 1, 0, 7, 6, 3, 2]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- A coefficient-one depth-three cube on one of the four bases. -/
def mixedCube (base : Equiv.Perm (Fin 8)) : CubeTerm (ZMod 2) 8 3 :=
  { coeff := 1
    edges := mixedEdges
    base := base
    disjoint := mixedEdges_disjoint
    length_eq := rfl }

/-- The four cubes in the obstruction. -/
def mixedC : CubeTerm (ZMod 2) 8 3 := mixedCube mixedBaseA
def mixedD : CubeTerm (ZMod 2) 8 3 := mixedCube mixedBaseB
def mixedE : CubeTerm (ZMod 2) 8 3 := mixedCube mixedBaseAFlip
def mixedG : CubeTerm (ZMod 2) 8 3 := mixedCube mixedBaseBFlip

/-- The complete expansion and its three-term tail. -/
def mixedCubes : List (CubeTerm (ZMod 2) 8 3) := [mixedC, mixedD, mixedE, mixedG]
def mixedTail : List (CubeTerm (ZMod 2) 8 3) := [mixedD, mixedE, mixedG]

/-- The signed coefficient vector of the four-cube expansion. -/
noncomputable def mixedSum : Equiv.Perm (Fin 8) → ZMod 2 := evalList mixedCubes

/-- The common label matching of all four cubes. -/
def mixedCubePairs : Finset (Finset (Fin 8)) := {{0, 1}, {2, 3}, {4, 5}}

/-- Adding the free-label pair gives the exact detecting matching. -/
def mixedPairs : Finset (Finset (Fin 8)) := mixedCubePairs ∪ {{6, 7}}

/-- The first base has the prescribed label matching. -/
lemma cubePairs_mixedBaseA :
    cubePairs mixedEdges mixedBaseA = mixedCubePairs := by
  exact of_decide_eq_true rfl

/-- The second base has the prescribed label matching. -/
lemma cubePairs_mixedBaseB :
    cubePairs mixedEdges mixedBaseB = mixedCubePairs := by
  exact of_decide_eq_true rfl

/-- Flipping the first base's free labels preserves its matching. -/
lemma cubePairs_mixedBaseAFlip :
    cubePairs mixedEdges mixedBaseAFlip = mixedCubePairs := by
  exact of_decide_eq_true rfl

/-- Flipping the second base's free labels preserves its matching. -/
lemma cubePairs_mixedBaseBFlip :
    cubePairs mixedEdges mixedBaseBFlip = mixedCubePairs := by
  exact of_decide_eq_true rfl

/-- Every constituent has the common matching. -/
lemma mixedCubes_matching : ∀ X ∈ mixedCubes,
    cubePairs X.edges X.base = mixedCubePairs := by
  intro X hX
  simp only [mixedCubes, List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl | rfl
  · exact cubePairs_mixedBaseA
  · exact cubePairs_mixedBaseB
  · exact cubePairs_mixedBaseAFlip
  · exact cubePairs_mixedBaseBFlip

/-- Every constituent has nonzero coefficient. -/
lemma mixedCubes_coeff : ∀ X ∈ mixedCubes, X.coeff ≠ 0 := by
  intro X hX
  simp only [mixedCubes, List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl | rfl <;> exact one_ne_zero

/-- The original three pairs are pairwise disjoint. -/
lemma mixedCubePairs_pairMatching : PairMatching mixedCubePairs := by
  set_option maxRecDepth 100000 in
    unfold mixedCubePairs PairMatching
    exact of_decide_eq_true rfl

/-- The four pairs, including the free-label pair, are pairwise disjoint. -/
lemma mixedPairs_pairMatching : PairMatching mixedPairs := by
  set_option maxRecDepth 100000 in
    unfold mixedPairs mixedCubePairs PairMatching
    exact of_decide_eq_true rfl

/-- Evaluation of a coefficient-one grid cube is its unsigned cube vector. -/
lemma eval_mixedCube (base : Equiv.Perm (Fin 8)) :
    eval (mixedCube base) = cubeVec (F := ZMod 2) mixedEdges base := by
  unfold eval mixedCube
  rw [one_smul]

/-- The external position edge carrying the two free labels. -/
def mixedGap : Edge 8 :=
  ⟨⟨2, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- The free-label edge is disjoint from every generating edge. -/
lemma mixedGap_external : ∀ f ∈ mixedEdges, EdgeDisjoint mixedGap f := by
  intro f hf
  simp only [mixedEdges, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · unfold EdgeDisjoint mixedGap mixedEdge0
    exact Or.inr (of_decide_eq_true rfl)
  · unfold EdgeDisjoint mixedGap mixedEdge1
    exact Or.inl (of_decide_eq_true rfl)
  · unfold EdgeDisjoint mixedGap mixedEdge3
    exact Or.inl (of_decide_eq_true rfl)

/-- The first flipped base is right multiplication by the external edge. -/
lemma mixedBaseAFlip_eq_flip :
    mixedBaseAFlip = mixedBaseA * edgePerm mixedGap := by
  exact of_decide_eq_true rfl

/-- The second flipped base is right multiplication by the external edge. -/
lemma mixedBaseBFlip_eq_flip :
    mixedBaseBFlip = mixedBaseB * edgePerm mixedGap := by
  exact of_decide_eq_true rfl

/-- If both free labels are absent, external-edge invariance makes the two `A`
block sums equal and the two `B` block sums equal.  Each pair then cancels in
characteristic two. -/
lemma partSum_mixedSum_eq_zero_of_missing_free {U : Finset (Fin 8)}
    (h6 : (6 : Fin 8) ∉ U) (h7 : (7 : Fin 8) ∉ U)
    (σ : Equiv.Perm (Fin 8)) : partSum mixedSum U σ = 0 := by
  have hA : partSum (cubeVec (F := ZMod 2) mixedEdges mixedBaseAFlip) U σ =
      partSum (cubeVec (F := ZMod 2) mixedEdges mixedBaseA) U σ := by
    rw [mixedBaseAFlip_eq_flip]
    exact partSum_cubeVec_base_mul_externalEdge
      mixedEdges_disjoint mixedGap_external mixedBaseA h6 h7 σ
  have hB : partSum (cubeVec (F := ZMod 2) mixedEdges mixedBaseBFlip) U σ =
      partSum (cubeVec (F := ZMod 2) mixedEdges mixedBaseB) U σ := by
    rw [mixedBaseBFlip_eq_flip]
    exact partSum_cubeVec_base_mul_externalEdge
      mixedEdges_disjoint mixedGap_external mixedBaseB h6 h7 σ
  have hAA : partSum (cubeVec (F := ZMod 2) mixedEdges mixedBaseA) U σ +
      partSum (cubeVec (F := ZMod 2) mixedEdges mixedBaseA) U σ = 0 :=
    CharTwo.add_self_eq_zero _
  have hBB : partSum (cubeVec (F := ZMod 2) mixedEdges mixedBaseB) U σ +
      partSum (cubeVec (F := ZMod 2) mixedEdges mixedBaseB) U σ = 0 :=
    CharTwo.add_self_eq_zero _
  unfold mixedSum mixedCubes
  simp only [evalList_cons, evalList_nil, add_zero, mixedC, mixedD, mixedE, mixedG,
    eval_mixedCube, partSum_add]
  rw [hA, hB]
  calc
    _ = (partSum (cubeVec (F := ZMod 2) mixedEdges mixedBaseA) U σ +
          partSum (cubeVec (F := ZMod 2) mixedEdges mixedBaseA) U σ) +
        (partSum (cubeVec (F := ZMod 2) mixedEdges mixedBaseB) U σ +
          partSum (cubeVec (F := ZMod 2) mixedEdges mixedBaseB) U σ) := by abel
    _ = 0 := by rw [hAA, hBB, add_zero]

/-- A free label has a singleton position image.  A different base position in
another common-matching cube therefore excludes the first base position. -/
lemma base_not_mem_posImage_of_unpaired {m : ℕ} {l : List (Edge m)}
    {w₁ w₂ : Equiv.Perm (Fin m)} (_hl₁ : DisjointEdges l) (hl₂ : DisjointEdges l)
    (hP : cubePairs l w₁ = cubePairs l w₂) {r : Fin m}
    (hfree : ∀ e ∈ l, r ≠ w₁ e.pos ∧ r ≠ w₁ e.succ)
    (hne : w₁.symm r ≠ w₂.symm r) :
    (w₁.symm r).val ∉ posImage (F := ZMod 2) l w₂ r := by
  have hfree₂ := free_right_of_cubePairs_eq hP hfree
  rw [posImage_eq_of_unpaired hl₂ w₂ hfree₂]
  simp only [Finset.mem_singleton]
  intro hval
  exact hne (Fin.ext hval)

/-- Labels `6` and `7` are unpaired in the first base. -/
lemma mixedBaseA_free {r : Fin 8} (hr : r = 6 ∨ r = 7) :
    ∀ e ∈ mixedEdges, r ≠ mixedBaseA e.pos ∧ r ≠ mixedBaseA e.succ := by
  intro e he
  simp only [mixedEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;>
    exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- The same free labels are unpaired after the first free-label flip. -/
lemma mixedBaseAFlip_free {r : Fin 8} (hr : r = 6 ∨ r = 7) :
    ∀ e ∈ mixedEdges, r ≠ mixedBaseAFlip e.pos ∧ r ≠ mixedBaseAFlip e.succ :=
  free_right_of_cubePairs_eq
    (cubePairs_mixedBaseA.trans cubePairs_mixedBaseAFlip.symm) (mixedBaseA_free hr)

/-- The same free labels are unpaired in the second base. -/
lemma mixedBaseB_free {r : Fin 8} (hr : r = 6 ∨ r = 7) :
    ∀ e ∈ mixedEdges, r ≠ mixedBaseB e.pos ∧ r ≠ mixedBaseB e.succ :=
  free_right_of_cubePairs_eq
    (cubePairs_mixedBaseA.trans cubePairs_mixedBaseB.symm) (mixedBaseA_free hr)

/-- The same free labels are unpaired after the second free-label flip. -/
lemma mixedBaseBFlip_free {r : Fin 8} (hr : r = 6 ∨ r = 7) :
    ∀ e ∈ mixedEdges, r ≠ mixedBaseBFlip e.pos ∧ r ≠ mixedBaseBFlip e.succ :=
  free_right_of_cubePairs_eq
    (cubePairs_mixedBaseA.trans cubePairs_mixedBaseBFlip.symm) (mixedBaseA_free hr)

/-- The first free-label position separates `A` from its flipped version. -/
lemma baseA_not_mem_posImage_baseAFlip {r : Fin 8} (hr : r = 6 ∨ r = 7) :
    (mixedBaseA.symm r).val ∉
      posImage (F := ZMod 2) mixedEdges mixedBaseAFlip r := by
  apply base_not_mem_posImage_of_unpaired mixedEdges_disjoint mixedEdges_disjoint
    (cubePairs_mixedBaseA.trans cubePairs_mixedBaseAFlip.symm) (mixedBaseA_free hr)
  rcases hr with rfl | rfl <;> exact of_decide_eq_true rfl

/-- At either label of `{0,1}`, the second paired geometry uses the disjoint
position domino `{4,5}` instead of the first geometry's `{6,7}`. -/
lemma baseA_not_mem_posImage_baseB {r : Fin 8} (hr : r = 0 ∨ r = 1) :
    (mixedBaseA.symm r).val ∉ posImage (F := ZMod 2) mixedEdges mixedBaseB r := by
  have hrB : r = mixedBaseB mixedEdge1.pos ∨ r = mixedBaseB mixedEdge1.succ := by
    rcases hr with rfl | rfl
    · exact Or.inr (of_decide_eq_true rfl)
    · exact Or.inl (of_decide_eq_true rfl)
  rw [posImage_eq_of_paired mixedEdges_disjoint mixedBaseB
    (show mixedEdge1 ∈ mixedEdges from List.mem_cons_of_mem mixedEdge0 List.mem_cons_self)
    hrB]
  rcases hr with rfl | rfl <;> exact of_decide_eq_true rfl

/-- The same paired-domino separation applies to the flipped second base. -/
lemma baseA_not_mem_posImage_baseBFlip {r : Fin 8} (hr : r = 0 ∨ r = 1) :
    (mixedBaseA.symm r).val ∉
      posImage (F := ZMod 2) mixedEdges mixedBaseBFlip r := by
  have hrB : r = mixedBaseBFlip mixedEdge1.pos ∨ r = mixedBaseBFlip mixedEdge1.succ := by
    rcases hr with rfl | rfl
    · exact Or.inr (of_decide_eq_true rfl)
    · exact Or.inl (of_decide_eq_true rfl)
  rw [posImage_eq_of_paired mixedEdges_disjoint mixedBaseBFlip
    (show mixedEdge1 ∈ mixedEdges from List.mem_cons_of_mem mixedEdge0 List.mem_cons_self)
    hrB]
  rcases hr with rfl | rfl <;> exact of_decide_eq_true rfl

/-- Every cover of all four pairs detects the expansion.  The retained
`{0,1}` label separates the changed paired geometry, while the retained free
label separates the same-geometry flip. -/
theorem detected_mixedSum_of_pairCover {U : Finset (Fin 8)}
    (hU : PairCover mixedPairs U) : Detected mixedSum U := by
  have hUP : PairCover mixedCubePairs U := by
    intro p hp
    exact hU p (Finset.mem_union_left _ hp)
  have hUfree : (({6, 7} : Finset (Fin 8)) ∩ U).Nonempty := by
    apply hU ({6, 7} : Finset (Fin 8))
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hcover : EdgeCover mixedEdges mixedBaseA U := by
    apply Zpd.PaperM2.TwoCubeCancellation.edgeCover_of_pairCover_cubePairs
    rw [cubePairs_mixedBaseA]
    exact hUP
  have hbase : cubeVec (F := ZMod 2) mixedEdges mixedBaseA mixedBaseA ≠ 0 := by
    rw [cubeVec_base mixedEdges mixedEdges_disjoint mixedBaseA]
    exact one_ne_zero
  change Detected (eval mixedC + evalList mixedTail) U
  apply Zpd.PaperM2.JointPositionCancellation.detected_eval_add_evalList_of_jointPrivate
    mixedC mixedTail one_ne_zero hcover hbase
  apply jointPositionPrivate_of_posImage_incompatible U.toList
  · intro r hr
    exact Finset.mem_toList.mp hr
  · intro X hX
    simp only [mixedTail, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · obtain ⟨r, hr⟩ := hUP ({0, 1} : Finset (Fin 8)) (by
        unfold mixedCubePairs
        exact of_decide_eq_true rfl)
      have hrdata := Finset.mem_inter.mp hr
      have hrpair : r = 0 ∨ r = 1 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
      exact ⟨r, Finset.mem_toList.mpr hrdata.2, baseA_not_mem_posImage_baseB hrpair⟩
    · obtain ⟨r, hr⟩ := hUfree
      have hrdata := Finset.mem_inter.mp hr
      have hrpair : r = 6 ∨ r = 7 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
      exact ⟨r, Finset.mem_toList.mpr hrdata.2, baseA_not_mem_posImage_baseAFlip hrpair⟩
    · obtain ⟨r, hr⟩ := hUP ({0, 1} : Finset (Fin 8)) (by
        unfold mixedCubePairs
        exact of_decide_eq_true rfl)
      have hrdata := Finset.mem_inter.mp hr
      have hrpair : r = 0 ∨ r = 1 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
      exact ⟨r, Finset.mem_toList.mpr hrdata.2,
        baseA_not_mem_posImage_baseBFlip hrpair⟩

/-- Detection forces a cover of all four pairs.  Common-matching detection
forces the first three, and the external-edge cancellation forces one of the
free labels to be retained. -/
theorem pairCover_mixedPairs_of_detected {U : Finset (Fin 8)}
    (hdet : Detected mixedSum U) : PairCover mixedPairs U := by
  have hP0 : PairCover mixedCubePairs U := by
    apply Zpd.PaperM2.RepeatedMatching.pairCover_of_detected_evalList_of_common_matching
      mixedCubes_matching mixedCubes_coeff
    exact hdet
  have hfree : (({6, 7} : Finset (Fin 8)) ∩ U).Nonempty := by
    by_contra hno
    have h6 : (6 : Fin 8) ∉ U := by
      intro h6
      apply hno
      exact ⟨6, Finset.mem_inter.mpr ⟨by exact of_decide_eq_true rfl, h6⟩⟩
    have h7 : (7 : Fin 8) ∉ U := by
      intro h7
      apply hno
      exact ⟨7, Finset.mem_inter.mpr ⟨by exact of_decide_eq_true rfl, h7⟩⟩
    obtain ⟨σ, hσ⟩ := hdet
    exact hσ (partSum_mixedSum_eq_zero_of_missing_free h6 h7 σ)
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact hP0 p hp
  · rw [Finset.mem_singleton] at hp
    subst p
    exact hfree

/-- Exact detection characterization of the mixed four-cube expansion. -/
theorem detected_mixedSum_iff (U : Finset (Fin 8)) :
    Detected mixedSum U ↔ PairCover mixedPairs U :=
  ⟨pairCover_mixedPairs_of_detected, detected_mixedSum_of_pairCover⟩

/-- Detection is the one-family matching predicate for `mixedPairs`. -/
lemma mixed_matchingFamilyDetected : MatchingFamilyDetected mixedSum {mixedPairs} := by
  intro U
  constructor
  · intro hdet
    exact ⟨mixedPairs, Finset.mem_singleton_self _, (detected_mixedSum_iff U).mp hdet⟩
  · rintro ⟨P, hP, hcover⟩
    rw [Finset.mem_singleton] at hP
    subst P
    exact (detected_mixedSum_iff U).mpr hcover

/-- Every detected set has at least four labels. -/
lemma four_le_card_of_detected_mixedSum {U : Finset (Fin 8)}
    (hdet : Detected mixedSum U) : 4 ≤ U.card := by
  obtain ⟨T, hTU, hTcard, _hTcover⟩ :=
    Zpd.PaperM2.CubeSurvival.exists_pairCover_subset_card mixedPairs_pairMatching
      ((detected_mixedSum_iff U).mp hdet)
  have hPcard : mixedPairs.card = 4 := by
    unfold mixedPairs mixedCubePairs
    exact of_decide_eq_true rfl
  calc
    4 = T.card := by rw [hTcard, hPcard]
    _ ≤ U.card := Finset.card_le_card hTU

/-- The mixed expansion has no detected set of cardinality at most three. -/
lemma mixed_higherDetected : ∀ U : Finset (Fin 8), Detected mixedSum U → 3 < U.card := by
  intro U hdet
  have h4 := four_le_card_of_detected_mixedSum hdet
  have h34 : 3 < 4 := of_decide_eq_true rfl
  exact Nat.lt_of_lt_of_le h34 h4

/-- The exact detecting matching makes the detected middle graph connected. -/
theorem middleConnected_mixedSum : MiddleConnected mixedSum 4 (4 + 1) := by
  apply Zpd.PaperM2.PartitionKernel.middleConnected_of_pairMatchingFamilyDetected
    (q := 4) (Ms := {mixedPairs})
  · intro P hP
    rw [Finset.mem_singleton] at hP
    subst P
    exact mixedPairs_pairMatching
  · exact mixed_matchingFamilyDetected

/-- Position image of label `0` in the first paired geometry. -/
lemma posImage_baseA_zero :
    posImage (F := ZMod 2) mixedEdges mixedBaseA 0 = {6, 7} := by
  apply posImage_eq_of_paired mixedEdges_disjoint mixedBaseA
    (show mixedEdge3 ∈ mixedEdges from List.mem_cons_of_mem mixedEdge0
      (List.mem_cons_of_mem mixedEdge1 List.mem_cons_self))
  exact Or.inr (of_decide_eq_true rfl)

/-- Position image of label `0` after the first free-label flip. -/
lemma posImage_baseAFlip_zero :
    posImage (F := ZMod 2) mixedEdges mixedBaseAFlip 0 = {6, 7} := by
  apply posImage_eq_of_paired mixedEdges_disjoint mixedBaseAFlip
    (show mixedEdge3 ∈ mixedEdges from List.mem_cons_of_mem mixedEdge0
      (List.mem_cons_of_mem mixedEdge1 List.mem_cons_self))
  exact Or.inr (of_decide_eq_true rfl)

/-- Position image of label `0` in the second paired geometry. -/
lemma posImage_baseB_zero :
    posImage (F := ZMod 2) mixedEdges mixedBaseB 0 = {4, 5} := by
  apply posImage_eq_of_paired mixedEdges_disjoint mixedBaseB
    (show mixedEdge1 ∈ mixedEdges from List.mem_cons_of_mem mixedEdge0 List.mem_cons_self)
  exact Or.inr (of_decide_eq_true rfl)

/-- Position image of label `0` after the second free-label flip. -/
lemma posImage_baseBFlip_zero :
    posImage (F := ZMod 2) mixedEdges mixedBaseBFlip 0 = {4, 5} := by
  apply posImage_eq_of_paired mixedEdges_disjoint mixedBaseBFlip
    (show mixedEdge1 ∈ mixedEdges from List.mem_cons_of_mem mixedEdge0 List.mem_cons_self)
  exact Or.inr (of_decide_eq_true rfl)

/-- The first base leaves free label `6` in position `2`. -/
lemma posImage_baseA_six :
    posImage (F := ZMod 2) mixedEdges mixedBaseA 6 = {2} := by
  rw [posImage_eq_of_unpaired mixedEdges_disjoint mixedBaseA (mixedBaseA_free (Or.inl rfl))]
  exact of_decide_eq_true rfl

/-- The first flip moves free label `6` to position `3`. -/
lemma posImage_baseAFlip_six :
    posImage (F := ZMod 2) mixedEdges mixedBaseAFlip 6 = {3} := by
  rw [posImage_eq_of_unpaired mixedEdges_disjoint mixedBaseAFlip
    (mixedBaseAFlip_free (Or.inl rfl))]
  exact of_decide_eq_true rfl

/-- The second base also leaves free label `6` in position `2`. -/
lemma posImage_baseB_six :
    posImage (F := ZMod 2) mixedEdges mixedBaseB 6 = {2} := by
  rw [posImage_eq_of_unpaired mixedEdges_disjoint mixedBaseB (mixedBaseB_free (Or.inl rfl))]
  exact of_decide_eq_true rfl

/-- The second flip moves free label `6` to position `3`. -/
lemma posImage_baseBFlip_six :
    posImage (F := ZMod 2) mixedEdges mixedBaseBFlip 6 = {3} := by
  rw [posImage_eq_of_unpaired mixedEdges_disjoint mixedBaseBFlip
    (mixedBaseBFlip_free (Or.inl rfl))]
  exact of_decide_eq_true rfl

/-- All six pairs of cubes have different global position-image geometries.
Four differences use the paired label `0`; the two same-paired-geometry pairs
use the moved free label `6`. -/
lemma mixed_pairwiseDistinctPosImage :
    PairwiseDistinctPosImage mixedC mixedD mixedE mixedG := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := h 0
    change posImage (F := ZMod 2) mixedEdges mixedBaseA 0 =
      posImage (F := ZMod 2) mixedEdges mixedBaseB 0 at h0
    rw [posImage_baseA_zero, posImage_baseB_zero] at h0
    exact (of_decide_eq_false rfl) h0
  · intro h
    have h6 := h 6
    change posImage (F := ZMod 2) mixedEdges mixedBaseA 6 =
      posImage (F := ZMod 2) mixedEdges mixedBaseAFlip 6 at h6
    rw [posImage_baseA_six, posImage_baseAFlip_six] at h6
    exact (of_decide_eq_false rfl) h6
  · intro h
    have h0 := h 0
    change posImage (F := ZMod 2) mixedEdges mixedBaseA 0 =
      posImage (F := ZMod 2) mixedEdges mixedBaseBFlip 0 at h0
    rw [posImage_baseA_zero, posImage_baseBFlip_zero] at h0
    exact (of_decide_eq_false rfl) h0
  · intro h
    have h0 := h 0
    change posImage (F := ZMod 2) mixedEdges mixedBaseB 0 =
      posImage (F := ZMod 2) mixedEdges mixedBaseAFlip 0 at h0
    rw [posImage_baseB_zero, posImage_baseAFlip_zero] at h0
    exact (of_decide_eq_false rfl) h0
  · intro h
    have h6 := h 6
    change posImage (F := ZMod 2) mixedEdges mixedBaseB 6 =
      posImage (F := ZMod 2) mixedEdges mixedBaseBFlip 6 at h6
    rw [posImage_baseB_six, posImage_baseBFlip_six] at h6
    exact (of_decide_eq_false rfl) h6
  · intro h
    have h0 := h 0
    change posImage (F := ZMod 2) mixedEdges mixedBaseAFlip 0 =
      posImage (F := ZMod 2) mixedEdges mixedBaseBFlip 0 at h0
    rw [posImage_baseAFlip_zero, posImage_baseBFlip_zero] at h0
    exact (of_decide_eq_false rfl) h0

/-- The disagreement between the first two cubes is not confined to free
labels: label `0` is paired and has different position images. -/
lemma mixed_paired_disagreement :
    ∃ r : Fin 8, PairedAt mixedC.edges mixedC.base r ∧
      posImage (F := ZMod 2) mixedC.edges mixedC.base r ≠
        posImage (F := ZMod 2) mixedD.edges mixedD.base r := by
  refine ⟨0, ⟨mixedEdge3, ?_, ?_⟩, ?_⟩
  · exact of_decide_eq_true rfl
  · exact Or.inr (of_decide_eq_true rfl)
  · change posImage (F := ZMod 2) mixedEdges mixedBaseA 0 ≠
      posImage (F := ZMod 2) mixedEdges mixedBaseB 0
    rw [posImage_baseA_zero, posImage_baseB_zero]
    exact of_decide_eq_true rfl

/-- The four cubes explicitly share one label matching. -/
lemma mixed_commonMatching :
    cubePairs mixedC.edges mixedC.base = cubePairs mixedD.edges mixedD.base ∧
      cubePairs mixedC.edges mixedC.base = cubePairs mixedE.edges mixedE.base ∧
      cubePairs mixedC.edges mixedC.base = cubePairs mixedG.edges mixedG.base := by
  exact ⟨cubePairs_mixedBaseA.trans cubePairs_mixedBaseB.symm,
    cubePairs_mixedBaseA.trans cubePairs_mixedBaseAFlip.symm,
    cubePairs_mixedBaseA.trans cubePairs_mixedBaseBFlip.symm⟩

/-- The explicit cubes realize the actual sharp P146 residual. -/
lemma mixed_sharpResidual : FourCubeSharpResidual (q := 4) mixedC mixedD mixedE mixedG := by
  refine ⟨Or.inl ⟨mixed_commonMatching,
    noTripleCommonPosImage_of_pairwiseDistinctPosImage (q := 4) mixedC mixedD mixedE mixedG
      mixed_pairwiseDistinctPosImage⟩, fun _ => mixed_pairwiseDistinctPosImage⟩

/-- The expansion written in the left-associated form used by the sharp
residual theorem. -/
lemma mixedSum_eq_four :
    mixedSum = eval mixedC + eval mixedD + eval mixedE + eval mixedG := by
  unfold mixedSum mixedCubes
  simp only [evalList_cons, evalList_nil, add_zero]
  abel

/-- **Certified sharp-gap obstruction.**  A higher-detected, middle-connected
instance of `FourCubeSharpResidual` can still have a paired-label position-
image disagreement.  Hence higher detection and pairwise-distinct global
images do not reduce the common-matching residual to free-label moves. -/
theorem mixedGrid_sharpResidual_with_paired_disagreement :
    (cubePairs mixedC.edges mixedC.base = cubePairs mixedD.edges mixedD.base ∧
      cubePairs mixedC.edges mixedC.base = cubePairs mixedE.edges mixedE.base ∧
      cubePairs mixedC.edges mixedC.base = cubePairs mixedG.edges mixedG.base) ∧
    FourCubeSharpResidual (q := 4) mixedC mixedD mixedE mixedG ∧
      (∀ T : Finset (Fin 8),
        Detected (eval mixedC + eval mixedD + eval mixedE + eval mixedG) T →
          3 < T.card) ∧
      MiddleConnected (eval mixedC + eval mixedD + eval mixedE + eval mixedG) 4 (4 + 1) ∧
      ∃ r : Fin 8, PairedAt mixedC.edges mixedC.base r ∧
        posImage (F := ZMod 2) mixedC.edges mixedC.base r ≠
          posImage (F := ZMod 2) mixedD.edges mixedD.base r := by
  refine ⟨mixed_commonMatching, mixed_sharpResidual, ?_, ?_, mixed_paired_disagreement⟩
  · intro T hdet
    apply mixed_higherDetected T
    rwa [← mixedSum_eq_four] at hdet
  · rw [← mixedSum_eq_four]
    exact middleConnected_mixedSum

end Zpd.PaperM2.FourCubeMixedGridObstruction
