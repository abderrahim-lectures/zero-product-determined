import Research.Zpd.PaperNullstellensatzM2FourCubeEdgeOrderNormalization
import Research.Zpd.PaperNullstellensatzM2TerminalMovedLastPivot

/-!
# P154: a cross-couple obstruction in the sharp four-cube residual

Two oriented, terminal-moved couples with opposite signed coefficients cancel
on every minimum transversal of their common matching. This gives higher
detection of their four-cube sum without imposing any relation between the
paired position images of the two couples.

We realize this mechanism explicitly at `q = 5` over every field. The example
is a genuine higher-detected `FourCubeSharpResidual`, has four nonzero
coefficients, and has two terminal-moved cancelling couples. Nevertheless no
cross-couple pair has equal paired position images. In particular, the
original four cubes do not have a common-anchor oriented paired-base geometry,
and hence do not satisfy `TerminalMovedFourGeometry` in the displayed order.

This is only an obstruction to deriving common-anchor orientation (or terminal
moved geometry) from sharpness and higher detection. It is not a global
`PartitionProp` model, not a counterexample to middle connectivity, and not a
counterexample to the source theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeCrossCoupleObstruction

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.RepeatedMatching
open Zpd.PaperM2.FourCubeGeometry
open Zpd.PaperM2.FourCubePairImageResidual
open Zpd.PaperM2.FourCubeSharpResidual
open Zpd.PaperM2.FourCubePairedGeometryAlternative
open Zpd.PaperM2.FourCubeFlipClassification
open Zpd.PaperM2.FourCubeTwoPairCoefficient
open Zpd.PaperM2.OrientedFreeMoveResidual
open Zpd.PaperM2.TerminalFreeResidual
open Zpd.PaperM2.TerminalMovedPivot

universe u
variable {F : Type u} [Field F]

/-- Left-composing both base words by one permutation preserves terminal moved
support. Only equality and inequality of values at positions is involved. -/
lemma terminalMovedSupport_comp_left {m : ℕ}
    (ρ w v : Equiv.Perm (Fin m)) (h : TerminalMovedSupport w v) :
    TerminalMovedSupport (ρ * w) (ρ * v) := by
  intro i j hi hj
  apply h i j
  · intro heq
    apply hi
    exact congrArg ρ heq
  · exact ρ.injective hj

/-- On a paired-only retained set, an oriented terminal-moved couple with
opposite coefficients has zero signed block sum. The retained labels are
fixed, so the two unsigned block sums are literally equal. -/
theorem partSum_pair_eq_zero_of_terminalMovedCancellingCouple
    {m t : ℕ} (C D : CubeTerm F m t)
    (hCD : OrientedPairedBase C D)
    (hterm : TerminalMovedSupport C.base D.base)
    (hcoeff : D.coeff = -C.coeff)
    {T : Finset (Fin m)} (hT : PairedOnly C.edges C.base T)
    (σ : Equiv.Perm (Fin m)) :
    partSum (eval C + eval D) T σ = 0 := by
  have hfixed : FixedLabels C.base D.base T :=
    fixedLabels_of_pairedOnly C.base D.base hCD.2 hT
  have hpart := partSum_eq_of_orientedPairedBase_of_terminalMovedSupport
    (F := F) C.disjoint C.base D.base hCD.2 hterm hfixed σ
  have hpart' : partSum (cubeVec (F := F) C.edges C.base) T σ =
      partSum (cubeVec (F := F) D.edges D.base) T σ := by
    rw [← hCD.1]
    exact hpart
  simp only [partSum_add, eval, partSum_smul]
  rw [← hpart', hcoeff]
  ring

/-- **Higher detection from two independently cancelling couples.** All four
cubes have one common label matching. Each displayed couple is oriented and
terminal moved, and its two coefficients are opposite. No paired-position or
orientation relation between the two couples is assumed. -/
theorem higherDetected_of_twoTerminalMovedCancellingCouples
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hcommon : cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base)
    (hCD : OrientedPairedBase C D) (hEG : OrientedPairedBase E G)
    (htermCD : TerminalMovedSupport C.base D.base)
    (htermEG : TerminalMovedSupport E.base G.base)
    (hcoeffD : D.coeff = -C.coeff) (hcoeffG : G.coeff = -E.coeff)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0)
    (hE : E.coeff ≠ 0) (hG : G.coeff ≠ 0) :
    ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card := by
  have hmatch : ∀ X ∈ [C, D, E, G], cubePairs X.edges X.base =
      cubePairs C.edges C.base := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · rfl
    · exact hcommon.1.symm
    · exact hcommon.2.1.symm
    · exact hcommon.2.2.symm
  have hcoeff : ∀ X ∈ [C, D, E, G], X.coeff ≠ 0 := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact hC
    · exact hD
    · exact hE
    · exact hG
  intro T hdet
  have hcover : PairCover (cubePairs C.edges C.base) T := by
    apply pairCover_of_detected_evalList_of_common_matching hmatch hcoeff
    simpa only [evalList_cons, evalList_nil, add_zero, add_assoc] using hdet
  by_contra hnot
  have hle : T.card ≤ 3 := Nat.le_of_not_gt hnot
  obtain ⟨S, hST, hScard, _hScover⟩ :=
    Zpd.PaperM2.CubeSurvival.exists_pairCover_subset_card
      (pairMatching_cubePairs C.disjoint C.base) hcover
  have hPcard : (cubePairs C.edges C.base).card = 3 := card_cubePairs_three C
  have hScardLe : S.card ≤ T.card := Finset.card_le_card hST
  have hthreeLe : 3 ≤ T.card := by
    rw [← hPcard, ← hScard]
    exact hScardLe
  have hTthree : T.card = 3 := Nat.le_antisymm hle hthreeLe
  have hTcardC : T.card = (cubePairs C.edges C.base).card :=
    hTthree.trans hPcard.symm
  have hTpairedC : PairedOnly C.edges C.base T :=
    pairedOnly_of_minimum_cover C hTcardC hcover
  have hcoverE : PairCover (cubePairs E.edges E.base) T := by
    rw [← hcommon.2.1]
    exact hcover
  have hTcardE : T.card = (cubePairs E.edges E.base).card :=
    hTthree.trans (card_cubePairs_three E).symm
  have hTpairedE : PairedOnly E.edges E.base T :=
    pairedOnly_of_minimum_cover E hTcardE hcoverE
  obtain ⟨σ, hσ⟩ := hdet
  have hzeroCD : partSum (eval C + eval D) T σ = 0 :=
    partSum_pair_eq_zero_of_terminalMovedCancellingCouple
      C D hCD htermCD hcoeffD hTpairedC σ
  have hzeroEG : partSum (eval E + eval G) T σ = 0 :=
    partSum_pair_eq_zero_of_terminalMovedCancellingCouple
      E G hEG htermEG hcoeffG hTpairedE σ
  apply hσ
  rw [show eval C + eval D + eval E + eval G =
    (eval C + eval D) + (eval E + eval G) by abel,
    partSum_add, hzeroCD, hzeroEG, add_zero]

/-- Common matching and pairwise-distinct global position images are already
the common-matching branch of the sharp residual. -/
theorem sharpResidual_of_commonMatching_of_pairwiseDistinctPosImage
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hcommon : cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base)
    (hdistinct : PairwiseDistinctPosImage C D E G) :
    FourCubeSharpResidual C D E G := by
  exact ⟨Or.inl ⟨hcommon, noTripleCommonPosImage_of_pairwiseDistinctPosImage
    C D E G hdistinct⟩, fun _ => hdistinct⟩

/-- A discrepancy at one paired label refutes equality of paired position
images. -/
lemma not_samePairedPosImage_of_paired_posImage_ne
    {m t : ℕ} {C D : CubeTerm F m t} {r : Fin m}
    (hr : PairedAt C.edges C.base r)
    (hne : posImage (F := F) C.edges C.base r ≠
      posImage (F := F) D.edges D.base r) :
    ¬ SamePairedPosImage C D := by
  intro h
  exact hne (h r hr)

/-- In particular, a paired-position discrepancy refutes equality of the whole
global position-image functions. -/
lemma not_forall_posImage_eq_of_not_samePairedPosImage
    {m t : ℕ} {C D : CubeTerm F m t}
    (h : ¬ SamePairedPosImage C D) :
    ¬ ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r := by
  intro himage
  apply h
  intro r _hr
  exact himage r

/-! ## The explicit two-couple model at `q = 5` -/

/-- Swap the first two label pairs while fixing every other label. -/
def crossCoupleLabelSwap : Equiv.Perm (Fin 10) :=
  Equiv.swap 0 2 * Equiv.swap 1 3

/-- A depth-three cube on the terminal-pivot edges, with arbitrary field and
coefficient. -/
def crossCoupleCube (F : Type u) [Field F] (coeff : F)
    (base : Equiv.Perm (Fin 10)) : CubeTerm F 10 3 :=
  { coeff := coeff
    edges := terminalPivotEdges
    base := base
    disjoint := terminalPivotEdges_disjoint
    length_eq := rfl }

/-- First cube of the first couple. -/
def obstructionC (F : Type u) [Field F] : CubeTerm F 10 3 :=
  crossCoupleCube F 1 terminalPivotBase0

/-- Mate of `obstructionC`; only terminal free positions move. -/
def obstructionD (F : Type u) [Field F] : CubeTerm F 10 3 :=
  crossCoupleCube F (-1) terminalPivotBase1

/-- First cube of the second couple; the first two label pairs are exchanged. -/
def obstructionE (F : Type u) [Field F] : CubeTerm F 10 3 :=
  crossCoupleCube F 1 (crossCoupleLabelSwap * terminalPivotBase0)

/-- Mate of `obstructionE`, with the same exchanged paired geometry. -/
def obstructionG (F : Type u) [Field F] : CubeTerm F 10 3 :=
  crossCoupleCube F (-1) (crossCoupleLabelSwap * terminalPivotBase1)

/-- The first couple is literally oriented. -/
lemma obstruction_orientedCD (F : Type u) [Field F] :
    OrientedPairedBase (obstructionC F) (obstructionD F) := by
  refine ⟨rfl, ?_⟩
  intro e he
  exact terminalPivot_oriented01.2 e he

/-- The second couple is literally oriented, with both bases left-composed by
the same label-pair exchange. -/
lemma obstruction_orientedEG (F : Type u) [Field F] :
    OrientedPairedBase (obstructionE F) (obstructionG F) := by
  refine ⟨rfl, ?_⟩
  intro e he
  have h := terminalPivot_oriented01.2 e he
  exact ⟨congrArg crossCoupleLabelSwap h.1, congrArg crossCoupleLabelSwap h.2⟩

/-- Both couples have terminal moved support. -/
lemma obstruction_terminalMoved (F : Type u) [Field F] :
    TerminalMovedSupport (obstructionC F).base (obstructionD F).base ∧
      TerminalMovedSupport (obstructionE F).base (obstructionG F).base := by
  exact ⟨terminalPivot_moved01,
    terminalMovedSupport_comp_left crossCoupleLabelSwap
      terminalPivotBase0 terminalPivotBase1 terminalPivot_moved01⟩

/-- All four cubes have the same three label pairs. -/
lemma obstruction_commonMatching (F : Type u) [Field F] :
    cubePairs (obstructionC F).edges (obstructionC F).base =
      cubePairs (obstructionD F).edges (obstructionD F).base ∧
    cubePairs (obstructionC F).edges (obstructionC F).base =
      cubePairs (obstructionE F).edges (obstructionE F).base ∧
    cubePairs (obstructionC F).edges (obstructionC F).base =
      cubePairs (obstructionG F).edges (obstructionG F).base := by
  refine ⟨terminalPivotCommonMatching.1, ?_, ?_⟩ <;>
    exact of_decide_eq_true rfl

/-- Label `0` occupies the first edge in the first couple. -/
lemma obstruction_paired_zero_C (F : Type u) [Field F] :
    PairedAt (obstructionC F).edges (obstructionC F).base 0 := by
  exact ⟨edgeOfIdx (m := 10) 0, of_decide_eq_true rfl,
    Or.inl (of_decide_eq_true rfl)⟩

/-- Label `0` also occupies the first edge in the mate of the first couple. -/
lemma obstruction_paired_zero_D (F : Type u) [Field F] :
    PairedAt (obstructionD F).edges (obstructionD F).base 0 := by
  exact ⟨edgeOfIdx (m := 10) 0, of_decide_eq_true rfl,
    Or.inl (of_decide_eq_true rfl)⟩

/-- The paired position image of label `0` in the first cube is `{0,1}`. -/
lemma obstruction_posImage_zero_C (F : Type u) [Field F] :
    posImage (F := F) (obstructionC F).edges (obstructionC F).base 0 =
      {0, 1} := by
  apply posImage_eq_of_paired (obstructionC F).disjoint (obstructionC F).base
    (e := edgeOfIdx (m := 10) 0) (of_decide_eq_true rfl)
  exact Or.inl (of_decide_eq_true rfl)

/-- The same paired position image in the first mate is `{0,1}`. -/
lemma obstruction_posImage_zero_D (F : Type u) [Field F] :
    posImage (F := F) (obstructionD F).edges (obstructionD F).base 0 =
      {0, 1} := by
  apply posImage_eq_of_paired (obstructionD F).disjoint (obstructionD F).base
    (e := edgeOfIdx (m := 10) 0) (of_decide_eq_true rfl)
  exact Or.inl (of_decide_eq_true rfl)

/-- After exchanging the first two label pairs, label `0` has image `{2,3}`. -/
lemma obstruction_posImage_zero_E (F : Type u) [Field F] :
    posImage (F := F) (obstructionE F).edges (obstructionE F).base 0 =
      {2, 3} := by
  apply posImage_eq_of_paired (obstructionE F).disjoint (obstructionE F).base
    (e := edgeOfIdx (m := 10) 2) (of_decide_eq_true rfl)
  exact Or.inl (of_decide_eq_true rfl)

/-- The second mate has the same exchanged image `{2,3}` for label `0`. -/
lemma obstruction_posImage_zero_G (F : Type u) [Field F] :
    posImage (F := F) (obstructionG F).edges (obstructionG F).base 0 =
      {2, 3} := by
  apply posImage_eq_of_paired (obstructionG F).disjoint (obstructionG F).base
    (e := edgeOfIdx (m := 10) 2) (of_decide_eq_true rfl)
  exact Or.inl (of_decide_eq_true rfl)

/-- Every cross-couple pair has a genuine paired-position discrepancy at label
`0`. Thus the obstruction is not removable by edge reordering or edge flips. -/
lemma obstruction_not_samePairedPosImage_cross (F : Type u) [Field F] :
    ¬ SamePairedPosImage (obstructionC F) (obstructionE F) ∧
    ¬ SamePairedPosImage (obstructionC F) (obstructionG F) ∧
    ¬ SamePairedPosImage (obstructionD F) (obstructionE F) ∧
    ¬ SamePairedPosImage (obstructionD F) (obstructionG F) := by
  have hne : ({0, 1} : Finset ℕ) ≠ {2, 3} := of_decide_eq_false rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply not_samePairedPosImage_of_paired_posImage_ne
      (obstruction_paired_zero_C F)
    rw [obstruction_posImage_zero_C, obstruction_posImage_zero_E]
    exact hne
  · apply not_samePairedPosImage_of_paired_posImage_ne
      (obstruction_paired_zero_C F)
    rw [obstruction_posImage_zero_C, obstruction_posImage_zero_G]
    exact hne
  · apply not_samePairedPosImage_of_paired_posImage_ne
      (obstruction_paired_zero_D F)
    rw [obstruction_posImage_zero_D, obstruction_posImage_zero_E]
    exact hne
  · apply not_samePairedPosImage_of_paired_posImage_ne
      (obstruction_paired_zero_D F)
    rw [obstruction_posImage_zero_D, obstruction_posImage_zero_G]
    exact hne

/-- All six global position-image geometries differ. Within each couple the
terminal free position moves; across couples the paired image of `0` differs. -/
lemma obstruction_pairwiseDistinctPosImage (F : Type u) [Field F] :
    PairwiseDistinctPosImage (obstructionC F) (obstructionD F)
      (obstructionE F) (obstructionG F) := by
  have hCDbase : (obstructionC F).base ≠ (obstructionD F).base := by
    apply base_ne_of_apply_ne (i := 8)
    exact of_decide_eq_true rfl
  have hEGbase : (obstructionE F).base ≠ (obstructionG F).base := by
    apply base_ne_of_apply_ne (i := 8)
    exact of_decide_eq_true rfl
  obtain ⟨hCE, hCG, hDE, hDG⟩ := obstruction_not_samePairedPosImage_cross F
  exact ⟨not_forall_posImage_eq_of_orientedPairedBase_of_base_ne
      (obstruction_orientedCD F) hCDbase,
    not_forall_posImage_eq_of_not_samePairedPosImage hCE,
    not_forall_posImage_eq_of_not_samePairedPosImage hCG,
    not_forall_posImage_eq_of_not_samePairedPosImage hDE,
    not_forall_posImage_eq_of_not_samePairedPosImage hDG,
    not_forall_posImage_eq_of_orientedPairedBase_of_base_ne
      (obstruction_orientedEG F) hEGbase⟩

/-- The example is already in P153's normalized two-couple class: both
classified free mates are oriented and each couple has an actual unpaired
move. Thus the cross-couple obstruction persists after edge-order and flip
normalization. -/
lemma obstruction_postNormalizedCouples (F : Type u) [Field F] :
    ClassifiedPairedFreeMate (obstructionC F) (obstructionD F) ∧
    ClassifiedPairedFreeMate (obstructionE F) (obstructionG F) ∧
    UnpairedBaseMove (obstructionC F) (obstructionD F) ∧
    UnpairedBaseMove (obstructionE F) (obstructionG F) := by
  have hcommon := obstruction_commonMatching F
  have hdistinct := obstruction_pairwiseDistinctPosImage F
  have hCDor := obstruction_orientedCD F
  have hEGor := obstruction_orientedEG F
  have hCDsame : SamePairedPosImage (obstructionC F) (obstructionD F) :=
    fun _r hr => posImage_eq_of_paired_of_orientedPairedBase hCDor hr
  have hEGsame : SamePairedPosImage (obstructionE F) (obstructionG F) :=
    fun _r hr => posImage_eq_of_paired_of_orientedPairedBase hEGor hr
  have hEGmatch : cubePairs (obstructionE F).edges (obstructionE F).base =
      cubePairs (obstructionG F).edges (obstructionG F).base :=
    hcommon.2.1.symm.trans hcommon.2.2
  obtain ⟨rCD, hrCD⟩ := exists_freeLabelSeparator_of_samePairedPosImage_of_ne
    (obstructionC F) (obstructionD F) hcommon.1 hCDsame hdistinct.1
  obtain ⟨rEG, hrEG⟩ := exists_freeLabelSeparator_of_samePairedPosImage_of_ne
    (obstructionE F) (obstructionG F) hEGmatch hEGsame hdistinct.2.2.2.2.2
  have hCDmove : UnpairedBaseMove (obstructionC F) (obstructionD F) :=
    unpairedBaseMove_of_not_forall_posImage_eq_of_orientedPairedBase
      (obstructionC F) (obstructionD F) hCDor hdistinct.1
  have hEGmove : UnpairedBaseMove (obstructionE F) (obstructionG F) :=
    unpairedBaseMove_of_not_forall_posImage_eq_of_orientedPairedBase
      (obstructionE F) (obstructionG F) hEGor hdistinct.2.2.2.2.2
  exact ⟨⟨⟨hCDsame, rCD, hrCD⟩, pairedBaseUpToFlips_of_orientedPairedBase hCDor⟩,
    ⟨⟨hEGsame, rEG, hrEG⟩, pairedBaseUpToFlips_of_orientedPairedBase hEGor⟩,
    hCDmove, hEGmove⟩

/-- The explicit four-cube sum is higher detected, even though no cross-couple
paired geometries agree. -/
theorem obstruction_higherDetected (F : Type u) [Field F] :
    ∀ T : Finset (Fin 10),
      Detected (eval (obstructionC F) + eval (obstructionD F) +
        eval (obstructionE F) + eval (obstructionG F)) T → 3 < T.card := by
  apply higherDetected_of_twoTerminalMovedCancellingCouples (q := 5)
    (obstructionC F) (obstructionD F) (obstructionE F) (obstructionG F)
    (obstruction_commonMatching F) (obstruction_orientedCD F)
    (obstruction_orientedEG F) (obstruction_terminalMoved F).1
    (obstruction_terminalMoved F).2 rfl rfl
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero

/-- The explicit model satisfies the actual sharp-residual predicate. -/
theorem obstruction_sharpResidual (F : Type u) [Field F] :
    FourCubeSharpResidual (q := 5) (obstructionC F) (obstructionD F)
      (obstructionE F) (obstructionG F) := by
  exact sharpResidual_of_commonMatching_of_pairwiseDistinctPosImage (q := 5)
    (obstructionC F) (obstructionD F) (obstructionE F) (obstructionG F)
    (obstruction_commonMatching F) (obstruction_pairwiseDistinctPosImage F)

/-- The displayed cubes cannot have a common-anchor oriented paired-base
geometry: `C` and `E` already disagree on a paired position image. -/
theorem obstruction_not_commonAnchorOriented (F : Type u) [Field F] :
    ¬ (OrientedPairedBase (obstructionC F) (obstructionD F) ∧
      OrientedPairedBase (obstructionC F) (obstructionE F) ∧
      OrientedPairedBase (obstructionC F) (obstructionG F)) := by
  intro h
  have hsame : SamePairedPosImage (obstructionC F) (obstructionE F) :=
    fun _r hr => posImage_eq_of_paired_of_orientedPairedBase h.2.1 hr
  exact (obstruction_not_samePairedPosImage_cross F).1 hsame

/-- Consequently sharpness and higher detection do not yield terminal moved
four-cube geometry for this explicit residual. -/
theorem obstruction_not_terminalMovedFourGeometry (F : Type u) [Field F] :
    ¬ TerminalMovedFourGeometry (q := 5) (obstructionC F) (obstructionD F)
      (obstructionE F) (obstructionG F) := by
  intro hgeom
  exact obstruction_not_commonAnchorOriented F
    ⟨hgeom.1, hgeom.2.1, hgeom.2.2.1⟩

/-- **Scoped P154 obstruction package.** A higher-detected sharp residual at
`q = 5`, over any field, with four nonzero coefficients and two terminal-moved
cancelling couples, need not have common-anchor oriented paired bases or
terminal moved four-cube geometry. -/
theorem crossCouple_sharpResidual_obstruction_package (F : Type u) [Field F] :
    FourCubeSharpResidual (q := 5) (obstructionC F) (obstructionD F)
      (obstructionE F) (obstructionG F) ∧
    (∀ T : Finset (Fin 10),
      Detected (eval (obstructionC F) + eval (obstructionD F) +
        eval (obstructionE F) + eval (obstructionG F)) T → 3 < T.card) ∧
    (obstructionC F).coeff ≠ 0 ∧ (obstructionD F).coeff ≠ 0 ∧
    (obstructionE F).coeff ≠ 0 ∧ (obstructionG F).coeff ≠ 0 ∧
    TerminalMovedSupport (obstructionC F).base (obstructionD F).base ∧
    TerminalMovedSupport (obstructionE F).base (obstructionG F).base ∧
    ClassifiedPairedFreeMate (obstructionC F) (obstructionD F) ∧
    ClassifiedPairedFreeMate (obstructionE F) (obstructionG F) ∧
    UnpairedBaseMove (obstructionC F) (obstructionD F) ∧
    UnpairedBaseMove (obstructionE F) (obstructionG F) ∧
    ¬ (OrientedPairedBase (obstructionC F) (obstructionD F) ∧
      OrientedPairedBase (obstructionC F) (obstructionE F) ∧
      OrientedPairedBase (obstructionC F) (obstructionG F)) ∧
    ¬ TerminalMovedFourGeometry (q := 5) (obstructionC F) (obstructionD F)
      (obstructionE F) (obstructionG F) := by
  exact ⟨obstruction_sharpResidual F, obstruction_higherDetected F,
    one_ne_zero, neg_ne_zero.mpr one_ne_zero, one_ne_zero,
    neg_ne_zero.mpr one_ne_zero, (obstruction_terminalMoved F).1,
    (obstruction_terminalMoved F).2, (obstruction_postNormalizedCouples F).1,
    (obstruction_postNormalizedCouples F).2.1,
    (obstruction_postNormalizedCouples F).2.2.1,
    (obstruction_postNormalizedCouples F).2.2.2,
    obstruction_not_commonAnchorOriented F,
    obstruction_not_terminalMovedFourGeometry F⟩

end Zpd.PaperM2.FourCubeCrossCoupleObstruction
