import Research.Zpd.PaperNullstellensatzM2FourCubeDisjointImageConnectivity

/-!
# A sharp two-couple residual with overlapping cross-couple images

The second couple below uses different position edges from the first couple,
while retaining the same label matching.  At label `0`, the first and second
couples have position images `{0,1}` and `{1,2}`.  These images overlap but are
unequal, so P155's disjoint-image criterion does not apply.

The example nevertheless has an exact detection characterization.  A retained
cover is detected exactly when it also meets `{8,9}`.  The positive direction
uses one-sided base-position privacy and changes the distinguished cube
according to whether `0` or `1` is retained.  The negative direction uses exact
cancellation of the two oriented terminal-moved couples on fixed labels.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeOverlappingImageConnectivity

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.TwoCubeCancellation
open Zpd.PaperM2.JointPositionCancellation
open Zpd.PaperM2.RecursiveJointPrivacy
open Zpd.PaperM2.TwoCubeHub
open Zpd.PaperM2.RepeatedMatching
open Zpd.PaperM2.LongCubeRecursive
open Zpd.PaperM2.FourCubePairImageResidual
open Zpd.PaperM2.FourCubeSharpResidual
open Zpd.PaperM2.FourCubePairedGeometryAlternative
open Zpd.PaperM2.FourCubeRetainedImageSeparator
open Zpd.PaperM2.TerminalFreeResidual
open Zpd.PaperM2.TerminalMovedPivot
open Zpd.PaperM2.FourCubeCrossCoupleObstruction
open Zpd.PaperM2.FourCubeDisjointImageConnectivity

universe u
variable {F : Type u} [Field F]

/-- Position edges of the overlapping second couple. -/
def overlapEdges : List (Edge 10) :=
  [edgeOfIdx (m := 10) 1, edgeOfIdx (m := 10) 3, edgeOfIdx (m := 10) 6]

/-- The three new position edges are pairwise disjoint. -/
theorem overlapEdges_disjoint : DisjointEdges overlapEdges := by
  have h13 : EdgeDisjoint (edgeOfIdx (m := 10) 1) (edgeOfIdx (m := 10) 3) := by
    left
    have h : 1 + 1 < 3 := of_decide_eq_true rfl
    exact h
  have h16 : EdgeDisjoint (edgeOfIdx (m := 10) 1) (edgeOfIdx (m := 10) 6) := by
    left
    have h : 1 + 1 < 6 := of_decide_eq_true rfl
    exact h
  have h36 : EdgeDisjoint (edgeOfIdx (m := 10) 3) (edgeOfIdx (m := 10) 6) := by
    left
    have h : 3 + 1 < 6 := of_decide_eq_true rfl
    exact h
  unfold overlapEdges DisjointEdges
  refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩
  · intro f hf
    exact (List.not_mem_nil hf).elim
  · intro f hf
    have hfEq : f = edgeOfIdx (m := 10) 6 := List.mem_singleton.mp hf
    rw [hfEq]
    exact h36
  · intro f hf
    rcases List.mem_cons.mp hf with hf3 | hf6
    · rw [hf3]
      exact h13
    · have hfEq : f = edgeOfIdx (m := 10) 6 := List.mem_singleton.mp hf6
      rw [hfEq]
      exact h16

/-- Base word of the first cube in the overlapping second couple. -/
def overlapBase0 : Equiv.Perm (Fin 10) where
  toFun := ![4, 0, 1, 2, 3, 7, 5, 6, 8, 9]
  invFun := ![1, 2, 3, 4, 0, 6, 7, 5, 8, 9]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- Its mate moves only the two terminal positions. -/
def overlapBase1 : Equiv.Perm (Fin 10) where
  toFun := ![4, 0, 1, 2, 3, 7, 5, 6, 9, 8]
  invFun := ![1, 2, 3, 4, 0, 6, 7, 5, 9, 8]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- The second base is right composition by the terminal transposition. -/
lemma overlapBase1_eq_mul : overlapBase1 = overlapBase0 * terminalPivotBase1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> exact of_decide_eq_true rfl

/-- A depth-three cube on the new edges. -/
def overlapCube (F : Type u) [Field F] (coeff : F)
    (base : Equiv.Perm (Fin 10)) : CubeTerm F 10 3 :=
  { coeff := coeff
    edges := overlapEdges
    base := base
    disjoint := overlapEdges_disjoint
    length_eq := rfl }

/-- First cube of the overlapping second couple. -/
def overlapE (F : Type u) [Field F] : CubeTerm F 10 3 :=
  { coeff := 1
    edges := overlapEdges
    base := overlapBase0
    disjoint := overlapEdges_disjoint
    length_eq := rfl }

/-- Mate of `overlapE`, with opposite coefficient. -/
def overlapG (F : Type u) [Field F] : CubeTerm F 10 3 :=
  { overlapE F with coeff := -1, base := overlapBase1 }

/-- Every new edge endpoint lies below the two terminal positions. -/
lemma overlap_endpoint_lt_eight : ∀ e ∈ overlapEdges,
    e.pos.val < 8 ∧ e.succ.val < 8 := by
  intro e he
  simp only [overlapEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- The overlapping couple is literally oriented. -/
lemma overlap_orientedEG (F : Type u) [Field F] :
    OrientedPairedBase (overlapE F) (overlapG F) := by
  refine ⟨rfl, ?_⟩
  intro e he
  have hb := overlap_endpoint_lt_eight e he
  change overlapBase0 e.pos = overlapBase1 e.pos ∧
    overlapBase0 e.succ = overlapBase1 e.succ
  constructor
  · rw [overlapBase1_eq_mul]
    apply congrArg overlapBase0
    exact ((terminalPivotBase1_fixed_iff e.pos).mpr hb.1).symm
  · rw [overlapBase1_eq_mul]
    apply congrArg overlapBase0
    exact ((terminalPivotBase1_fixed_iff e.succ).mpr hb.2).symm

/-- The overlapping couple has terminal moved support. -/
lemma overlap_terminalMoved (F : Type u) [Field F] :
    TerminalMovedSupport (overlapE F).base (overlapG F).base := by
  change TerminalMovedSupport overlapBase0 overlapBase1
  rw [overlapBase1_eq_mul]
  have h := terminalMovedSupport_comp_left overlapBase0 (Equiv.refl _)
    terminalPivotBase1 terminalPivot_moved01
  have heq : overlapBase0 * Equiv.refl (Fin 10) = overlapBase0 := mul_one _
  rw [heq] at h
  exact h

/-- Both couples have the original common label matching. -/
lemma overlap_commonMatching (F : Type u) [Field F] :
    cubePairs (obstructionC F).edges (obstructionC F).base =
      cubePairs (obstructionD F).edges (obstructionD F).base ∧
    cubePairs (obstructionC F).edges (obstructionC F).base =
      cubePairs (overlapE F).edges (overlapE F).base ∧
    cubePairs (obstructionC F).edges (obstructionC F).base =
      cubePairs (overlapG F).edges (overlapG F).base := by
  refine ⟨terminalPivotCommonMatching.1, ?_, ?_⟩ <;>
    exact of_decide_eq_true rfl

/-- The second mate has the same first-pair position image as the first cube. -/
lemma overlap_posImage_zeroOne_D (F : Type u) [Field F] {r : Fin 10}
    (hr : r = 0 ∨ r = 1) :
    posImage (F := F) (obstructionD F).edges (obstructionD F).base r = {0, 1} := by
  apply posImage_eq_of_paired (obstructionD F).disjoint (obstructionD F).base
    (e := edgeOfIdx (m := 10) 0) (of_decide_eq_true rfl)
  rcases hr with rfl | rfl
  · exact Or.inl (of_decide_eq_true rfl)
  · exact Or.inr (of_decide_eq_true rfl)

/-- At either label of `{0,1}`, the overlapping second couple uses positions
`1` and `2`. -/
lemma overlap_posImage_zeroOne_E (F : Type u) [Field F] {r : Fin 10}
    (hr : r = 0 ∨ r = 1) :
    posImage (F := F) (overlapE F).edges (overlapE F).base r = {1, 2} := by
  apply posImage_eq_of_paired (overlapE F).disjoint (overlapE F).base
    (e := edgeOfIdx (m := 10) 1) (of_decide_eq_true rfl)
  rcases hr with rfl | rfl
  · exact Or.inl (of_decide_eq_true rfl)
  · exact Or.inr (of_decide_eq_true rfl)

/-- The mate has the same overlapping position image at `{0,1}`. -/
lemma overlap_posImage_zeroOne_G (F : Type u) [Field F] {r : Fin 10}
    (hr : r = 0 ∨ r = 1) :
    posImage (F := F) (overlapG F).edges (overlapG F).base r = {1, 2} := by
  apply posImage_eq_of_paired (overlapG F).disjoint (overlapG F).base
    (e := edgeOfIdx (m := 10) 1) (of_decide_eq_true rfl)
  rcases hr with rfl | rfl
  · exact Or.inl (of_decide_eq_true rfl)
  · exact Or.inr (of_decide_eq_true rfl)

/-- At label `0`, the cross-couple images intersect in exactly position `1`. -/
lemma overlap_cross_image_intersection (F : Type u) [Field F] :
    posImage (F := F) (obstructionC F).edges (obstructionC F).base 0 ∩
      posImage (F := F) (overlapE F).edges (overlapE F).base 0 = {1} := by
  rw [obstruction_posImage_zero_C, overlap_posImage_zeroOne_E F (Or.inl rfl)]
  exact of_decide_eq_true rfl

/-- In particular, the old disjoint-position-image hypothesis fails. -/
lemma overlap_cross_images_not_disjoint (F : Type u) [Field F] :
    ¬ Disjoint (posImage (F := F) (obstructionC F).edges (obstructionC F).base 0)
      (posImage (F := F) (overlapE F).edges (overlapE F).base 0) := by
  intro hdis
  have hempty := Finset.disjoint_iff_inter_eq_empty.mp hdis
  have hone : (1 : ℕ) ∈
      posImage (F := F) (obstructionC F).edges (obstructionC F).base 0 ∩
        posImage (F := F) (overlapE F).edges (overlapE F).base 0 := by
    rw [overlap_cross_image_intersection]
    exact Finset.mem_singleton_self 1
  rw [hempty] at hone
  exact (Finset.notMem_empty 1) hone

/-- Every cross-couple pair has a paired-position discrepancy at label `0`,
even though the corresponding position images overlap. -/
lemma overlap_not_samePairedPosImage_cross (F : Type u) [Field F] :
    ¬ SamePairedPosImage (obstructionC F) (overlapE F) ∧
    ¬ SamePairedPosImage (obstructionC F) (overlapG F) ∧
    ¬ SamePairedPosImage (obstructionD F) (overlapE F) ∧
    ¬ SamePairedPosImage (obstructionD F) (overlapG F) := by
  have hne : ({0, 1} : Finset ℕ) ≠ {1, 2} := of_decide_eq_false rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply not_samePairedPosImage_of_paired_posImage_ne
      (obstruction_paired_zero_C F)
    rw [obstruction_posImage_zero_C, overlap_posImage_zeroOne_E F (Or.inl rfl)]
    exact hne
  · apply not_samePairedPosImage_of_paired_posImage_ne
      (obstruction_paired_zero_C F)
    rw [obstruction_posImage_zero_C, overlap_posImage_zeroOne_G F (Or.inl rfl)]
    exact hne
  · apply not_samePairedPosImage_of_paired_posImage_ne
      (obstruction_paired_zero_D F)
    rw [obstruction_posImage_zero_D, overlap_posImage_zeroOne_E F (Or.inl rfl)]
    exact hne
  · apply not_samePairedPosImage_of_paired_posImage_ne
      (obstruction_paired_zero_D F)
    rw [obstruction_posImage_zero_D, overlap_posImage_zeroOne_G F (Or.inl rfl)]
    exact hne

/-- All six global position-image geometries are distinct. -/
lemma overlap_pairwiseDistinctPosImage (F : Type u) [Field F] :
    PairwiseDistinctPosImage (obstructionC F) (obstructionD F)
      (overlapE F) (overlapG F) := by
  have hCDbase : (obstructionC F).base ≠ (obstructionD F).base := by
    apply base_ne_of_apply_ne (i := 8)
    exact of_decide_eq_true rfl
  have hEGbase : (overlapE F).base ≠ (overlapG F).base := by
    apply base_ne_of_apply_ne (i := 8)
    exact of_decide_eq_true rfl
  obtain ⟨hCE, hCG, hDE, hDG⟩ := overlap_not_samePairedPosImage_cross F
  exact ⟨not_forall_posImage_eq_of_orientedPairedBase_of_base_ne
      (obstruction_orientedCD F) hCDbase,
    not_forall_posImage_eq_of_not_samePairedPosImage hCE,
    not_forall_posImage_eq_of_not_samePairedPosImage hCG,
    not_forall_posImage_eq_of_not_samePairedPosImage hDE,
    not_forall_posImage_eq_of_not_samePairedPosImage hDG,
    not_forall_posImage_eq_of_orientedPairedBase_of_base_ne
      (overlap_orientedEG F) hEGbase⟩

/-- The overlapping model is a genuine sharp four-cube residual. -/
theorem overlap_sharpResidual (F : Type u) [Field F] :
    FourCubeSharpResidual (q := 5) (obstructionC F) (obstructionD F)
      (overlapE F) (overlapG F) := by
  exact sharpResidual_of_commonMatching_of_pairwiseDistinctPosImage (q := 5)
    (obstructionC F) (obstructionD F) (overlapE F) (overlapG F)
    (overlap_commonMatching F) (overlap_pairwiseDistinctPosImage F)

/-- The two cancelling couples make the overlapping residual higher detected. -/
theorem overlap_higherDetected (F : Type u) [Field F] :
    ∀ T : Finset (Fin 10),
      Detected (eval (obstructionC F) + eval (obstructionD F) +
        eval (overlapE F) + eval (overlapG F)) T → 3 < T.card := by
  apply higherDetected_of_twoTerminalMovedCancellingCouples (q := 5)
    (obstructionC F) (obstructionD F) (overlapE F) (overlapG F)
    (overlap_commonMatching F) (obstruction_orientedCD F)
    (overlap_orientedEG F) (obstruction_terminalMoved F).1
    (overlap_terminalMoved F) rfl rfl
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero

/-- Labels `8` and `9` are outside every edge of the first overlapping cube. -/
lemma overlap_base0_free_terminal (F : Type u) [Field F] {r : Fin 10}
    (hr : r = 8 ∨ r = 9) : ∀ e ∈ (overlapE F).edges,
      r ≠ (overlapE F).base e.pos ∧ r ≠ (overlapE F).base e.succ := by
  intro e he
  change e ∈ overlapEdges at he
  simp only [overlapEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;>
    exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- Labels `8` and `9` are outside every edge of the overlapping mate. -/
lemma overlap_base1_free_terminal (F : Type u) [Field F] {r : Fin 10}
    (hr : r = 8 ∨ r = 9) : ∀ e ∈ (overlapG F).edges,
      r ≠ (overlapG F).base e.pos ∧ r ≠ (overlapG F).base e.succ := by
  intro e he
  change e ∈ overlapEdges at he
  simp only [overlapEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;>
    exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- The first overlapping cube puts label `8` at position `8`. -/
lemma overlap_posImage_eight_E (F : Type u) [Field F] :
    posImage (F := F) (overlapE F).edges (overlapE F).base 8 = {8} := by
  rw [posImage_eq_of_unpaired (overlapE F).disjoint (overlapE F).base
    (overlap_base0_free_terminal F (Or.inl rfl))]
  exact of_decide_eq_true rfl

/-- Its mate puts label `8` at position `9`. -/
lemma overlap_posImage_eight_G (F : Type u) [Field F] :
    posImage (F := F) (overlapG F).edges (overlapG F).base 8 = {9} := by
  rw [posImage_eq_of_unpaired (overlapG F).disjoint (overlapG F).base
    (overlap_base1_free_terminal F (Or.inl rfl))]
  exact of_decide_eq_true rfl

/-- The first overlapping cube puts label `9` at position `9`. -/
lemma overlap_posImage_nine_E (F : Type u) [Field F] :
    posImage (F := F) (overlapE F).edges (overlapE F).base 9 = {9} := by
  rw [posImage_eq_of_unpaired (overlapE F).disjoint (overlapE F).base
    (overlap_base0_free_terminal F (Or.inr rfl))]
  exact of_decide_eq_true rfl

/-- Its mate puts label `9` at position `8`. -/
lemma overlap_posImage_nine_G (F : Type u) [Field F] :
    posImage (F := F) (overlapG F).edges (overlapG F).base 9 = {8} := by
  rw [posImage_eq_of_unpaired (overlapG F).disjoint (overlapG F).base
    (overlap_base1_free_terminal F (Or.inr rfl))]
  exact of_decide_eq_true rfl

/-- A retained terminal label gives one-sided privacy within the first couple. -/
lemma overlap_private_CD_of_terminal (F : Type u) [Field F]
    {U : Finset (Fin 10)} (hterm : 8 ∈ U ∨ 9 ∈ U) :
    BasePositionPrivate (obstructionC F) (obstructionD F) U := by
  rcases hterm with h8 | h9
  · refine ⟨8, h8, ?_⟩
    rw [obstruction_posImage_eight_D]
    exact of_decide_eq_true rfl
  · refine ⟨9, h9, ?_⟩
    rw [obstruction_posImage_nine_D]
    exact of_decide_eq_true rfl

/-- Retained label `0` is private from the first cube to either overlapping
cube, notwithstanding the overlapping position images. -/
lemma overlap_private_CE_of_zero (F : Type u) [Field F]
    {U : Finset (Fin 10)} (h0 : 0 ∈ U) :
    BasePositionPrivate (obstructionC F) (overlapE F) U := by
  refine ⟨0, h0, ?_⟩
  rw [overlap_posImage_zeroOne_E F (Or.inl rfl)]
  exact of_decide_eq_true rfl

/-- The same one-sided privacy works against the overlapping mate. -/
lemma overlap_private_CG_of_zero (F : Type u) [Field F]
    {U : Finset (Fin 10)} (h0 : 0 ∈ U) :
    BasePositionPrivate (obstructionC F) (overlapG F) U := by
  refine ⟨0, h0, ?_⟩
  rw [overlap_posImage_zeroOne_G F (Or.inl rfl)]
  exact of_decide_eq_true rfl

/-- Retained label `1` gives the reverse one-sided privacy from the
overlapping first cube to the original first cube. -/
lemma overlap_private_EC_of_one (F : Type u) [Field F]
    {U : Finset (Fin 10)} (h1 : 1 ∈ U) :
    BasePositionPrivate (overlapE F) (obstructionC F) U := by
  refine ⟨1, h1, ?_⟩
  rw [obstruction_posImage_zeroOne_C F (Or.inr rfl)]
  exact of_decide_eq_true rfl

/-- The reverse privacy also works against the original mate. -/
lemma overlap_private_ED_of_one (F : Type u) [Field F]
    {U : Finset (Fin 10)} (h1 : 1 ∈ U) :
    BasePositionPrivate (overlapE F) (obstructionD F) U := by
  refine ⟨1, h1, ?_⟩
  rw [overlap_posImage_zeroOne_D F (Or.inr rfl)]
  exact of_decide_eq_true rfl

/-- A retained terminal label gives one-sided privacy within the overlapping
couple. -/
lemma overlap_private_EG_of_terminal (F : Type u) [Field F]
    {U : Finset (Fin 10)} (hterm : 8 ∈ U ∨ 9 ∈ U) :
    BasePositionPrivate (overlapE F) (overlapG F) U := by
  rcases hterm with h8 | h9
  · refine ⟨8, h8, ?_⟩
    rw [overlap_posImage_eight_G]
    exact of_decide_eq_true rfl
  · refine ⟨9, h9, ?_⟩
    rw [overlap_posImage_nine_G]
    exact of_decide_eq_true rfl

/-- Right composition by the terminal transposition fixes every label other
than `8` and `9`, provided the base fixes their positions. -/
lemma fixedLabels_base_mul_terminalPivotBase1_of_not_mem
    (w : Equiv.Perm (Fin 10)) (hw8 : w 8 = 8) (hw9 : w 9 = 9)
    {U : Finset (Fin 10)} (h8 : 8 ∉ U) (h9 : 9 ∉ U) :
    FixedLabels w (w * terminalPivotBase1) U := by
  intro r hr
  have hr8 : r ≠ 8 := by
    intro hr8
    subst r
    exact h8 hr
  have hr9 : r ≠ 9 := by
    intro hr9
    subst r
    exact h9 hr
  have hs8 : w.symm r ≠ 8 := by
    intro hs
    have hval : r = 8 := by
      calc
        r = w (w.symm r) := (Equiv.apply_symm_apply w r).symm
        _ = w 8 := congrArg w hs
        _ = 8 := hw8
    exact hr8 hval
  have hs9 : w.symm r ≠ 9 := by
    intro hs
    have hval : r = 9 := by
      calc
        r = w (w.symm r) := (Equiv.apply_symm_apply w r).symm
        _ = w 9 := congrArg w hs
        _ = 9 := hw9
    exact hr9 hval
  change w.symm r = (Equiv.swap (8 : Fin 10) (9 : Fin 10)).symm (w.symm r)
  rw [Equiv.symm_swap]
  exact (Equiv.swap_apply_of_ne_of_ne hs8 hs9).symm

/-- Outside the terminal labels, the overlapping bases have the same inverse
position at every retained label. -/
lemma overlap_fixedLabels_EG_of_not_mem (F : Type u) [Field F]
    {U : Finset (Fin 10)} (h8 : 8 ∉ U) (h9 : 9 ∉ U) :
    FixedLabels (overlapE F).base (overlapG F).base U := by
  change FixedLabels overlapBase0 overlapBase1 U
  rw [overlapBase1_eq_mul]
  exact fixedLabels_base_mul_terminalPivotBase1_of_not_mem overlapBase0
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) h8 h9

/-- With neither terminal label retained, both couples cancel exactly. -/
lemma overlap_partSum_eq_zero_of_not_mem_eight_of_not_mem_nine
    (F : Type u) [Field F] {U : Finset (Fin 10)}
    (h8 : 8 ∉ U) (h9 : 9 ∉ U) (σ : Equiv.Perm (Fin 10)) :
    partSum (eval (obstructionC F) + eval (obstructionD F) +
      eval (overlapE F) + eval (overlapG F)) U σ = 0 := by
  have hzeroCD : partSum (eval (obstructionC F) + eval (obstructionD F)) U σ = 0 :=
    partSum_pair_eq_zero_of_fixedLabels_of_terminalMovedCancellingCouple
      (obstructionC F) (obstructionD F) (obstruction_orientedCD F)
      (obstruction_terminalMoved F).1 rfl
      (obstruction_fixedLabels_CD_of_not_mem F h8 h9) σ
  have hzeroEG : partSum (eval (overlapE F) + eval (overlapG F)) U σ = 0 :=
    partSum_pair_eq_zero_of_fixedLabels_of_terminalMovedCancellingCouple
      (overlapE F) (overlapG F) (overlap_orientedEG F)
      (overlap_terminalMoved F) rfl (overlap_fixedLabels_EG_of_not_mem F h8 h9) σ
  rw [show eval (obstructionC F) + eval (obstructionD F) +
    eval (overlapE F) + eval (overlapG F) =
    (eval (obstructionC F) + eval (obstructionD F)) +
      (eval (overlapE F) + eval (overlapG F)) by abel,
    partSum_add, hzeroCD, hzeroEG, add_zero]

/-- Every detected set covers the original three-pair matching. -/
lemma overlap_pairCover_of_detected (F : Type u) [Field F] {U : Finset (Fin 10)}
    (hdet : Detected (eval (obstructionC F) + eval (obstructionD F) +
      eval (overlapE F) + eval (overlapG F)) U) :
    PairCover (cubePairs (obstructionC F).edges (obstructionC F).base) U := by
  have hmatch : ∀ X ∈ [obstructionC F, obstructionD F, overlapE F, overlapG F],
      cubePairs X.edges X.base = cubePairs (obstructionC F).edges (obstructionC F).base := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · rfl
    · exact (overlap_commonMatching F).1.symm
    · exact (overlap_commonMatching F).2.1.symm
    · exact (overlap_commonMatching F).2.2.symm
  have hcoeff : ∀ X ∈ [obstructionC F, obstructionD F, overlapE F, overlapG F],
      X.coeff ≠ 0 := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  apply pairCover_of_detected_evalList_of_common_matching hmatch hcoeff
  simpa only [evalList_cons, evalList_nil, add_zero, add_assoc] using hdet

/-- Detection forces at least one terminal label to be retained. -/
lemma overlap_terminalPair_nonempty_of_detected (F : Type u) [Field F]
    {U : Finset (Fin 10)}
    (hdet : Detected (eval (obstructionC F) + eval (obstructionD F) +
      eval (overlapE F) + eval (overlapG F)) U) :
    (({8, 9} : Finset (Fin 10)) ∩ U).Nonempty := by
  by_contra hno
  have h8 : 8 ∉ U := by
    intro h8
    apply hno
    exact ⟨8, Finset.mem_inter.mpr ⟨of_decide_eq_true rfl, h8⟩⟩
  have h9 : 9 ∉ U := by
    intro h9
    apply hno
    exact ⟨9, Finset.mem_inter.mpr ⟨of_decide_eq_true rfl, h9⟩⟩
  obtain ⟨σ, hσ⟩ := hdet
  exact hσ (overlap_partSum_eq_zero_of_not_mem_eight_of_not_mem_nine F h8 h9 σ)

/-- One-sided base-position privacy against every competitor gives joint
privacy of the distinguished base word.  No disjointness or inequality of the
whole position images is required. -/
theorem jointPositionPrivate_base_of_basePositionPrivate {m t : ℕ}
    (C : CubeTerm F m t) (Cs : List (CubeTerm F m t)) {U : Finset (Fin m)}
    (hprivate : ∀ D ∈ Cs, BasePositionPrivate C D U) :
    JointPositionPrivate Cs U C.base := by
  apply jointPositionPrivate_of_posImage_incompatible U.toList
  · intro r hr
    exact Finset.mem_toList.mp hr
  · intro D hD
    obtain ⟨r, hrU, hrprivate⟩ := hprivate D hD
    exact ⟨r, Finset.mem_toList.mpr hrU, hrprivate⟩

/-- Every original-matching cover meeting the terminal pair is detected.  The
proof switches source cubes when the cover contains `1` but not `0`; this is
the geometric input missing from a fixed-source disjoint-image argument. -/
theorem overlap_detected_of_pairCover_of_terminal (F : Type u) [Field F]
    {U : Finset (Fin 10)}
    (hU : PairCover (cubePairs (obstructionC F).edges (obstructionC F).base) U)
    (hterm : 8 ∈ U ∨ 9 ∈ U) :
    Detected (eval (obstructionC F) + eval (obstructionD F) +
      eval (overlapE F) + eval (overlapG F)) U := by
  by_cases h0 : 0 ∈ U
  · have hCcover : EdgeCover (obstructionC F).edges (obstructionC F).base U :=
      edgeCover_of_pairCover_cubePairs hU
    have hCbase : cubeVec (F := F) (obstructionC F).edges (obstructionC F).base
        (obstructionC F).base ≠ 0 := by
      rw [cubeVec_base (obstructionC F).edges (obstructionC F).disjoint
        (obstructionC F).base]
      exact one_ne_zero
    have hprivate : JointPositionPrivate [obstructionD F, overlapE F, overlapG F]
        U (obstructionC F).base := by
      apply jointPositionPrivate_base_of_basePositionPrivate
      intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · exact overlap_private_CD_of_terminal F hterm
      · exact overlap_private_CE_of_zero F h0
      · exact overlap_private_CG_of_zero F h0
    have hdet := detected_eval_add_evalList_of_jointPrivate
      (obstructionC F) [obstructionD F, overlapE F, overlapG F]
      one_ne_zero hCcover hCbase hprivate
    have hsum : eval (obstructionC F) +
        evalList [obstructionD F, overlapE F, overlapG F] =
        eval (obstructionC F) + eval (obstructionD F) +
          eval (overlapE F) + eval (overlapG F) := by
      simp only [evalList_cons, evalList_nil, add_zero]
      abel
    rwa [hsum] at hdet
  · have hmem : ({0, 1} : Finset (Fin 10)) ∈
        cubePairs (obstructionC F).edges (obstructionC F).base := by
      rw [obstruction_cubePairs_C]
      exact of_decide_eq_true rfl
    obtain ⟨r, hr⟩ := hU ({0, 1} : Finset (Fin 10)) hmem
    have hrdata := Finset.mem_inter.mp hr
    have hrpair : r = 0 ∨ r = 1 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
    have h1 : (1 : Fin 10) ∈ U := by
      rcases hrpair with rfl | rfl
      · exact (h0 hrdata.2).elim
      · exact hrdata.2
    have hEcover : EdgeCover (overlapE F).edges (overlapE F).base U := by
      apply edgeCover_of_pairCover_cubePairs
      rw [← (overlap_commonMatching F).2.1]
      exact hU
    have hEbase : cubeVec (F := F) (overlapE F).edges (overlapE F).base
        (overlapE F).base ≠ 0 := by
      rw [cubeVec_base (overlapE F).edges (overlapE F).disjoint (overlapE F).base]
      exact one_ne_zero
    have hprivate : JointPositionPrivate [obstructionC F, obstructionD F, overlapG F]
        U (overlapE F).base := by
      apply jointPositionPrivate_base_of_basePositionPrivate
      intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · exact overlap_private_EC_of_one F h1
      · exact overlap_private_ED_of_one F h1
      · exact overlap_private_EG_of_terminal F hterm
    have hdet := detected_eval_add_evalList_of_jointPrivate
      (overlapE F) [obstructionC F, obstructionD F, overlapG F]
      one_ne_zero hEcover hEbase hprivate
    have hsum : eval (overlapE F) +
        evalList [obstructionC F, obstructionD F, overlapG F] =
        eval (obstructionC F) + eval (obstructionD F) +
          eval (overlapE F) + eval (overlapG F) := by
      simp only [evalList_cons, evalList_nil, add_zero]
      abel
    rwa [hsum] at hdet

/-- **Exact detection characterization with overlapping cross-couple images.**
The expansion detects exactly the original matching covers which also meet the
terminal pair `{8,9}`. -/
theorem overlap_detected_iff (F : Type u) [Field F] (U : Finset (Fin 10)) :
    Detected (eval (obstructionC F) + eval (obstructionD F) +
      eval (overlapE F) + eval (overlapG F)) U ↔
      PairCover obstructionDetectingPairs U := by
  constructor
  · intro hdet
    have hbase := overlap_pairCover_of_detected F hdet
    have hfree := overlap_terminalPair_nonempty_of_detected F hdet
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hfree
    · apply hbase
      rw [obstruction_cubePairs_C]
      exact hp
  · intro hcover
    have hbase : PairCover (cubePairs (obstructionC F).edges (obstructionC F).base) U := by
      intro p hp
      apply hcover
      apply Finset.mem_insert_of_mem
      rw [← obstruction_cubePairs_C F]
      exact hp
    have hfree := hcover ({8, 9} : Finset (Fin 10)) (Finset.mem_insert_self _ _)
    obtain ⟨r, hr⟩ := hfree
    have hrdata := Finset.mem_inter.mp hr
    have hrpair : r = 8 ∨ r = 9 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
    have hterm : 8 ∈ U ∨ 9 ∈ U := by
      rcases hrpair with rfl | rfl
      · exact Or.inl hrdata.2
      · exact Or.inr hrdata.2
    exact overlap_detected_of_pairCover_of_terminal F hbase hterm

/-- Detection is exactly cover detection for one four-pair matching. -/
lemma overlap_matchingDetected (F : Type u) [Field F] :
    MatchingDetected (eval (obstructionC F) + eval (obstructionD F) +
      eval (overlapE F) + eval (overlapG F)) obstructionDetectingPairs := by
  exact overlap_detected_iff F

/-- The overlapping sharp residual is middle connected. -/
theorem overlap_middleConnected (F : Type u) [Field F] :
    MiddleConnected (eval (obstructionC F) + eval (obstructionD F) +
      eval (overlapE F) + eval (overlapG F)) 5 (5 + 1) := by
  apply middleConnected_of_matchingDetected (hu := Nat.le_refl (5 + 1))
    obstructionDetectingPairs_pairMatching
  exact overlap_matchingDetected F

/-- Scoped overlapping-image package: sharpness and higher detection coexist
with genuinely overlapping cross-couple images, exact matching detection and
middle connectivity. -/
theorem overlap_sharpResidual_detection_package (F : Type u) [Field F] :
    FourCubeSharpResidual (q := 5) (obstructionC F) (obstructionD F)
      (overlapE F) (overlapG F) ∧
    (∀ T : Finset (Fin 10),
      Detected (eval (obstructionC F) + eval (obstructionD F) +
        eval (overlapE F) + eval (overlapG F)) T → 3 < T.card) ∧
    ¬ Disjoint (posImage (F := F) (obstructionC F).edges (obstructionC F).base 0)
      (posImage (F := F) (overlapE F).edges (overlapE F).base 0) ∧
    MatchingDetected (eval (obstructionC F) + eval (obstructionD F) +
      eval (overlapE F) + eval (overlapG F)) obstructionDetectingPairs ∧
    MiddleConnected (eval (obstructionC F) + eval (obstructionD F) +
      eval (overlapE F) + eval (overlapG F)) 5 (5 + 1) := by
  exact ⟨overlap_sharpResidual F, overlap_higherDetected F,
    overlap_cross_images_not_disjoint F, overlap_matchingDetected F,
    overlap_middleConnected F⟩

end Zpd.PaperM2.FourCubeOverlappingImageConnectivity
