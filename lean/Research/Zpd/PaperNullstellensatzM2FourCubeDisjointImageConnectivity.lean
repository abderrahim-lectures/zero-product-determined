import Research.Zpd.PaperNullstellensatzM2FourCubeCrossCoupleObstruction

/-!
# P155: disjoint-image connectivity of the cross-couple residual

P154's cross-couple model refutes common-anchor oriented and terminal-moved
geometry, but it has a different detection geometry.  At the free label `8`,
the first couple has disjoint singleton position images.  At either label of
the covered pair `{0,1}`, each cross-couple pair has disjoint position images
`{0,1}` and `{2,3}`.  These are exactly the hypotheses of the existing
coverwise disjoint-position-image connectivity theorem.

Thus the P154 model is middle connected.  This does not prove connectivity of
an arbitrary sharp four-cube residual: overlapping cross-couple position
images remain outside the present argument.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeDisjointImageConnectivity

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
open Zpd.PaperM2.FourCubePairedGeometryAlternative
open Zpd.PaperM2.TerminalFreeResidual
open Zpd.PaperM2.TerminalMovedPivot
open Zpd.PaperM2.FourCubeCrossCoupleObstruction

universe u
variable {F : Type u} [Field F]

/-- **Mixed disjoint-image detection.**  A retained anchor label separates the
first competitor.  For the other two competitors, covered matching pairs supply
retained labels with disjoint position images.  No oriented paired bases,
terminal ordering, or common-anchor four-cube geometry is assumed. -/
theorem detected_fourCube_of_disjoint_anchor_of_two_coveredPairs {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) (P : Finset (Finset (Fin (2 * q))))
    (a : Fin (2 * q)) (pE pG : Finset (Fin (2 * q)))
    (hCP : cubePairs C.edges C.base = P) (hC : C.coeff ≠ 0)
    {U : Finset (Fin (2 * q))} (hUP : PairCover P U) (haU : a ∈ U)
    (ha : Disjoint (posImage (F := F) C.edges C.base a)
      (posImage (F := F) D.edges D.base a))
    (hpE : pE ∈ P) (hE : ∀ r ∈ pE, Disjoint (posImage (F := F) C.edges C.base r)
      (posImage (F := F) E.edges E.base r))
    (hpG : pG ∈ P) (hG : ∀ r ∈ pG, Disjoint (posImage (F := F) C.edges C.base r)
      (posImage (F := F) G.edges G.base r)) :
    Detected (eval C + eval D + eval E + eval G) U := by
  have hCcover : EdgeCover C.edges C.base U := by
    apply edgeCover_of_pairCover_cubePairs
    rw [hCP]
    exact hUP
  have hCbase : cubeVec (F := F) C.edges C.base C.base ≠ 0 := by
    rw [cubeVec_base C.edges C.disjoint C.base]
    exact one_ne_zero
  have hprivate : JointPositionPrivate [D, E, G] U C.base := by
    apply jointPositionPrivate_of_posImage_incompatible U.toList
    · intro r hr
      exact Finset.mem_toList.mp hr
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · refine ⟨a, Finset.mem_toList.mpr haU, ?_⟩
        exact (Finset.disjoint_left.mp ha (base_mem_posImage C a))
      · obtain ⟨r, hr⟩ := hUP pE hpE
        have hrdata := Finset.mem_inter.mp hr
        refine ⟨r, Finset.mem_toList.mpr hrdata.2, ?_⟩
        exact Finset.disjoint_left.mp (hE r hrdata.1) (base_mem_posImage C r)
      · obtain ⟨r, hr⟩ := hUP pG hpG
        have hrdata := Finset.mem_inter.mp hr
        refine ⟨r, Finset.mem_toList.mpr hrdata.2, ?_⟩
        exact Finset.disjoint_left.mp (hG r hrdata.1) (base_mem_posImage C r)
  have hdet := detected_eval_add_evalList_of_jointPrivate
    C [D, E, G] hC hCcover hCbase hprivate
  have hsum : eval C + evalList [D, E, G] = eval C + eval D + eval E + eval G := by
    simp only [evalList_cons, evalList_nil, add_zero]
    abel
  rwa [hsum] at hdet

/-- **Middle connectivity from mixed disjoint images.**  The same geometric
certificate works on every middle cover containing the anchor.  The common
matching supplies the reverse detection-to-cover implication, so the canonical
forcing-label hub closes the graph argument. -/
theorem middleConnected_fourCube_of_disjoint_anchor_of_two_coveredPairs {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) (P : Finset (Finset (Fin (2 * q))))
    (a : Fin (2 * q)) (pE pG : Finset (Fin (2 * q)))
    (hmatch : ∀ X ∈ [C, D, E, G], cubePairs X.edges X.base = P)
    (hcoeff : ∀ X ∈ [C, D, E, G], X.coeff ≠ 0)
    (ha : Disjoint (posImage (F := F) C.edges C.base a)
      (posImage (F := F) D.edges D.base a))
    (hpE : pE ∈ P) (hE : ∀ r ∈ pE, Disjoint (posImage (F := F) C.edges C.base r)
      (posImage (F := F) E.edges E.base r))
    (hpG : pG ∈ P) (hG : ∀ r ∈ pG, Disjoint (posImage (F := F) C.edges C.base r)
      (posImage (F := F) G.edges G.base r)) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) := by
  have hCP : cubePairs C.edges C.base = P := hmatch C List.mem_cons_self
  have hP : PairMatching P := by
    rw [← hCP]
    exact pairMatching_cubePairs C.disjoint C.base
  have hsub : ∀ U : Finset (Fin (2 * q)), U.card = q →
      Detected (eval C + eval D + eval E + eval G) U → PairCover P U := by
    intro U _hUcard hdet
    apply pairCover_of_detected_evalList_of_common_matching hmatch hcoeff
    have hsum : evalList [C, D, E, G] = eval C + eval D + eval E + eval G := by
      simp only [evalList_cons, evalList_nil, add_zero]
      abel
    rwa [hsum]
  apply middleConnected_of_pairCover_forcing_label hP hsub a
  intro U _hUcard hUP haU
  exact detected_fourCube_of_disjoint_anchor_of_two_coveredPairs
    C D E G P a pE pG hCP (hcoeff C List.mem_cons_self) hUP haU ha hpE hE hpG hG

/-- Label `8` is outside every edge of the first cross-couple cube. -/
lemma obstruction_base0_free_eight (F : Type u) [Field F] :
    ∀ e ∈ (obstructionC F).edges,
      (8 : Fin 10) ≠ (obstructionC F).base e.pos ∧
        (8 : Fin 10) ≠ (obstructionC F).base e.succ := by
  intro e he
  change e ∈ terminalPivotEdges at he
  change (8 : Fin 10) ≠ terminalPivotBase0 e.pos ∧
    (8 : Fin 10) ≠ terminalPivotBase0 e.succ
  simp only [terminalPivotEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- Label `8` is also outside every edge after the terminal transposition. -/
lemma obstruction_base1_free_eight (F : Type u) [Field F] :
    ∀ e ∈ (obstructionD F).edges,
      (8 : Fin 10) ≠ (obstructionD F).base e.pos ∧
        (8 : Fin 10) ≠ (obstructionD F).base e.succ := by
  intro e he
  change e ∈ terminalPivotEdges at he
  change (8 : Fin 10) ≠ terminalPivotBase1 e.pos ∧
    (8 : Fin 10) ≠ terminalPivotBase1 e.succ
  simp only [terminalPivotEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- The first cube puts the free label `8` at position `8`. -/
lemma obstruction_posImage_eight_C (F : Type u) [Field F] :
    posImage (F := F) (obstructionC F).edges (obstructionC F).base 8 = {8} := by
  rw [posImage_eq_of_unpaired (obstructionC F).disjoint (obstructionC F).base
    (obstruction_base0_free_eight F)]
  exact of_decide_eq_true rfl

/-- Its mate puts the same free label at position `9`. -/
lemma obstruction_posImage_eight_D (F : Type u) [Field F] :
    posImage (F := F) (obstructionD F).edges (obstructionD F).base 8 = {9} := by
  rw [posImage_eq_of_unpaired (obstructionD F).disjoint (obstructionD F).base
    (obstruction_base1_free_eight F)]
  exact of_decide_eq_true rfl

/-- The retained free label `8` gives a disjoint-image separator within the
first couple. -/
lemma obstruction_disjoint_posImage_eight_CD (F : Type u) [Field F] :
    Disjoint (posImage (F := F) (obstructionC F).edges (obstructionC F).base 8)
      (posImage (F := F) (obstructionD F).edges (obstructionD F).base 8) := by
  rw [obstruction_posImage_eight_C, obstruction_posImage_eight_D]
  exact of_decide_eq_true rfl

/-- At either label of `{0,1}`, the first cube uses the first position edge. -/
lemma obstruction_posImage_zeroOne_C (F : Type u) [Field F] {r : Fin 10}
    (hr : r = 0 ∨ r = 1) :
    posImage (F := F) (obstructionC F).edges (obstructionC F).base r = {0, 1} := by
  apply posImage_eq_of_paired (obstructionC F).disjoint (obstructionC F).base
    (e := edgeOfIdx (m := 10) 0) (of_decide_eq_true rfl)
  rcases hr with rfl | rfl
  · exact Or.inl (of_decide_eq_true rfl)
  · exact Or.inr (of_decide_eq_true rfl)

/-- At either label of `{0,1}`, the second couple's first cube uses the
position edge `{2,3}`. -/
lemma obstruction_posImage_zeroOne_E (F : Type u) [Field F] {r : Fin 10}
    (hr : r = 0 ∨ r = 1) :
    posImage (F := F) (obstructionE F).edges (obstructionE F).base r = {2, 3} := by
  apply posImage_eq_of_paired (obstructionE F).disjoint (obstructionE F).base
    (e := edgeOfIdx (m := 10) 2) (of_decide_eq_true rfl)
  rcases hr with rfl | rfl
  · exact Or.inl (of_decide_eq_true rfl)
  · exact Or.inr (of_decide_eq_true rfl)

/-- The second mate has the same exchanged position image at either label of
`{0,1}`. -/
lemma obstruction_posImage_zeroOne_G (F : Type u) [Field F] {r : Fin 10}
    (hr : r = 0 ∨ r = 1) :
    posImage (F := F) (obstructionG F).edges (obstructionG F).base r = {2, 3} := by
  apply posImage_eq_of_paired (obstructionG F).disjoint (obstructionG F).base
    (e := edgeOfIdx (m := 10) 2) (of_decide_eq_true rfl)
  rcases hr with rfl | rfl
  · exact Or.inl (of_decide_eq_true rfl)
  · exact Or.inr (of_decide_eq_true rfl)

/-- The first and second cross-couple geometries are disjoint at either label
of the covered pair `{0,1}`. -/
lemma obstruction_disjoint_posImage_zeroOne_CE (F : Type u) [Field F] {r : Fin 10}
    (hr : r = 0 ∨ r = 1) :
    Disjoint (posImage (F := F) (obstructionC F).edges (obstructionC F).base r)
      (posImage (F := F) (obstructionE F).edges (obstructionE F).base r) := by
  rw [obstruction_posImage_zeroOne_C F hr, obstruction_posImage_zeroOne_E F hr]
  exact of_decide_eq_true rfl

/-- The first and fourth cubes have the same disjoint cross-couple images. -/
lemma obstruction_disjoint_posImage_zeroOne_CG (F : Type u) [Field F] {r : Fin 10}
    (hr : r = 0 ∨ r = 1) :
    Disjoint (posImage (F := F) (obstructionC F).edges (obstructionC F).base r)
      (posImage (F := F) (obstructionG F).edges (obstructionG F).base r) := by
  rw [obstruction_posImage_zeroOne_C F hr, obstruction_posImage_zeroOne_G F hr]
  exact of_decide_eq_true rfl

/-- The displayed common matching is exactly the three terminal-pivot pairs. -/
lemma obstruction_cubePairs_C (F : Type u) [Field F] :
    cubePairs (obstructionC F).edges (obstructionC F).base = terminalPivotPairs := by
  exact of_decide_eq_true rfl

/-- The label pair `{0,1}` belongs to the common matching. -/
lemma obstruction_zeroOne_mem_cubePairs (F : Type u) [Field F] :
    ({0, 1} : Finset (Fin 10)) ∈
      cubePairs (obstructionC F).edges (obstructionC F).base := by
  rw [obstruction_cubePairs_C]
  exact of_decide_eq_true rfl

/-- Membership in `{0,1}` gives the first cross-couple disjoint-image formula. -/
lemma obstruction_disjoint_posImage_CE_of_mem_zeroOne (F : Type u) [Field F]
    {r : Fin 10} (hr : r ∈ ({0, 1} : Finset (Fin 10))) :
    Disjoint (posImage (F := F) (obstructionC F).edges (obstructionC F).base r)
      (posImage (F := F) (obstructionE F).edges (obstructionE F).base r) := by
  have hrpair : r = 0 ∨ r = 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
  exact obstruction_disjoint_posImage_zeroOne_CE F hrpair

/-- Membership in `{0,1}` gives the second cross-couple disjoint-image formula. -/
lemma obstruction_disjoint_posImage_CG_of_mem_zeroOne (F : Type u) [Field F]
    {r : Fin 10} (hr : r ∈ ({0, 1} : Finset (Fin 10))) :
    Disjoint (posImage (F := F) (obstructionC F).edges (obstructionC F).base r)
      (posImage (F := F) (obstructionG F).edges (obstructionG F).base r) := by
  have hrpair : r = 0 ∨ r = 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
  exact obstruction_disjoint_posImage_zeroOne_CG F hrpair

/-- Every common-matching cover supplies a retained label at which `C` and `E`
have disjoint position images. -/
lemma obstruction_exists_disjoint_posImage_CE_of_pairCover (F : Type u) [Field F]
    {U : Finset (Fin 10)}
    (hU : PairCover (cubePairs (obstructionC F).edges (obstructionC F).base) U) :
    ∃ r ∈ U, Disjoint
      (posImage (F := F) (obstructionC F).edges (obstructionC F).base r)
      (posImage (F := F) (obstructionE F).edges (obstructionE F).base r) := by
  have hmem : ({0, 1} : Finset (Fin 10)) ∈
      cubePairs (obstructionC F).edges (obstructionC F).base := by
    rw [obstruction_cubePairs_C]
    exact of_decide_eq_true rfl
  obtain ⟨r, hr⟩ := hU ({0, 1} : Finset (Fin 10)) hmem
  have hrdata := Finset.mem_inter.mp hr
  have hrpair : r = 0 ∨ r = 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
  exact ⟨r, hrdata.2, obstruction_disjoint_posImage_zeroOne_CE F hrpair⟩

/-- Every common-matching cover likewise supplies a disjoint-image label for
`C` and `G`. -/
lemma obstruction_exists_disjoint_posImage_CG_of_pairCover (F : Type u) [Field F]
    {U : Finset (Fin 10)}
    (hU : PairCover (cubePairs (obstructionC F).edges (obstructionC F).base) U) :
    ∃ r ∈ U, Disjoint
      (posImage (F := F) (obstructionC F).edges (obstructionC F).base r)
      (posImage (F := F) (obstructionG F).edges (obstructionG F).base r) := by
  have hmem : ({0, 1} : Finset (Fin 10)) ∈
      cubePairs (obstructionC F).edges (obstructionC F).base := by
    rw [obstruction_cubePairs_C]
    exact of_decide_eq_true rfl
  obtain ⟨r, hr⟩ := hU ({0, 1} : Finset (Fin 10)) hmem
  have hrdata := Finset.mem_inter.mp hr
  have hrpair : r = 0 ∨ r = 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
  exact ⟨r, hrdata.2, obstruction_disjoint_posImage_zeroOne_CG F hrpair⟩

/-- A common-matching cover containing `8` is detected by the mixed
 disjoint-image criterion. -/
theorem obstruction_detected_of_pairCover_of_mem_eight (F : Type u) [Field F]
    {U : Finset (Fin 10)}
    (hU : PairCover (cubePairs (obstructionC F).edges (obstructionC F).base) U)
    (h8 : 8 ∈ U) :
    Detected (eval (obstructionC F) + eval (obstructionD F) +
      eval (obstructionE F) + eval (obstructionG F)) U := by
  apply detected_fourCube_of_disjoint_anchor_of_two_coveredPairs
    (q := 5) (U := U) (obstructionC F) (obstructionD F) (obstructionE F) (obstructionG F)
    (cubePairs (obstructionC F).edges (obstructionC F).base) 8 {0, 1} {0, 1}
    rfl one_ne_zero hU h8
  · exact obstruction_disjoint_posImage_eight_CD F
  · exact obstruction_zeroOne_mem_cubePairs F
  · intro r hr
    exact obstruction_disjoint_posImage_CE_of_mem_zeroOne F hr
  · exact obstruction_zeroOne_mem_cubePairs F
  · intro r hr
    exact obstruction_disjoint_posImage_CG_of_mem_zeroOne F hr

/-- Label `9` is outside every edge of the first cross-couple cube. -/
lemma obstruction_base0_free_nine (F : Type u) [Field F] :
    ∀ e ∈ (obstructionC F).edges,
      (9 : Fin 10) ≠ (obstructionC F).base e.pos ∧
        (9 : Fin 10) ≠ (obstructionC F).base e.succ := by
  intro e he
  change e ∈ terminalPivotEdges at he
  change (9 : Fin 10) ≠ terminalPivotBase0 e.pos ∧
    (9 : Fin 10) ≠ terminalPivotBase0 e.succ
  simp only [terminalPivotEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- Label `9` is outside every edge after the terminal transposition. -/
lemma obstruction_base1_free_nine (F : Type u) [Field F] :
    ∀ e ∈ (obstructionD F).edges,
      (9 : Fin 10) ≠ (obstructionD F).base e.pos ∧
        (9 : Fin 10) ≠ (obstructionD F).base e.succ := by
  intro e he
  change e ∈ terminalPivotEdges at he
  change (9 : Fin 10) ≠ terminalPivotBase1 e.pos ∧
    (9 : Fin 10) ≠ terminalPivotBase1 e.succ
  simp only [terminalPivotEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- The first cube puts free label `9` at position `9`. -/
lemma obstruction_posImage_nine_C (F : Type u) [Field F] :
    posImage (F := F) (obstructionC F).edges (obstructionC F).base 9 = {9} := by
  rw [posImage_eq_of_unpaired (obstructionC F).disjoint (obstructionC F).base
    (obstruction_base0_free_nine F)]
  exact of_decide_eq_true rfl

/-- Its mate puts free label `9` at position `8`. -/
lemma obstruction_posImage_nine_D (F : Type u) [Field F] :
    posImage (F := F) (obstructionD F).edges (obstructionD F).base 9 = {8} := by
  rw [posImage_eq_of_unpaired (obstructionD F).disjoint (obstructionD F).base
    (obstruction_base1_free_nine F)]
  exact of_decide_eq_true rfl

/-- The retained free label `9` also separates the first couple. -/
lemma obstruction_disjoint_posImage_nine_CD (F : Type u) [Field F] :
    Disjoint (posImage (F := F) (obstructionC F).edges (obstructionC F).base 9)
      (posImage (F := F) (obstructionD F).edges (obstructionD F).base 9) := by
  rw [obstruction_posImage_nine_C, obstruction_posImage_nine_D]
  exact of_decide_eq_true rfl

/-- A common-matching cover containing `9` is detected by the same criterion. -/
theorem obstruction_detected_of_pairCover_of_mem_nine (F : Type u) [Field F]
    {U : Finset (Fin 10)}
    (hU : PairCover (cubePairs (obstructionC F).edges (obstructionC F).base) U)
    (h9 : 9 ∈ U) :
    Detected (eval (obstructionC F) + eval (obstructionD F) +
      eval (obstructionE F) + eval (obstructionG F)) U := by
  apply detected_fourCube_of_disjoint_anchor_of_two_coveredPairs
    (q := 5) (U := U) (obstructionC F) (obstructionD F) (obstructionE F) (obstructionG F)
    (cubePairs (obstructionC F).edges (obstructionC F).base) 9 {0, 1} {0, 1}
    rfl one_ne_zero hU h9
  · exact obstruction_disjoint_posImage_nine_CD F
  · exact obstruction_zeroOne_mem_cubePairs F
  · intro r hr
    exact obstruction_disjoint_posImage_CE_of_mem_zeroOne F hr
  · exact obstruction_zeroOne_mem_cubePairs F
  · intro r hr
    exact obstruction_disjoint_posImage_CG_of_mem_zeroOne F hr

/-- On a retained set fixed between two oriented bases, terminal moved support
makes the unsigned block sums equal.  Opposite coefficients therefore cancel
without requiring the retained set to be paired-only. -/
lemma partSum_pair_eq_zero_of_fixedLabels_of_terminalMovedCancellingCouple
    {m t : ℕ} (C D : CubeTerm F m t)
    (hCD : OrientedPairedBase C D)
    (hterm : TerminalMovedSupport C.base D.base)
    (hcoeff : D.coeff = -C.coeff)
    {T : Finset (Fin m)} (hT : FixedLabels C.base D.base T)
    (σ : Equiv.Perm (Fin m)) :
    partSum (eval C + eval D) T σ = 0 := by
  have hpart := partSum_eq_of_orientedPairedBase_of_terminalMovedSupport
    (F := F) C.disjoint C.base D.base hCD.2 hterm hT σ
  have hpart' : partSum (cubeVec (F := F) C.edges C.base) T σ =
      partSum (cubeVec (F := F) D.edges D.base) T σ := by
    rw [← hCD.1]
    exact hpart
  simp only [partSum_add, eval, partSum_smul]
  rw [← hpart', hcoeff]
  ring

/-- Outside labels `8` and `9`, the identity and the terminal transposition
have the same inverse position. -/
lemma terminalPivotBase_symm_eq_of_ne_eight_of_ne_nine {r : Fin 10}
    (h8 : r ≠ 8) (h9 : r ≠ 9) :
    terminalPivotBase0.symm r = terminalPivotBase1.symm r := by
  change r = (Equiv.swap (8 : Fin 10) (9 : Fin 10)).symm r
  rw [Equiv.symm_swap]
  exact (Equiv.swap_apply_of_ne_of_ne h8 h9).symm

/-- If neither terminal label is retained, every retained label is fixed
between the first two cross-couple bases. -/
lemma obstruction_fixedLabels_CD_of_not_mem (F : Type u) [Field F]
    {U : Finset (Fin 10)} (h8 : 8 ∉ U) (h9 : 9 ∉ U) :
    FixedLabels (obstructionC F).base (obstructionD F).base U := by
  intro r hr
  change terminalPivotBase0.symm r = terminalPivotBase1.symm r
  apply terminalPivotBase_symm_eq_of_ne_eight_of_ne_nine
  · intro hr8
    subst r
    exact h8 hr
  · intro hr9
    subst r
    exact h9 hr

/-- Left composition by the label-pair exchange preserves the same fixed-label
conclusion for the second couple. -/
lemma obstruction_fixedLabels_EG_of_not_mem (F : Type u) [Field F]
    {U : Finset (Fin 10)} (h8 : 8 ∉ U) (h9 : 9 ∉ U) :
    FixedLabels (obstructionE F).base (obstructionG F).base U := by
  intro r hr
  have hs8 : crossCoupleLabelSwap.symm r ≠ 8 := by
    have hρ8 : crossCoupleLabelSwap 8 = 8 := of_decide_eq_true rfl
    intro hs
    have hval := congrArg crossCoupleLabelSwap hs
    have hr8 : r = 8 := by
      simpa only [Equiv.apply_symm_apply, hρ8] using hval
    subst r
    exact h8 hr
  have hs9 : crossCoupleLabelSwap.symm r ≠ 9 := by
    have hρ9 : crossCoupleLabelSwap 9 = 9 := of_decide_eq_true rfl
    intro hs
    have hval := congrArg crossCoupleLabelSwap hs
    have hr9 : r = 9 := by
      simpa only [Equiv.apply_symm_apply, hρ9] using hval
    subst r
    exact h9 hr
  change terminalPivotBase0.symm (crossCoupleLabelSwap.symm r) =
    terminalPivotBase1.symm (crossCoupleLabelSwap.symm r)
  exact terminalPivotBase_symm_eq_of_ne_eight_of_ne_nine hs8 hs9

/-- With neither terminal label retained, both cancelling couples and hence
the whole four-couple expansion have zero block sum. -/
lemma obstruction_partSum_eq_zero_of_not_mem_eight_of_not_mem_nine
    (F : Type u) [Field F] {U : Finset (Fin 10)}
    (h8 : 8 ∉ U) (h9 : 9 ∉ U) (σ : Equiv.Perm (Fin 10)) :
    partSum (eval (obstructionC F) + eval (obstructionD F) +
      eval (obstructionE F) + eval (obstructionG F)) U σ = 0 := by
  have hzeroCD : partSum (eval (obstructionC F) + eval (obstructionD F)) U σ = 0 :=
    partSum_pair_eq_zero_of_fixedLabels_of_terminalMovedCancellingCouple
      (obstructionC F) (obstructionD F) (obstruction_orientedCD F)
      (obstruction_terminalMoved F).1 rfl
      (obstruction_fixedLabels_CD_of_not_mem F h8 h9) σ
  have hzeroEG : partSum (eval (obstructionE F) + eval (obstructionG F)) U σ = 0 :=
    partSum_pair_eq_zero_of_fixedLabels_of_terminalMovedCancellingCouple
      (obstructionE F) (obstructionG F) (obstruction_orientedEG F)
      (obstruction_terminalMoved F).2 rfl
      (obstruction_fixedLabels_EG_of_not_mem F h8 h9) σ
  rw [show eval (obstructionC F) + eval (obstructionD F) +
    eval (obstructionE F) + eval (obstructionG F) =
    (eval (obstructionC F) + eval (obstructionD F)) +
      (eval (obstructionE F) + eval (obstructionG F)) by abel,
    partSum_add, hzeroCD, hzeroEG, add_zero]

/-- Every detected set of the explicit expansion covers its original matching. -/
lemma obstruction_pairCover_of_detected (F : Type u) [Field F] {U : Finset (Fin 10)}
    (hdet : Detected (eval (obstructionC F) + eval (obstructionD F) +
      eval (obstructionE F) + eval (obstructionG F)) U) :
    PairCover (cubePairs (obstructionC F).edges (obstructionC F).base) U := by
  have hmatch : ∀ X ∈ [obstructionC F, obstructionD F, obstructionE F, obstructionG F],
      cubePairs X.edges X.base = cubePairs (obstructionC F).edges (obstructionC F).base := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · rfl
    · exact (obstruction_commonMatching F).1.symm
    · exact (obstruction_commonMatching F).2.1.symm
    · exact (obstruction_commonMatching F).2.2.symm
  have hcoeff : ∀ X ∈ [obstructionC F, obstructionD F, obstructionE F, obstructionG F],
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

/-- Detection also forces at least one of the two terminal labels to be
retained. -/
lemma obstruction_terminalPair_nonempty_of_detected (F : Type u) [Field F]
    {U : Finset (Fin 10)}
    (hdet : Detected (eval (obstructionC F) + eval (obstructionD F) +
      eval (obstructionE F) + eval (obstructionG F)) U) :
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
  exact hσ (obstruction_partSum_eq_zero_of_not_mem_eight_of_not_mem_nine F h8 h9 σ)

/-- The four-pair matching exactly governing the cross-couple expansion. -/
def obstructionDetectingPairs : Finset (Finset (Fin 10)) :=
  insert {8, 9} terminalPivotPairs

/-- **Exact detection characterization.**  The P154 expansion detects exactly
the covers of its three cube pairs together with the terminal free pair. -/
theorem obstruction_detected_iff (F : Type u) [Field F] (U : Finset (Fin 10)) :
    Detected (eval (obstructionC F) + eval (obstructionD F) +
      eval (obstructionE F) + eval (obstructionG F)) U ↔
      PairCover obstructionDetectingPairs U := by
  constructor
  · intro hdet
    have hbase := obstruction_pairCover_of_detected F hdet
    have hfree := obstruction_terminalPair_nonempty_of_detected F hdet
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
    rcases hrpair with rfl | rfl
    · exact obstruction_detected_of_pairCover_of_mem_eight F hbase hrdata.2
    · exact obstruction_detected_of_pairCover_of_mem_nine F hbase hrdata.2

/-- The four detecting pairs are pairwise disjoint two-element sets. -/
lemma obstructionDetectingPairs_pairMatching : PairMatching obstructionDetectingPairs := by
  set_option maxRecDepth 100000 in
    unfold obstructionDetectingPairs terminalPivotPairs PairMatching
    exact of_decide_eq_true rfl

/-- Detection is exactly the one-matching cover predicate for the explicit
cross-couple expansion. -/
lemma obstruction_matchingDetected (F : Type u) [Field F] :
    MatchingDetected (eval (obstructionC F) + eval (obstructionD F) +
      eval (obstructionE F) + eval (obstructionG F)) obstructionDetectingPairs := by
  exact obstruction_detected_iff F

/-- **The P154 cross-couple obstruction is middle connected.**  Its exact
detecting matching has four pairs, so the canonical matching-cover graph theorem
applies.  No common-anchor oriented bases or terminal moved four-cube geometry
is used. -/
theorem obstruction_middleConnected (F : Type u) [Field F] :
    MiddleConnected (eval (obstructionC F) + eval (obstructionD F) +
      eval (obstructionE F) + eval (obstructionG F)) 5 (5 + 1) := by
  apply middleConnected_of_matchingDetected (hu := Nat.le_refl (5 + 1))
    obstructionDetectingPairs_pairMatching
  exact obstruction_matchingDetected F

end Zpd.PaperM2.FourCubeDisjointImageConnectivity
