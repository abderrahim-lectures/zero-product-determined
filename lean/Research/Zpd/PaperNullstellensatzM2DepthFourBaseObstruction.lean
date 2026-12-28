import Research.Zpd.PaperNullstellensatzM2SeparatorBridge

/-!
# A fixed-base obstruction to a depth-four parity separator

The four-edge matching below has depth four and is covered by `C`.  The
residual-type word has all `C`-gaps even and exact run-cover cost seven.  No
four-set is independent in both the base word and that residual-type word.
Thus one cannot fix the base word of a depth-four cube and expect the
constructive top-cube separator argument to work verbatim.  This is only an
abstract separator obstruction, not a `PartitionProp` counterexample.
-/

open scoped BigOperators

namespace Zpd.PaperM2.DepthFourBaseObstruction

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.SeparatorBridge

/-- Four disjoint adjacent edges at positions `0,2,4,6`. -/
def obstructionEdges : List (Edge 10) :=
  [topEdge (q := 5) 0, topEdge (q := 5) 1,
    topEdge (q := 5) 2, topEdge (q := 5) 3]

/-- One retained label from the left position of every edge. -/
def obstructionC : Finset (Fin 10) := {0, 2, 4, 6}

/-- The residual-type word, with `C`-gaps `0,0,2,0,4`. -/
def obstructionWord : Equiv.Perm (Fin 10) where
  toFun := ![4, 6, 3, 5, 0, 2, 1, 8, 7, 9]
  invFun := ![4, 6, 5, 2, 0, 3, 1, 8, 7, 9]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- The retained set has four labels. -/
lemma card_obstructionC : obstructionC.card = 4 := by
  unfold obstructionC
  exact of_decide_eq_true rfl

/-- The matching has depth four. -/
lemma obstructionEdges_length : obstructionEdges.length = 4 := by
  unfold obstructionEdges
  exact of_decide_eq_true rfl

/-- The four edges are pairwise disjoint. -/
lemma obstructionEdges_disjoint : DisjointEdges obstructionEdges := by
  simp only [obstructionEdges, DisjointEdges, EdgeDisjoint, topEdge, topLeft]
  exact of_decide_eq_true rfl

/-- The retained four-set covers every cube edge in the identity base word. -/
lemma edgeCover_obstructionC :
    EdgeCover obstructionEdges (1 : Equiv.Perm (Fin 10)) obstructionC := by
  unfold EdgeCover obstructionEdges obstructionC topEdge topLeft
  exact of_decide_eq_true rfl

/-- Every `C`-gap in the residual-type word is even. -/
lemma even_gapVector_obstruction :
    ∀ j : Fin (obstructionC.card + 1),
      gapVector obstructionC obstructionWord j % 2 = 0 := by
  unfold gapVector gapCard before obstructionC obstructionWord
  exact of_decide_eq_true rfl

/-- The residual-type word has maximal run-cover cost seven. -/
lemma runCoverBound_obstruction :
    runCoverBound obstructionWord obstructionC = 7 := by
  unfold runCoverBound runCoverCost obstructionC obstructionWord
  exact of_decide_eq_true rfl

/-- Its canonical odd-gap count is zero. -/
lemma oddGapCount_obstruction : oddGapCount obstructionC obstructionWord = 0 := by
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount
    obstructionWord obstructionC
  rw [runCoverBound_obstruction, card_obstructionC] at hid
  have hfinal : oddGapCount obstructionC obstructionWord = 0 := by omega
  exact hfinal

set_option maxRecDepth 1000000 in
/-- No four-set is independent in both the base word and the residual-type
word.  The finite check has only 210 candidate four-sets. -/
lemma no_common_independent_four :
    ¬ ∃ Q : Finset (Fin 10), Q.card = 4 ∧
      WordIndependent (1 : Equiv.Perm (Fin 10)) Q ∧
        WordIndependent obstructionWord Q := by
  unfold WordIndependent obstructionWord
  exact of_decide_eq_true rfl

/-- Equivalently, no allowed staircase partition isolates both words. -/
lemma no_common_isolates :
    ¬ ∃ U : Finset (Fin 10), U.card < 7 ∧
      Isolates U (1 : Equiv.Perm (Fin 10)) ∧ Isolates U obstructionWord := by
  rintro ⟨U, hU, hbase, hres⟩
  have hUle : U.card ≤ 6 := by omega
  have hsix : 6 ≤ Fintype.card (Fin 10) := by
    rw [Fintype.card_fin]
    exact of_decide_eq_true rfl
  obtain ⟨V, hUV, hVcard⟩ := Finset.exists_superset_card_eq hUle hsix
  have hVbase : Isolates V (1 : Equiv.Perm (Fin 10)) := hbase.mono hUV
  have hVres : Isolates V obstructionWord := hres.mono hUV
  have hQcard : (Vᶜ : Finset (Fin 10)).card = 4 := by
    rw [Finset.card_compl, Fintype.card_fin, hVcard]
  apply no_common_independent_four
  refine ⟨Vᶜ, hQcard, ?_, ?_⟩
  · apply wordIndependent_iff_positionCover_compl.mpr
    simpa only [compl_compl] using
      Zpd.PaperM2.SupportedParityPath.positionCover_of_isolates (q := 5) hVbase
  · apply wordIndependent_iff_positionCover_compl.mpr
    simpa only [compl_compl] using
      Zpd.PaperM2.SupportedParityPath.positionCover_of_isolates (q := 5) hVres

end Zpd.PaperM2.DepthFourBaseObstruction
