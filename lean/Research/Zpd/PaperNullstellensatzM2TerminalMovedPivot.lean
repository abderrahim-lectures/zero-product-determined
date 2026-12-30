import Research.Zpd.PaperNullstellensatzM2OrientedFreeMoveResidual

/-!
# Terminal moved pivots

The terminal-free hypothesis in P150 asks every free position to be terminal.
For comparing two support words, only positions where the two oriented bases
actually move need an order hypothesis.  This module localizes the hypothesis
to that moved support and retains every fixed label, including fixed free
labels, in the retained set.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TerminalMovedPivot

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.CubeBlockSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.RepresentationMarginals
open Zpd.PaperM2.MixedDepthCubes
open Zpd.PaperM2.RepeatedMatching
open Zpd.PaperM2.FourCubeRetainedImageSeparator
open Zpd.PaperM2.FourCubeGeometry
open Zpd.PaperM2.FourCubeSharpResidual
open Zpd.PaperM2.FourCubePairImageResidual
open Zpd.PaperM2.TerminalFreeResidual

universe u
variable {F : Type u} [Field F]

/-- A retained set is fixed by two bases when each retained label has the
same inverse position in both bases.  Paired-only sets are examples, but fixed
free labels are allowed as well. -/
def FixedLabels {m : ℕ} (w v : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) : Prop :=
  ∀ r ∈ T, w.symm r = v.symm r

/-- Every moved position occurs strictly after every fixed position.  Unlike
`TerminalFreeEdges`, this does not require an unmoved free position to lie
after the cube edges; it requires only that it precede every moved position. -/
def TerminalMovedSupport {m : ℕ} (w v : Equiv.Perm (Fin m)) : Prop :=
  ∀ i j : Fin m, w i ≠ v i → w j = v j → j.val < i.val

/-- The terminal moved-support condition is symmetric in the two bases. -/
lemma terminalMovedSupport_symm {m : ℕ} {w v : Equiv.Perm (Fin m)}
    (h : TerminalMovedSupport w v) : TerminalMovedSupport v w := by
  intro i j hi hj
  exact h i j (fun heq => hi heq.symm) hj.symm

/-- A non-paired label is outside every edge endpoint in the base word. -/
lemma free_of_not_pairedAt {m : ℕ} {l : List (Edge m)}
    (w : Equiv.Perm (Fin m)) {r : Fin m} (hr : ¬ PairedAt l w r) :
    ∀ e ∈ l, r ≠ w e.pos ∧ r ≠ w e.succ := by
  intro e he
  constructor
  · intro hpos
    exact hr ⟨e, he, Or.inl hpos⟩
  · intro hsucc
    exact hr ⟨e, he, Or.inr hsucc⟩

/-- If support-transported words put a label at different inverse positions,
then the label is free in both bases, its transported positions are its base
positions, and those base positions differ. -/
lemma transport_positions_of_symm_ne {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) (w v ρ η : Equiv.Perm (Fin m))
    (hρ : cubeVec (F := F) l w ρ ≠ 0)
    (hη : cubeVec (F := F) l v η ≠ 0)
    (hendpoint : ∀ e ∈ l, ρ e.pos = η e.pos ∧ ρ e.succ = η e.succ)
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ)
    {r : Fin m} (hr : ρ.symm r ≠ η.symm r) :
    ρ.symm r = w.symm r ∧ η.symm r = v.symm r ∧ w.symm r ≠ v.symm r := by
  have hfreeW : ¬ PairedAt l w r := by
    intro hpaired
    have hpairedρ : PairedAt l ρ r := pairedAt_of_support hl w ρ hρ hpaired
    exact hr (symm_eq_of_pairedAt_of_endpoint_eq hendpoint hpairedρ)
  have hfreeV : ¬ PairedAt l v r := by
    intro hpaired
    exact hfreeW ((pairedAt_iff_of_oriented_base w v hbase r).mpr hpaired)
  have hρpos : ρ.symm r = w.symm r :=
    support_pos_of_unpaired hl w ρ hρ (free_of_not_pairedAt w hfreeW)
  have hηpos : η.symm r = v.symm r :=
    support_pos_of_unpaired hl v η hη (free_of_not_pairedAt v hfreeV)
  refine ⟨hρpos, hηpos, ?_⟩
  intro hbasePos
  exact hr (hρpos.trans (hbasePos.trans hηpos.symm))

/-- A common inverse position in two support-transported words is fixed by
the two base words.  If the label is paired, this is an edge endpoint; if it is
free, it is literally the common inverse base position. -/
lemma base_eq_at_common_transport_position {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) (w v ρ η : Equiv.Perm (Fin m))
    (hρ : cubeVec (F := F) l w ρ ≠ 0)
    (hη : cubeVec (F := F) l v η ≠ 0)
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ)
    {r : Fin m} (hr : ρ.symm r = η.symm r) :
    w (ρ.symm r) = v (ρ.symm r) := by
  by_cases hpaired : PairedAt l w r
  · obtain ⟨e, he, hre⟩ := pairedAt_of_support hl w ρ hρ hpaired
    rcases hre with hpos | hsucc
    · have hcomm : ρ.symm r = e.pos := by
        rw [hpos, Equiv.symm_apply_apply]
      rw [hcomm]
      exact (hbase e he).1
    · have hcomm : ρ.symm r = e.succ := by
        rw [hsucc, Equiv.symm_apply_apply]
      rw [hcomm]
      exact (hbase e he).2
  · have hfreeV : ¬ PairedAt l v r := by
      intro hp
      exact hpaired ((pairedAt_iff_of_oriented_base w v hbase r).mpr hp)
    have hρpos : ρ.symm r = w.symm r :=
      support_pos_of_unpaired hl w ρ hρ (free_of_not_pairedAt w hpaired)
    have hηpos : η.symm r = v.symm r :=
      support_pos_of_unpaired hl v η hη (free_of_not_pairedAt v hfreeV)
    calc
      w (ρ.symm r) = w (w.symm r) := congrArg w hρpos
      _ = r := Equiv.apply_symm_apply w r
      _ = v (v.symm r) := (Equiv.apply_symm_apply v r).symm
      _ = v (η.symm r) := congrArg v hηpos.symm
      _ = v (ρ.symm r) := congrArg v hr.symm

/-- At a differing transported inverse position, the first base moves. -/
lemma base_moves_at_differing_transport_position {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) (w v ρ η : Equiv.Perm (Fin m))
    (hρ : cubeVec (F := F) l w ρ ≠ 0)
    (hη : cubeVec (F := F) l v η ≠ 0)
    (hendpoint : ∀ e ∈ l, ρ e.pos = η e.pos ∧ ρ e.succ = η e.succ)
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ)
    {r : Fin m} (hr : ρ.symm r ≠ η.symm r) :
    w (ρ.symm r) ≠ v (ρ.symm r) := by
  obtain ⟨hρpos, hηpos, hbasePos⟩ := transport_positions_of_symm_ne
    (F := F) hl w v ρ η hρ hη hendpoint hbase hr
  rw [hρpos]
  intro hmove
  apply hbasePos
  apply v.injective
  calc
    v (w.symm r) = w (w.symm r) := hmove.symm
    _ = r := Equiv.apply_symm_apply w r
    _ = v (v.symm r) := (Equiv.apply_symm_apply v r).symm

/-- Terminal moved support puts a common transported position before a moved
transported position. -/
lemma common_transport_position_lt_moved {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) (w v ρ η : Equiv.Perm (Fin m))
    (hρ : cubeVec (F := F) l w ρ ≠ 0)
    (hη : cubeVec (F := F) l v η ≠ 0)
    (hendpoint : ∀ e ∈ l, ρ e.pos = η e.pos ∧ ρ e.succ = η e.succ)
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ)
    (hterm : TerminalMovedSupport w v) {a b : Fin m}
    (ha : ρ.symm a = η.symm a) (hb : ρ.symm b ≠ η.symm b) :
    (ρ.symm a).val < (ρ.symm b).val := by
  exact hterm (ρ.symm b) (ρ.symm a)
    (base_moves_at_differing_transport_position (F := F)
      hl w v ρ η hρ hη hendpoint hbase hb)
    (base_eq_at_common_transport_position (F := F)
      hl w v ρ η hρ hη hbase ha)

/-- Support transport preserves every staircase comparison across the boundary
of a fixed-label retained set.  No terminal condition is imposed on unmoved
free positions. -/
theorem sameBlock_of_support_transport_of_terminalMovedSupport
    {m : ℕ} {l : List (Edge m)} (hl : DisjointEdges l)
    (w v ρ η : Equiv.Perm (Fin m))
    (hρ : cubeVec (F := F) l w ρ ≠ 0)
    (hη : cubeVec (F := F) l v η ≠ 0)
    (hendpoint : ∀ e ∈ l, ρ e.pos = η e.pos ∧ ρ e.succ = η e.succ)
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ)
    (hterm : TerminalMovedSupport w v) {T : Finset (Fin m)}
    (hT : FixedLabels w v T) : SameBlock T ρ η := by
  have hbaseSymm : ∀ e ∈ l, v e.pos = w e.pos ∧ v e.succ = w e.succ := by
    intro e he
    exact ⟨(hbase e he).1.symm, (hbase e he).2.symm⟩
  have hendpointSymm : ∀ e ∈ l, η e.pos = ρ e.pos ∧ η e.succ = ρ e.succ := by
    intro e he
    exact ⟨(hendpoint e he).1.symm, (hendpoint e he).2.symm⟩
  have htermSymm : TerminalMovedSupport v w := terminalMovedSupport_symm hterm
  apply (sameBlock_iff_incidentCompare T ρ η).mpr
  intro a b hab
  by_cases ha : ρ.symm a = η.symm a
  · by_cases hb : ρ.symm b = η.symm b
    · rw [ha, hb]
    · have hltρ : (ρ.symm a).val < (ρ.symm b).val :=
        common_transport_position_lt_moved (F := F)
          hl w v ρ η hρ hη hendpoint hbase hterm ha hb
      have hltη : (η.symm a).val < (η.symm b).val :=
        common_transport_position_lt_moved (F := F)
          hl v w η ρ hη hρ hendpointSymm hbaseSymm htermSymm ha.symm
          (fun h => hb h.symm)
      exact iff_of_true hltρ hltη
  · by_cases hb : ρ.symm b = η.symm b
    · have hltρ : (ρ.symm b).val < (ρ.symm a).val :=
        common_transport_position_lt_moved (F := F)
          hl w v ρ η hρ hη hendpoint hbase hterm hb ha
      have hltη : (η.symm b).val < (η.symm a).val :=
        common_transport_position_lt_moved (F := F)
          hl v w η ρ hη hρ hendpointSymm hbaseSymm htermSymm hb.symm
          (fun h => ha h.symm)
      exact iff_of_false (Nat.lt_asymm hltρ) (Nat.lt_asymm hltη)
    · have haT : a ∉ T := by
        intro haT
        have hpositions := transport_positions_of_symm_ne (F := F)
          hl w v ρ η hρ hη hendpoint hbase ha
        exact hpositions.2.2 (hT a haT)
      have hbT : b ∉ T := by
        intro hbT
        have hpositions := transport_positions_of_symm_ne (F := F)
          hl w v ρ η hρ hη hendpoint hbase hb
        exact hpositions.2.2 (hT b hbT)
      exact (haT (hab.resolve_right hbT)).elim

/-- A nonzero covered block sum transports with its value under terminal moved
support. -/
lemma partSum_eq_of_ne_zero_of_terminalMovedSupport
    {m : ℕ} {l : List (Edge m)} (hl : DisjointEdges l)
    (w v : Equiv.Perm (Fin m))
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ)
    (hterm : TerminalMovedSupport w v) {T : Finset (Fin m)}
    (hT : FixedLabels w v T) (hcover : EdgeCover l w T)
    {σ : Equiv.Perm (Fin m)}
    (hσ : partSum (cubeVec (F := F) l w) T σ ≠ 0) :
    partSum (cubeVec (F := F) l w) T σ =
      partSum (cubeVec (F := F) l v) T σ := by
  obtain ⟨ρ, hblock, hρ⟩ := exists_support_of_partSum_ne_zero hσ
  obtain ⟨η, hη, hendpoint, hcoeff⟩ :=
    exists_support_transport_of_orientedPairedBase hl w v ρ hρ hbase
  have hsame : SameBlock T ρ η :=
    sameBlock_of_support_transport_of_terminalMovedSupport
      hl w v ρ η hρ hη hendpoint hbase hterm hT
  have hcoverV : EdgeCover l v T := edgeCover_of_oriented_base w v hbase hcover
  calc
    partSum (cubeVec (F := F) l w) T σ = partSum (cubeVec (F := F) l w) T ρ :=
      partSum_congr _ hblock
    _ = cubeVec (F := F) l w ρ :=
      partSum_cubeVec_eq_apply_of_support hl w ρ T hcover hρ
    _ = cubeVec (F := F) l v η := hcoeff
    _ = partSum (cubeVec (F := F) l v) T η :=
      (partSum_cubeVec_eq_apply_of_support hl v η T hcoverV hη).symm
    _ = partSum (cubeVec (F := F) l v) T ρ := (partSum_congr _ hsame).symm
    _ = partSum (cubeVec (F := F) l v) T σ := (partSum_congr _ hblock).symm

/-- Literal block-sum equality on every fixed-label retained set.  Unlike the
P150 terminal-free theorem, no edge-cover premise is needed: a missed edge is
missed in both oriented bases, so both sums vanish. -/
theorem partSum_eq_of_orientedPairedBase_of_terminalMovedSupport
    {m : ℕ} {l : List (Edge m)} (hl : DisjointEdges l)
    (w v : Equiv.Perm (Fin m))
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ)
    (hterm : TerminalMovedSupport w v) {T : Finset (Fin m)}
    (hT : FixedLabels w v T) (σ : Equiv.Perm (Fin m)) :
    partSum (cubeVec (F := F) l w) T σ =
      partSum (cubeVec (F := F) l v) T σ := by
  have hTV : FixedLabels v w T := by
    intro r hr
    exact (hT r hr).symm
  have hbaseSymm : ∀ e ∈ l, v e.pos = w e.pos ∧ v e.succ = w e.succ := by
    intro e he
    exact ⟨(hbase e he).1.symm, (hbase e he).2.symm⟩
  have htermSymm : TerminalMovedSupport v w := terminalMovedSupport_symm hterm
  by_cases hcover : EdgeCover l w T
  · by_cases hw : partSum (cubeVec (F := F) l w) T σ = 0
    · by_cases hv : partSum (cubeVec (F := F) l v) T σ = 0
      · rw [hw, hv]
      · have heq := partSum_eq_of_ne_zero_of_terminalMovedSupport
          hl v w hbaseSymm htermSymm hTV
          (edgeCover_of_oriented_base w v hbase hcover) hv
        rw [hw] at heq
        exact (hv heq).elim
    · exact partSum_eq_of_ne_zero_of_terminalMovedSupport
        hl w v hbase hterm hT hcover hw
  · unfold EdgeCover at hcover
    push Not at hcover
    obtain ⟨e, he, hmiss⟩ := hcover
    have hzeroW : partSum (cubeVec (F := F) l w) T σ = 0 :=
      partSum_cubeVec_eq_zero_of_missing l hl w T e he hmiss σ
    have hmissV : v e.pos ∉ T ∧ v e.succ ∉ T := by
      have hbaseE := hbase e he
      rw [← hbaseE.1, ← hbaseE.2]
      exact hmiss
    have hzeroV : partSum (cubeVec (F := F) l v) T σ = 0 :=
      partSum_cubeVec_eq_zero_of_missing l hl v T e he hmissV σ
    rw [hzeroW, hzeroV]

/-- Every paired-only retained set is fixed by oriented paired bases. -/
lemma fixedLabels_of_pairedOnly {m : ℕ} {l : List (Edge m)}
    (w v : Equiv.Perm (Fin m))
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ)
    {T : Finset (Fin m)} (hT : PairedOnly l w T) : FixedLabels w v T := by
  intro r hr
  exact symm_eq_of_pairedAt_of_endpoint_eq hbase (hT r hr)

/-- Four oriented cubes whose moves from the distinguished cube have terminal
support.  Fixed nonterminal free positions are explicitly permitted. -/
def TerminalMovedFourGeometry {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) : Prop :=
  OrientedPairedBase C D ∧ OrientedPairedBase C E ∧ OrientedPairedBase C G ∧
    TerminalMovedSupport C.base D.base ∧ TerminalMovedSupport C.base E.base ∧
      TerminalMovedSupport C.base G.base

/-- Labels fixed between the distinguished cube and each of its three
competitors. -/
def FourFixedLabels {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (T : Finset (Fin (2 * q))) : Prop :=
  FixedLabels C.base D.base T ∧ FixedLabels C.base E.base T ∧
    FixedLabels C.base G.base T

/-- On a commonly fixed retained set, the four-cube block sum factors through
the signed coefficient sum.  There is no cardinality or edge-cover premise. -/
theorem partSum_fourCube_eq_coefficientSum_mul_of_terminalMovedGeometry {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalMovedFourGeometry C D E G)
    {T : Finset (Fin (2 * q))} (hT : FourFixedLabels C D E G T)
    (σ : Equiv.Perm (Fin (2 * q))) :
    partSum (eval C + eval D + eval E + eval G) T σ =
      (C.coeff + D.coeff + E.coeff + G.coeff) *
        partSum (cubeVec (F := F) C.edges C.base) T σ := by
  have hD := partSum_eq_of_orientedPairedBase_of_terminalMovedSupport (F := F)
    C.disjoint C.base D.base hgeom.1.2 hgeom.2.2.2.1 hT.1 σ
  have hE := partSum_eq_of_orientedPairedBase_of_terminalMovedSupport (F := F)
    C.disjoint C.base E.base hgeom.2.1.2 hgeom.2.2.2.2.1 hT.2.1 σ
  have hG := partSum_eq_of_orientedPairedBase_of_terminalMovedSupport (F := F)
    C.disjoint C.base G.base hgeom.2.2.1.2 hgeom.2.2.2.2.2 hT.2.2 σ
  have hD' : partSum (cubeVec (F := F) C.edges C.base) T σ =
      partSum (cubeVec (F := F) D.edges D.base) T σ := by
    rw [← hgeom.1.1]
    exact hD
  have hE' : partSum (cubeVec (F := F) C.edges C.base) T σ =
      partSum (cubeVec (F := F) E.edges E.base) T σ := by
    rw [← hgeom.2.1.1]
    exact hE
  have hG' : partSum (cubeVec (F := F) C.edges C.base) T σ =
      partSum (cubeVec (F := F) G.edges G.base) T σ := by
    rw [← hgeom.2.2.1.1]
    exact hG
  simp only [partSum_add, eval, partSum_smul]
  rw [← hD', ← hE', ← hG']
  ring

/-- Zero signed coefficient sum eliminates every commonly fixed block. -/
theorem partSum_fourCube_eq_zero_of_fixedLabels_of_coefficientSum_eq_zero {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalMovedFourGeometry C D E G)
    (hsum : C.coeff + D.coeff + E.coeff + G.coeff = 0)
    {T : Finset (Fin (2 * q))} (hT : FourFixedLabels C D E G T)
    (σ : Equiv.Perm (Fin (2 * q))) :
    partSum (eval C + eval D + eval E + eval G) T σ = 0 := by
  rw [partSum_fourCube_eq_coefficientSum_mul_of_terminalMovedGeometry
    C D E G hgeom hT σ, hsum, zero_mul]

/-- Detection of the zero-coefficient-sum expansion forces a retained label
whose inverse position moves in at least one competitor. -/
theorem exists_moved_of_detected_fourCube_of_terminalMovedGeometry {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalMovedFourGeometry C D E G)
    (hsum : C.coeff + D.coeff + E.coeff + G.coeff = 0)
    {T : Finset (Fin (2 * q))}
    (hdet : Detected (eval C + eval D + eval E + eval G) T) :
    ∃ r ∈ T, C.base.symm r ≠ D.base.symm r ∨
      C.base.symm r ≠ E.base.symm r ∨ C.base.symm r ≠ G.base.symm r := by
  by_contra hno
  have hD : FixedLabels C.base D.base T := by
    intro r hr
    by_contra hmove
    exact hno ⟨r, hr, Or.inl hmove⟩
  have hE : FixedLabels C.base E.base T := by
    intro r hr
    by_contra hmove
    exact hno ⟨r, hr, Or.inr (Or.inl hmove)⟩
  have hG : FixedLabels C.base G.base T := by
    intro r hr
    by_contra hmove
    exact hno ⟨r, hr, Or.inr (Or.inr hmove)⟩
  obtain ⟨σ, hσ⟩ := hdet
  exact hσ (partSum_fourCube_eq_zero_of_fixedLabels_of_coefficientSum_eq_zero
    C D E G hgeom hsum ⟨hD, hE, hG⟩ σ)

/-- A commonly fixed three-label paired cover always exists. -/
lemma exists_fourFixedLabels_cover_three {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hCD : OrientedPairedBase C D) (hCE : OrientedPairedBase C E)
    (hCG : OrientedPairedBase C G) :
    ∃ T : Finset (Fin (2 * q)), T.card = 3 ∧
      EdgeCover C.edges C.base T ∧ FourFixedLabels C D E G T := by
  obtain ⟨T, hcard, hcover, hpaired⟩ := exists_pairedOnly_cover_three C
  refine ⟨T, hcard, hcover, ?_⟩
  exact ⟨fixedLabels_of_pairedOnly C.base D.base hCD.2 hpaired,
    fixedLabels_of_pairedOnly C.base E.base hCE.2 hpaired,
    fixedLabels_of_pairedOnly C.base G.base hCG.2 hpaired⟩

/-- Higher detection forces the signed coefficient sum to vanish in terminal
moved geometry. -/
theorem coefficientSum_eq_zero_of_higherDetected_of_terminalMovedGeometry {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalMovedFourGeometry C D E G)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card) :
    C.coeff + D.coeff + E.coeff + G.coeff = 0 := by
  obtain ⟨T, hTcard, hcover, hT⟩ := exists_fourFixedLabels_cover_three
    C D E G hgeom.1 hgeom.2.1 hgeom.2.2.1
  have hbaseNe : cubeVec (F := F) C.edges C.base C.base ≠ 0 := by
    rw [cubeVec_base C.edges C.disjoint C.base]
    exact one_ne_zero
  have hCpart : partSum (cubeVec (F := F) C.edges C.base) T C.base = 1 := by
    rw [partSum_cubeVec_eq_apply_of_support C.disjoint C.base C.base T hcover hbaseNe]
    exact cubeVec_base C.edges C.disjoint C.base
  have hzero : partSum (eval C + eval D + eval E + eval G) T C.base = 0 := by
    by_contra hne
    have hgt := hhigher T ⟨C.base, hne⟩
    have hfalse : 3 < 3 := by rwa [hTcard] at hgt
    exact (Nat.lt_irrefl 3 hfalse).elim
  rw [partSum_fourCube_eq_coefficientSum_mul_of_terminalMovedGeometry
    C D E G hgeom hT C.base, hCpart, mul_one] at hzero
  exact hzero

/-- Detected sets of four oriented cubes cover their common matching. -/
theorem pairCover_of_detected_fourCube_of_orientedPairedBases {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hCD : OrientedPairedBase C D) (hCE : OrientedPairedBase C E)
    (hCG : OrientedPairedBase C G)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) {U : Finset (Fin (2 * q))}
    (hdet : Detected (eval C + eval D + eval E + eval G) U) :
    PairCover (cubePairs C.edges C.base) U := by
  have hmatch : ∀ X ∈ [C, D, E, G], cubePairs X.edges X.base =
      cubePairs C.edges C.base := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · rfl
    · exact (cubePairs_eq_of_orientedPairedBase hCD).symm
    · exact (cubePairs_eq_of_orientedPairedBase hCE).symm
    · exact (cubePairs_eq_of_orientedPairedBase hCG).symm
  have hcoeff : ∀ X ∈ [C, D, E, G], X.coeff ≠ 0 := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact hC
    · exact hD
    · exact hE
    · exact hG
  apply pairCover_of_detected_evalList_of_common_matching hmatch hcoeff
  simpa only [evalList_cons, evalList_nil, add_zero, add_assoc] using hdet

/-- Zero signed coefficient sum is sufficient for higher detection in terminal
moved geometry. -/
theorem higherDetected_of_coefficientSum_eq_zero_of_terminalMovedGeometry {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalMovedFourGeometry C D E G)
    (hsum : C.coeff + D.coeff + E.coeff + G.coeff = 0)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card := by
  intro T hdet
  have hTcover : PairCover (cubePairs C.edges C.base) T :=
    pairCover_of_detected_fourCube_of_orientedPairedBases
      C D E G hgeom.1 hgeom.2.1 hgeom.2.2.1 hC hD hE hG hdet
  by_contra hnot
  have hle : T.card ≤ 3 := Nat.le_of_not_gt hnot
  obtain ⟨S, hST, hScard, hScover⟩ :=
    Zpd.PaperM2.CubeSurvival.exists_pairCover_subset_card
      (pairMatching_cubePairs C.disjoint C.base) hTcover
  have hPcard : (cubePairs C.edges C.base).card = 3 := card_cubePairs_three C
  have hScardLe : S.card ≤ T.card := Finset.card_le_card hST
  have hthreeLe : 3 ≤ T.card := by
    rw [← hPcard, ← hScard]
    exact hScardLe
  have hTthree : T.card = 3 := Nat.le_antisymm hle hthreeLe
  have hTcardP : T.card = (cubePairs C.edges C.base).card := hTthree.trans hPcard.symm
  have hTpaired : PairedOnly C.edges C.base T :=
    pairedOnly_of_minimum_cover C hTcardP hTcover
  have hTfixed : FourFixedLabels C D E G T :=
    ⟨fixedLabels_of_pairedOnly C.base D.base hgeom.1.2 hTpaired,
      fixedLabels_of_pairedOnly C.base E.base hgeom.2.1.2 hTpaired,
      fixedLabels_of_pairedOnly C.base G.base hgeom.2.2.1.2 hTpaired⟩
  obtain ⟨σ, hσ⟩ := hdet
  exact hσ (partSum_fourCube_eq_zero_of_fixedLabels_of_coefficientSum_eq_zero
    C D E G hgeom hsum hTfixed σ)

/-- Exact higher-detection criterion for terminal moved four-cube geometry. -/
theorem higherDetected_iff_coefficientSum_eq_zero_of_terminalMovedGeometry {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalMovedFourGeometry C D E G)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    (∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card) ↔
      C.coeff + D.coeff + E.coeff + G.coeff = 0 := by
  constructor
  · exact coefficientSum_eq_zero_of_higherDetected_of_terminalMovedGeometry
      C D E G hgeom
  · intro hsum
    exact higherDetected_of_coefficientSum_eq_zero_of_terminalMovedGeometry
      C D E G hgeom hsum hC hD hE hG

/-- A free pivot detects the expansion whenever the four cubes have oriented
paired bases.  Terminality is irrelevant to this separator argument. -/
theorem detected_fourCube_of_freePivot_of_orientedPairedBases {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hCD : OrientedPairedBase C D) (hCE : OrientedPairedBase C E)
    (hCG : OrientedPairedBase C G) (hC : C.coeff ≠ 0)
    {U : Finset (Fin (2 * q))} (hUP : PairCover (cubePairs C.edges C.base) U)
    (hpivot : FourCubeFreePivot C D E G U) :
    Detected (eval C + eval D + eval E + eval G) U := by
  obtain ⟨r, hrU, hfree, hDmove, hEmove, hGmove⟩ := hpivot
  have hDsep : RetainedImageDiscrepancy C D U :=
    (retainedImageDiscrepancy_iff_free_base_move_of_orientedPairedBase
      hCD U).mpr ⟨r, hrU, hfree, hDmove⟩
  have hEsep : RetainedImageDiscrepancy C E U :=
    (retainedImageDiscrepancy_iff_free_base_move_of_orientedPairedBase
      hCE U).mpr ⟨r, hrU, hfree, hEmove⟩
  have hGsep : RetainedImageDiscrepancy C G U :=
    (retainedImageDiscrepancy_iff_free_base_move_of_orientedPairedBase
      hCG U).mpr ⟨r, hrU, hfree, hGmove⟩
  exact detected_fourCube_of_retainedImageDiscrepancies C D E G
    (cubePairs C.edges C.base) rfl
    (cubePairs_eq_of_orientedPairedBase hCD).symm
    (cubePairs_eq_of_orientedPairedBase hCE).symm
    (cubePairs_eq_of_orientedPairedBase hCG).symm hC hUP hDsep hEsep hGsep

/-- Cover-dependent free pivots prove middle connectivity using only oriented
paired bases.  The pivot cube may change from cover to cover. -/
theorem middleConnected_fourCube_of_coverDependentFreePivot_of_orientedPairedBases
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hCD : OrientedPairedBase C D) (hCE : OrientedPairedBase C E)
    (hCG : OrientedPairedBase C G)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) (a : Fin (2 * q))
    (hpivot : ∀ U : Finset (Fin (2 * q)), U.card = q →
      PairCover (cubePairs C.edges C.base) U → a ∈ U →
      FourCubeFreePivot C D E G U ∨ FourCubeFreePivot D C E G U ∨
        FourCubeFreePivot E C D G U ∨ FourCubeFreePivot G C D E U) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) := by
  have hsub : ∀ U : Finset (Fin (2 * q)), U.card = q →
      Detected (eval C + eval D + eval E + eval G) U →
        PairCover (cubePairs C.edges C.base) U := by
    intro U _hU hdet
    exact pairCover_of_detected_fourCube_of_orientedPairedBases
      C D E G hCD hCE hCG hC hD hE hG hdet
  apply Zpd.PaperM2.TwoCubeHub.middleConnected_of_pairCover_forcing_label
    (pairMatching_cubePairs C.disjoint C.base) hsub a
  intro U hUcard hUP haU
  have hDC : OrientedPairedBase D C := orientedPairedBase_symm hCD
  have hDE : OrientedPairedBase D E := orientedPairedBase_trans hDC hCE
  have hDG : OrientedPairedBase D G := orientedPairedBase_trans hDC hCG
  have hEC : OrientedPairedBase E C := orientedPairedBase_symm hCE
  have hED : OrientedPairedBase E D := orientedPairedBase_trans hEC hCD
  have hEG : OrientedPairedBase E G := orientedPairedBase_trans hEC hCG
  have hGC : OrientedPairedBase G C := orientedPairedBase_symm hCG
  have hGD : OrientedPairedBase G D := orientedPairedBase_trans hGC hCD
  have hGE : OrientedPairedBase G E := orientedPairedBase_trans hGC hCE
  rcases hpivot U hUcard hUP haU with hp | hp | hp | hp
  · exact detected_fourCube_of_freePivot_of_orientedPairedBases
      C D E G hCD hCE hCG hC hUP hp
  · have hUP' : PairCover (cubePairs D.edges D.base) U := by
      rw [← cubePairs_eq_of_orientedPairedBase hCD]
      exact hUP
    have hdet := detected_fourCube_of_freePivot_of_orientedPairedBases
      D C E G hDC hDE hDG hD hUP' hp
    have hsum : eval D + eval C + eval E + eval G =
        eval C + eval D + eval E + eval G := by abel
    rwa [hsum] at hdet
  · have hUP' : PairCover (cubePairs E.edges E.base) U := by
      rw [← cubePairs_eq_of_orientedPairedBase hCE]
      exact hUP
    have hdet := detected_fourCube_of_freePivot_of_orientedPairedBases
      E C D G hEC hED hEG hE hUP' hp
    have hsum : eval E + eval C + eval D + eval G =
        eval C + eval D + eval E + eval G := by abel
    rwa [hsum] at hdet
  · have hUP' : PairCover (cubePairs G.edges G.base) U := by
      rw [← cubePairs_eq_of_orientedPairedBase hCG]
      exact hUP
    have hdet := detected_fourCube_of_freePivot_of_orientedPairedBases
      G C D E hGC hGD hGE hG hUP' hp
    have hsum : eval G + eval C + eval D + eval E =
        eval C + eval D + eval E + eval G := by abel
    rwa [hsum] at hdet

/-- Distinct oriented paired bases have distinct global position-image
functions.  A moved position is free, so its singleton position image changes. -/
theorem not_forall_posImage_eq_of_orientedPairedBase_of_base_ne
    {m t : ℕ} {C D : CubeTerm F m t} (h : OrientedPairedBase C D)
    (hne : C.base ≠ D.base) :
    ¬ ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r := by
  intro himage
  apply hne
  apply Equiv.ext
  intro i
  by_cases hi : ∀ e ∈ C.edges, i ≠ e.pos ∧ i ≠ e.succ
  · let r : Fin m := C.base i
    have hfreeC : ∀ e ∈ C.edges, r ≠ C.base e.pos ∧ r ≠ C.base e.succ := by
      intro e he
      constructor
      · intro heq
        exact (hi e he).1 (C.base.injective heq)
      · intro heq
        exact (hi e he).2 (C.base.injective heq)
    have hnotC : ¬ PairedAt C.edges C.base r := by
      rintro ⟨e, he, hre⟩
      rcases hre with hpos | hsucc
      · exact (hfreeC e he).1 hpos
      · exact (hfreeC e he).2 hsucc
    have hpairedIff : PairedAt C.edges C.base r ↔ PairedAt D.edges D.base r := by
      rw [← h.1]
      exact pairedAt_iff_of_oriented_base C.base D.base h.2 r
    have hnotD : ¬ PairedAt D.edges D.base r := by
      intro hp
      exact hnotC (hpairedIff.mpr hp)
    have hfreeD : ∀ e ∈ D.edges, r ≠ D.base e.pos ∧ r ≠ D.base e.succ :=
      free_of_not_pairedAt D.base hnotD
    have himg := himage r
    rw [posImage_eq_of_unpaired C.disjoint C.base hfreeC,
      posImage_eq_of_unpaired D.disjoint D.base hfreeD] at himg
    have hinv : C.base.symm r = D.base.symm r := by
      apply Fin.ext
      exact Finset.singleton_inj.mp himg
    have hi' : i = D.base.symm r := by
      calc
        i = C.base.symm r := (Equiv.symm_apply_apply C.base i).symm
        _ = D.base.symm r := hinv
    calc
      C.base i = r := rfl
      _ = D.base (D.base.symm r) := (Equiv.apply_symm_apply D.base r).symm
      _ = D.base i := congrArg D.base hi'.symm
  · push Not at hi
    obtain ⟨e, he, hi⟩ := hi
    by_cases hpos : i = e.pos
    · subst i
      exact (h.2 e he).1
    · have hsucc : i = e.succ := hi hpos
      subst i
      exact (h.2 e he).2

/-! ## A sharp residual outside the P150 terminal-free class

The position `4` is free but occurs before the last edge `(5,6)`.  The four
bases move only the terminal positions `7,8,9`: they are the identity, the
last transposition, and the two three-cycles.  Thus every nonidentity moved
support is terminal, although `TerminalFreeEdges` fails at position `4`.
-/

set_option maxRecDepth 4000

/-- Three disjoint edges; position `4` is a nonterminal free position. -/
def terminalPivotEdges : List (Edge 10) :=
  [edgeOfIdx (m := 10) 0, edgeOfIdx (m := 10) 2, edgeOfIdx (m := 10) 5]

/-- The three displayed edges are pairwise disjoint. -/
theorem terminalPivotEdges_disjoint : DisjointEdges terminalPivotEdges := by
  have h02 : EdgeDisjoint (edgeOfIdx (m := 10) 0) (edgeOfIdx (m := 10) 2) := by
    left
    have h : 0 + 1 < 2 := of_decide_eq_true rfl
    exact h
  have h05 : EdgeDisjoint (edgeOfIdx (m := 10) 0) (edgeOfIdx (m := 10) 5) := by
    left
    have h : 0 + 1 < 5 := of_decide_eq_true rfl
    exact h
  have h25 : EdgeDisjoint (edgeOfIdx (m := 10) 2) (edgeOfIdx (m := 10) 5) := by
    left
    have h : 2 + 1 < 5 := of_decide_eq_true rfl
    exact h
  unfold terminalPivotEdges DisjointEdges
  refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩
  · intro f hf
    exact (List.not_mem_nil hf).elim
  · intro f hf
    have hfEq : f = edgeOfIdx (m := 10) 5 := List.mem_singleton.mp hf
    rw [hfEq]
    exact h25
  · intro f hf
    rcases List.mem_cons.mp hf with hf2 | hf5
    · rw [hf2]
      exact h02
    · have hfEq : f = edgeOfIdx (m := 10) 5 := List.mem_singleton.mp hf5
      rw [hfEq]
      exact h05

/-- Identity base. -/
def terminalPivotBase0 : Equiv.Perm (Fin 10) := Equiv.refl _

/-- Transposition of the last two terminal positions. -/
def terminalPivotBase1 : Equiv.Perm (Fin 10) := Equiv.swap 8 9

/-- A three-cycle moving every terminal position. -/
def terminalPivotBase2 : Equiv.Perm (Fin 10) :=
  Equiv.swap 7 8 * Equiv.swap 8 9

/-- The inverse three-cycle. -/
def terminalPivotBase3 : Equiv.Perm (Fin 10) :=
  Equiv.swap 8 9 * Equiv.swap 7 8

/-- A coefficient-one cube on one of the four displayed bases. -/
def terminalPivotCube (base : Equiv.Perm (Fin 10)) : CubeTerm (ZMod 2) 10 3 :=
  { coeff := 1
    edges := terminalPivotEdges
    base := base
    disjoint := terminalPivotEdges_disjoint
    length_eq := rfl }

/-- The four witness cubes. -/
def terminalPivotC0 : CubeTerm (ZMod 2) 10 3 := terminalPivotCube terminalPivotBase0
def terminalPivotC1 : CubeTerm (ZMod 2) 10 3 := terminalPivotCube terminalPivotBase1
def terminalPivotC2 : CubeTerm (ZMod 2) 10 3 := terminalPivotCube terminalPivotBase2
def terminalPivotC3 : CubeTerm (ZMod 2) 10 3 := terminalPivotCube terminalPivotBase3

/-- The common label matching of the identity-base cube. -/
def terminalPivotPairs : Finset (Finset (Fin 10)) := {{0, 1}, {2, 3}, {5, 6}}

/-- The first two cubes have oriented paired bases. -/
lemma terminalPivot_oriented01 : OrientedPairedBase terminalPivotC0 terminalPivotC1 := by
  refine ⟨rfl, ?_⟩
  change ∀ e ∈ terminalPivotEdges, terminalPivotBase0 e.pos = terminalPivotBase1 e.pos ∧
    terminalPivotBase0 e.succ = terminalPivotBase1 e.succ
  intro e he
  simp only [terminalPivotEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- The first and third cubes have oriented paired bases. -/
lemma terminalPivot_oriented02 : OrientedPairedBase terminalPivotC0 terminalPivotC2 := by
  refine ⟨rfl, ?_⟩
  change ∀ e ∈ terminalPivotEdges, terminalPivotBase0 e.pos = terminalPivotBase2 e.pos ∧
    terminalPivotBase0 e.succ = terminalPivotBase2 e.succ
  intro e he
  simp only [terminalPivotEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- The first and fourth cubes have oriented paired bases. -/
lemma terminalPivot_oriented03 : OrientedPairedBase terminalPivotC0 terminalPivotC3 := by
  refine ⟨rfl, ?_⟩
  change ∀ e ∈ terminalPivotEdges, terminalPivotBase0 e.pos = terminalPivotBase3 e.pos ∧
    terminalPivotBase0 e.succ = terminalPivotBase3 e.succ
  intro e he
  simp only [terminalPivotEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- If the fixed points of `p` are exactly the positions below `k`, then its
moved support relative to the identity is terminal. -/
lemma terminalMovedSupport_refl_of_fixed_iff_lt {m : ℕ}
    (p : Equiv.Perm (Fin m)) {k : ℕ}
    (hfixed : ∀ i, p i = i ↔ i.val < k) :
    TerminalMovedSupport (Equiv.refl _) p := by
  intro i j hi hj
  change i ≠ p i at hi
  change j = p j at hj
  have hjlt : j.val < k := (hfixed j).mp hj.symm
  have hik : k ≤ i.val := by
    by_contra hnot
    have hilt : i.val < k := Nat.lt_of_not_ge hnot
    have hpi : p i = i := (hfixed i).mpr hilt
    exact hi hpi.symm
  exact Nat.lt_of_lt_of_le hjlt hik

/-- The last transposition fixes exactly the positions below `8`. -/
lemma terminalPivotBase1_fixed_iff (i : Fin 10) :
    terminalPivotBase1 i = i ↔ i.val < 8 := by
  fin_cases i <;> exact of_decide_eq_true rfl

/-- The first three-cycle fixes exactly the positions below `7`. -/
lemma terminalPivotBase2_fixed_iff (i : Fin 10) :
    terminalPivotBase2 i = i ↔ i.val < 7 := by
  fin_cases i <;> exact of_decide_eq_true rfl

/-- The inverse three-cycle fixes exactly the positions below `7`. -/
lemma terminalPivotBase3_fixed_iff (i : Fin 10) :
    terminalPivotBase3 i = i ↔ i.val < 7 := by
  fin_cases i <;> exact of_decide_eq_true rfl

/-- The last transposition has terminal moved support. -/
lemma terminalPivot_moved01 : TerminalMovedSupport terminalPivotBase0 terminalPivotBase1 := by
  exact terminalMovedSupport_refl_of_fixed_iff_lt terminalPivotBase1
    terminalPivotBase1_fixed_iff

/-- The first three-cycle has terminal moved support. -/
lemma terminalPivot_moved02 : TerminalMovedSupport terminalPivotBase0 terminalPivotBase2 := by
  exact terminalMovedSupport_refl_of_fixed_iff_lt terminalPivotBase2
    terminalPivotBase2_fixed_iff

/-- The inverse three-cycle has terminal moved support. -/
lemma terminalPivot_moved03 : TerminalMovedSupport terminalPivotBase0 terminalPivotBase3 := by
  exact terminalMovedSupport_refl_of_fixed_iff_lt terminalPivotBase3
    terminalPivotBase3_fixed_iff

/-- The explicit four cubes realize the new geometry. -/
theorem terminalPivotGeometry : TerminalMovedFourGeometry (q := 5)
    terminalPivotC0 terminalPivotC1 terminalPivotC2 terminalPivotC3 := by
  exact ⟨terminalPivot_oriented01, terminalPivot_oriented02, terminalPivot_oriented03,
    terminalPivot_moved01, terminalPivot_moved02, terminalPivot_moved03⟩

/-- Position `4` is outside every displayed edge. -/
lemma terminalPivot_freePosition_four :
    ∀ e ∈ terminalPivotEdges, (4 : Fin 10) ≠ e.pos ∧ (4 : Fin 10) ≠ e.succ := by
  intro e he
  simp only [terminalPivotEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact of_decide_eq_true rfl

/-- The P150 terminal-free edge hypothesis fails at the fixed free position
`4`, before the edge `(5,6)`. -/
theorem not_terminalFreeEdges_terminalPivotEdges :
    ¬ TerminalFreeEdges terminalPivotEdges := by
  intro hterm
  have he : edgeOfIdx (m := 10) 5 ∈ terminalPivotEdges := by
    exact of_decide_eq_true rfl
  have hlt := hterm (edgeOfIdx (m := 10) 5) he 4
    (terminalPivot_freePosition_four)
  have hnot : ¬ (5 : ℕ) < 4 := of_decide_eq_false rfl
  exact hnot hlt.1

/-- Hence the explicit witness is outside the old four-cube geometry. -/
theorem not_terminalPivotOldGeometry : ¬ TerminalFreeFourGeometry (q := 5)
    terminalPivotC0 terminalPivotC1 terminalPivotC2 terminalPivotC3 := by
  intro hold
  exact not_terminalFreeEdges_terminalPivotEdges hold.2.2.2

/-- The four coefficient-one terms have zero signed coefficient sum. -/
lemma terminalPivotCoefficientSum :
    terminalPivotC0.coeff + terminalPivotC1.coeff + terminalPivotC2.coeff +
      terminalPivotC3.coeff = 0 := by
  exact of_decide_eq_true rfl

/-- The new scalar criterion proves higher detection for the explicit witness. -/
theorem terminalPivotHigherDetected : ∀ T : Finset (Fin 10),
    Detected (eval terminalPivotC0 + eval terminalPivotC1 + eval terminalPivotC2 +
      eval terminalPivotC3) T → 3 < T.card := by
  exact higherDetected_of_coefficientSum_eq_zero_of_terminalMovedGeometry (q := 5)
    terminalPivotC0 terminalPivotC1 terminalPivotC2 terminalPivotC3
      terminalPivotGeometry terminalPivotCoefficientSum
      one_ne_zero one_ne_zero one_ne_zero one_ne_zero

/-- Different values at one position imply different permutation bases. -/
lemma base_ne_of_apply_ne {m : ℕ} {w v : Equiv.Perm (Fin m)} {i : Fin m}
    (h : w i ≠ v i) : w ≠ v := by
  intro heq
  exact h (congrArg (fun p : Equiv.Perm (Fin m) => p i) heq)

/-- The four displayed bases are pairwise distinct. -/
lemma terminalPivot_pairwiseBaseNe :
    terminalPivotBase0 ≠ terminalPivotBase1 ∧
      terminalPivotBase0 ≠ terminalPivotBase2 ∧
      terminalPivotBase0 ≠ terminalPivotBase3 ∧
      terminalPivotBase1 ≠ terminalPivotBase2 ∧
      terminalPivotBase1 ≠ terminalPivotBase3 ∧
      terminalPivotBase2 ≠ terminalPivotBase3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply base_ne_of_apply_ne (i := 8)
    exact of_decide_eq_true rfl
  · apply base_ne_of_apply_ne (i := 7)
    exact of_decide_eq_true rfl
  · apply base_ne_of_apply_ne (i := 7)
    exact of_decide_eq_true rfl
  · apply base_ne_of_apply_ne (i := 7)
    exact of_decide_eq_true rfl
  · apply base_ne_of_apply_ne (i := 7)
    exact of_decide_eq_true rfl
  · apply base_ne_of_apply_ne (i := 7)
    exact of_decide_eq_true rfl

/-- All six pairs have different global position images. -/
theorem terminalPivot_pairwiseDistinctPosImage :
    PairwiseDistinctPosImage terminalPivotC0 terminalPivotC1 terminalPivotC2 terminalPivotC3 := by
  have h12 : OrientedPairedBase terminalPivotC1 terminalPivotC2 :=
    orientedPairedBase_trans (orientedPairedBase_symm terminalPivot_oriented01)
      terminalPivot_oriented02
  have h13 : OrientedPairedBase terminalPivotC1 terminalPivotC3 :=
    orientedPairedBase_trans (orientedPairedBase_symm terminalPivot_oriented01)
      terminalPivot_oriented03
  have h23 : OrientedPairedBase terminalPivotC2 terminalPivotC3 :=
    orientedPairedBase_trans (orientedPairedBase_symm terminalPivot_oriented02)
      terminalPivot_oriented03
  exact ⟨not_forall_posImage_eq_of_orientedPairedBase_of_base_ne
      terminalPivot_oriented01 terminalPivot_pairwiseBaseNe.1,
    not_forall_posImage_eq_of_orientedPairedBase_of_base_ne
      terminalPivot_oriented02 terminalPivot_pairwiseBaseNe.2.1,
    not_forall_posImage_eq_of_orientedPairedBase_of_base_ne
      terminalPivot_oriented03 terminalPivot_pairwiseBaseNe.2.2.1,
    not_forall_posImage_eq_of_orientedPairedBase_of_base_ne
      h12 terminalPivot_pairwiseBaseNe.2.2.2.1,
    not_forall_posImage_eq_of_orientedPairedBase_of_base_ne
      h13 terminalPivot_pairwiseBaseNe.2.2.2.2.1,
    not_forall_posImage_eq_of_orientedPairedBase_of_base_ne
      h23 terminalPivot_pairwiseBaseNe.2.2.2.2.2⟩

/-- The four cubes explicitly share one label matching. -/
theorem terminalPivotCommonMatching :
    cubePairs terminalPivotC0.edges terminalPivotC0.base =
      cubePairs terminalPivotC1.edges terminalPivotC1.base ∧
    cubePairs terminalPivotC0.edges terminalPivotC0.base =
      cubePairs terminalPivotC2.edges terminalPivotC2.base ∧
    cubePairs terminalPivotC0.edges terminalPivotC0.base =
      cubePairs terminalPivotC3.edges terminalPivotC3.base := by
  exact ⟨cubePairs_eq_of_orientedPairedBase terminalPivot_oriented01,
    cubePairs_eq_of_orientedPairedBase terminalPivot_oriented02,
    cubePairs_eq_of_orientedPairedBase terminalPivot_oriented03⟩

/-- The explicit witness satisfies the actual sharp-residual predicate. -/
theorem terminalPivotSharpResidual : FourCubeSharpResidual (q := 5)
    terminalPivotC0 terminalPivotC1 terminalPivotC2 terminalPivotC3 := by
  refine ⟨Or.inl ⟨terminalPivotCommonMatching,
    noTripleCommonPosImage_of_pairwiseDistinctPosImage (q := 5)
      terminalPivotC0 terminalPivotC1 terminalPivotC2 terminalPivotC3
        terminalPivot_pairwiseDistinctPosImage⟩,
    fun _ => terminalPivot_pairwiseDistinctPosImage⟩

/-- The identity-base matching is the displayed three-pair set. -/
lemma terminalPivotCubePairs0 :
    cubePairs terminalPivotC0.edges terminalPivotC0.base = terminalPivotPairs := by
  exact of_decide_eq_true rfl

/-- The pivot base leaves label `7` outside every generating edge. -/
lemma terminalPivotBase2_free_seven : ∀ e ∈ terminalPivotEdges,
    (7 : Fin 10) ≠ terminalPivotBase2 e.pos ∧
      (7 : Fin 10) ≠ terminalPivotBase2 e.succ := by
  intro e he
  simp only [terminalPivotEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact of_decide_eq_true rfl

/-- Retaining label `7` makes the first three-cycle a free pivot against all
three competing cubes. -/
lemma terminalPivot_freePivot_C2 {U : Finset (Fin 10)} (h7 : 7 ∈ U) :
    FourCubeFreePivot (q := 5) terminalPivotC2 terminalPivotC0 terminalPivotC1
      terminalPivotC3 U := by
  have hfree : ¬ PairedAt terminalPivotC2.edges terminalPivotC2.base 7 := by
    rintro ⟨e, he, hre⟩
    have hf := terminalPivotBase2_free_seven e he
    rcases hre with hpos | hsucc
    · exact hf.1 hpos
    · exact hf.2 hsucc
  exact ⟨7, h7, hfree, of_decide_eq_true rfl, of_decide_eq_true rfl,
    of_decide_eq_true rfl⟩

/-- An explicit middle set retaining the pivot label. -/
def terminalPivotDetectedSet : Finset (Fin 10) := {0, 2, 5, 7, 8}

/-- The explicit detected set has cardinality five. -/
lemma terminalPivotDetectedSet_card : terminalPivotDetectedSet.card = 5 := by
  exact of_decide_eq_true rfl

/-- The explicit detected set covers the common matching. -/
lemma terminalPivotDetectedSet_pairCover :
    PairCover (cubePairs terminalPivotC0.edges terminalPivotC0.base)
      terminalPivotDetectedSet := by
  rw [terminalPivotCubePairs0]
  intro p hp
  simp only [terminalPivotPairs, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, of_decide_eq_true rfl⟩
  · exact ⟨2, of_decide_eq_true rfl⟩
  · exact ⟨5, of_decide_eq_true rfl⟩

/-- Nonvacuity of the detected middle graph: the displayed five-set is
actually detected by the pivot block. -/
theorem terminalPivotDetected : Detected
    (eval terminalPivotC0 + eval terminalPivotC1 + eval terminalPivotC2 +
      eval terminalPivotC3) terminalPivotDetectedSet := by
  have h20 : OrientedPairedBase terminalPivotC2 terminalPivotC0 :=
    orientedPairedBase_symm terminalPivot_oriented02
  have h21 : OrientedPairedBase terminalPivotC2 terminalPivotC1 :=
    orientedPairedBase_trans h20 terminalPivot_oriented01
  have h23 : OrientedPairedBase terminalPivotC2 terminalPivotC3 :=
    orientedPairedBase_trans h20 terminalPivot_oriented03
  have hUP : PairCover (cubePairs terminalPivotC2.edges terminalPivotC2.base)
      terminalPivotDetectedSet := by
    rw [← terminalPivotCommonMatching.2.1]
    exact terminalPivotDetectedSet_pairCover
  have h7 : (7 : Fin 10) ∈ terminalPivotDetectedSet := of_decide_eq_true rfl
  have hdet := detected_fourCube_of_freePivot_of_orientedPairedBases (q := 5)
    terminalPivotC2 terminalPivotC0 terminalPivotC1 terminalPivotC3
      h20 h21 h23 one_ne_zero hUP (terminalPivot_freePivot_C2 h7)
  have hsum : eval terminalPivotC2 + eval terminalPivotC0 + eval terminalPivotC1 +
      eval terminalPivotC3 = eval terminalPivotC0 + eval terminalPivotC1 +
        eval terminalPivotC2 + eval terminalPivotC3 := by abel
  rwa [hsum] at hdet

/-- The sharp-residual witness is middle-connected by the free-pivot theorem. -/
theorem terminalPivotMiddleConnected : MiddleConnected
    (eval terminalPivotC0 + eval terminalPivotC1 + eval terminalPivotC2 +
      eval terminalPivotC3) 5 (5 + 1) := by
  apply middleConnected_fourCube_of_coverDependentFreePivot_of_orientedPairedBases
    (q := 5) terminalPivotC0 terminalPivotC1 terminalPivotC2 terminalPivotC3
      terminalPivot_oriented01 terminalPivot_oriented02 terminalPivot_oriented03
      one_ne_zero one_ne_zero one_ne_zero one_ne_zero 7
  intro U _hUcard _hUP h7
  exact Or.inr (Or.inr (Or.inl (terminalPivot_freePivot_C2 h7)))

/-- Packaged strict nonvacuity: an actual higher-detected, middle-connected
sharp residual in the new geometry, explicitly detected and outside the old
terminal-free geometry. -/
theorem terminalPivot_verified_sharpResidual_package :
    TerminalMovedFourGeometry (q := 5) terminalPivotC0 terminalPivotC1
      terminalPivotC2 terminalPivotC3 ∧
    ¬ TerminalFreeFourGeometry (q := 5) terminalPivotC0 terminalPivotC1
      terminalPivotC2 terminalPivotC3 ∧
    FourCubeSharpResidual (q := 5) terminalPivotC0 terminalPivotC1
      terminalPivotC2 terminalPivotC3 ∧
    Detected (eval terminalPivotC0 + eval terminalPivotC1 + eval terminalPivotC2 +
      eval terminalPivotC3) terminalPivotDetectedSet ∧
    (∀ T : Finset (Fin 10),
      Detected (eval terminalPivotC0 + eval terminalPivotC1 + eval terminalPivotC2 +
        eval terminalPivotC3) T → 3 < T.card) ∧
    MiddleConnected (eval terminalPivotC0 + eval terminalPivotC1 + eval terminalPivotC2 +
      eval terminalPivotC3) 5 (5 + 1) ∧
    terminalPivotC0.coeff + terminalPivotC1.coeff + terminalPivotC2.coeff +
      terminalPivotC3.coeff = 0 := by
  exact ⟨terminalPivotGeometry, not_terminalPivotOldGeometry, terminalPivotSharpResidual,
    terminalPivotDetected, terminalPivotHigherDetected, terminalPivotMiddleConnected,
    terminalPivotCoefficientSum⟩

end Zpd.PaperM2.TerminalMovedPivot
