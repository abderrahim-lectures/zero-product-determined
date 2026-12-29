import Research.Zpd.PaperNullstellensatzM2FourCubeRetainedImageSeparator
import Research.Zpd.PaperNullstellensatzM2FourCubeSharpResidual
import Research.Zpd.PaperNullstellensatzM2FourCubePairMatchingTransport

/-!
# Terminal-free four-cube residuals

This module isolates a signed minimum-cover mechanism in the common-matching
four-cube residual.  Two cubes have an oriented paired base when their edge
lists and the labels at every edge endpoint agree.  Their remaining bases may
move arbitrary free labels.  If all free positions are terminal, transporting
the same edge flips preserves every staircase block whose retained labels are
paired, including the sign of the contribution.

For four such cubes, higher detection is therefore exactly the condition that
their signed coefficients sum to zero.  More generally, that scalar sum is zero
iff the whole expansion vanishes on every retained set containing only paired
labels.  This is a coefficient and support theorem, not a detection-union rule.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TerminalFreeResidual

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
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

universe u
variable {F : Type u} [Field F]

/-- Every position outside the edge list occurs strictly after both endpoints
of every edge.  This is the explicit normal form in which arbitrary free-label
moves cannot change staircase gaps on a paired-only retained set. -/
def TerminalFreeEdges {m : ℕ} (l : List (Edge m)) : Prop :=
  ∀ e ∈ l, ∀ i : Fin m, (∀ f ∈ l, i ≠ f.pos ∧ i ≠ f.succ) →
    e.pos.val < i.val ∧ e.succ.val < i.val

/-- Two cubes have the same oriented paired base when they use the same edge
list and put the same label at each endpoint, in the same orientation. -/
def OrientedPairedBase {F : Type u} [Field F] {m t : ℕ}
    (C D : CubeTerm F m t) : Prop :=
  C.edges = D.edges ∧
    ∀ e ∈ C.edges, C.base e.pos = D.base e.pos ∧ C.base e.succ = D.base e.succ

/-- Oriented paired bases are symmetric. -/
lemma orientedPairedBase_symm {m t : ℕ} {C D : CubeTerm F m t}
    (h : OrientedPairedBase C D) : OrientedPairedBase D C := by
  refine ⟨h.1.symm, ?_⟩
  intro e he
  have heC : e ∈ C.edges := by rwa [h.1]
  exact ⟨(h.2 e heC).1.symm, (h.2 e heC).2.symm⟩

/-- Oriented paired bases are transitive. -/
lemma orientedPairedBase_trans {m t : ℕ} {C D E : CubeTerm F m t}
    (hCD : OrientedPairedBase C D) (hDE : OrientedPairedBase D E) :
    OrientedPairedBase C E := by
  refine ⟨hCD.1.trans hDE.1, ?_⟩
  intro e he
  have heD : e ∈ D.edges := by rwa [← hCD.1]
  exact ⟨(hCD.2 e he).1.trans (hDE.2 e heD).1,
    (hCD.2 e he).2.trans (hDE.2 e heD).2⟩

/-- An oriented paired base determines the same label matching. -/
lemma cubePairs_eq_of_orientedPairedBase {m t : ℕ} {C D : CubeTerm F m t}
    (h : OrientedPairedBase C D) :
    cubePairs C.edges C.base = cubePairs D.edges D.base := by
  unfold cubePairs
  rw [← h.1]
  apply Finset.image_congr
  intro e he
  have heList : e ∈ C.edges := List.mem_toFinset.mp he
  rw [edgeLabelPair_eq_pair, edgeLabelPair_eq_pair,
    (h.2 e heList).1, (h.2 e heList).2]

/-- A retained set is paired-only when each of its labels occurs on a cube
edge. -/
def PairedOnly {m : ℕ} (l : List (Edge m)) (w : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) : Prop :=
  ∀ r ∈ T, PairedAt l w r

/-- The coefficient of a cube at an edge-flipped base word is the exact parity
of the number of flips.  This strengthens the usual unknown-sign statement in
the form needed to compare two different free-label bases. -/
lemma cubeVec_apply_flipWord {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) (w : Equiv.Perm (Fin m)) :
    ∀ (S : List (Edge m)), (∀ e ∈ S, e ∈ l) →
      cubeVec (F := F) l w (flipWord w S) = (-1 : F) ^ S.length := by
  intro S
  induction S generalizing w with
  | nil =>
      intro _hS
      rw [flipWord, cubeVec_base l hl w]
      exact (pow_zero (-1 : F)).symm
  | cons e rest ih =>
      intro hS
      have he : e ∈ l := hS e List.mem_cons_self
      have hrest : ∀ f ∈ rest, f ∈ l :=
        fun f hf => hS f (List.mem_cons_of_mem e hf)
      have hsign := cubeVec_base_edge_eq_neg (F := F) l hl w
        (flipWord (w * edgePerm e) rest) e he
      have hih := ih (w * edgePerm e) hrest
      change cubeVec (F := F) l w (flipWord (w * edgePerm e) rest) =
        (-1 : F) ^ (e :: rest).length
      have hval : -cubeVec (F := F) l w (flipWord (w * edgePerm e) rest) =
          (-1 : F) ^ rest.length := hsign.symm.trans hih
      have hcoeff : cubeVec (F := F) l w (flipWord (w * edgePerm e) rest) =
          -(-1 : F) ^ rest.length := by
        linear_combination -hval
      rw [hcoeff]
      simp only [List.length_cons, pow_succ]
      ring

/-- Transport a support word between two oriented paired bases by flipping the
same edge slots.  The transported word is supported, agrees at every edge
position, and has exactly the same signed coefficient. -/
lemma exists_support_transport_of_orientedPairedBase {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) (w v ρ : Equiv.Perm (Fin m))
    (hρ : cubeVec (F := F) l w ρ ≠ 0)
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ) :
    ∃ η : Equiv.Perm (Fin m), cubeVec (F := F) l v η ≠ 0 ∧
      (∀ e ∈ l, ρ e.pos = η e.pos ∧ ρ e.succ = η e.succ) ∧
      cubeVec (F := F) l w ρ = cubeVec (F := F) l v η := by
  have hfree : ∀ i : Fin m, (∀ e ∈ l, i ≠ e.pos ∧ i ≠ e.succ) →
      w i = ρ i := by
    intro i hi
    exact (cubeVec_support_fixed_outside l hl w ρ hρ i hi).symm
  have hpair : ∀ e ∈ l, ({w e.pos, w e.succ} : Finset (Fin m)) =
      {ρ e.pos, ρ e.succ} := by
    intro e he
    rcases cubeVec_support_pairOrientation l hl w ρ hρ e he with
      ⟨hpos, hsucc⟩ | ⟨hpos, hsucc⟩
    · rw [hpos, hsucc]
    · rw [hpos, hsucc, Finset.pair_comm]
  let S : List (Edge m) := l.filter (fun e => decide (ρ e.pos ≠ w e.pos))
  have hSsub : ∀ e ∈ S, e ∈ l := by
    intro e he
    exact (List.mem_filter.mp he).1
  have hSnodup : S.Nodup :=
    (List.filter_sublist (p := fun e => decide (ρ e.pos ≠ w e.pos))).nodup
      (nodup_of_disjointEdges hl)
  have hρrec : flipWord w S = ρ := flipWord_reconstruct hl w ρ hfree hpair
  let η : Equiv.Perm (Fin m) := flipWord v S
  have hηcoeff : cubeVec (F := F) l v η = (-1 : F) ^ S.length := by
    dsimp only [η]
    exact cubeVec_apply_flipWord hl v S hSsub
  have hη : cubeVec (F := F) l v η ≠ 0 := by
    rw [hηcoeff]
    exact pow_ne_zero S.length (neg_ne_zero.mpr one_ne_zero)
  refine ⟨η, hη, ?_, ?_⟩
  · intro e he
    by_cases heS : e ∈ S
    · have hwflip := flipWord_apply_endpoint_of_mem hl w S hSsub hSnodup heS
      have hvflip := flipWord_apply_endpoint_of_mem hl v S hSsub hSnodup heS
      constructor
      · calc
          ρ e.pos = flipWord w S e.pos := by rw [hρrec]
          _ = w e.succ := hwflip.1
          _ = v e.succ := (hbase e he).2
          _ = η e.pos := hvflip.1.symm
      · calc
          ρ e.succ = flipWord w S e.succ := by rw [hρrec]
          _ = w e.pos := hwflip.2
          _ = v e.pos := (hbase e he).1
          _ = η e.succ := hvflip.2.symm
    · have hwfix := flipWord_apply_endpoint_of_not_mem hl w S hSsub he heS
      have hvfix := flipWord_apply_endpoint_of_not_mem hl v S hSsub he heS
      constructor
      · calc
          ρ e.pos = flipWord w S e.pos := by rw [hρrec]
          _ = w e.pos := hwfix.1
          _ = v e.pos := (hbase e he).1
          _ = η e.pos := hvfix.1.symm
      · calc
          ρ e.succ = flipWord w S e.succ := by rw [hρrec]
          _ = w e.succ := hwfix.2
          _ = v e.succ := (hbase e he).2
          _ = η e.succ := hvfix.2.symm
  · have hρcoeff : cubeVec (F := F) l w ρ = (-1 : F) ^ S.length := by
      rw [← hρrec]
      exact cubeVec_apply_flipWord hl w S hSsub
    exact hρcoeff.trans hηcoeff.symm

/-- Pairing of a label is preserved by every support word of the cube. -/
lemma pairedAt_of_support {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) (w ρ : Equiv.Perm (Fin m))
    (hρ : cubeVec (F := F) l w ρ ≠ 0) {r : Fin m}
    (hr : PairedAt l w r) : PairedAt l ρ r := by
  obtain ⟨e, he, hre⟩ := hr
  have hor := cubeVec_support_pairOrientation l hl w ρ hρ e he
  rcases hre with rfl | rfl <;> rcases hor with ⟨hpos, hsucc⟩ | ⟨hpos, hsucc⟩
  · exact ⟨e, he, Or.inl hpos.symm⟩
  · exact ⟨e, he, Or.inr hsucc.symm⟩
  · exact ⟨e, he, Or.inr hsucc.symm⟩
  · exact ⟨e, he, Or.inl hpos.symm⟩

/-- Pairing is also preserved when two words agree at every edge endpoint. -/
lemma pairedAt_of_endpoint_eq {m : ℕ} {l : List (Edge m)}
    {ρ η : Equiv.Perm (Fin m)} {r : Fin m}
    (hendpoint : ∀ e ∈ l, ρ e.pos = η e.pos ∧ ρ e.succ = η e.succ)
    (hr : PairedAt l ρ r) : PairedAt l η r := by
  obtain ⟨e, he, hre⟩ := hr
  rcases hre with rfl | rfl
  · exact ⟨e, he, Or.inl (hendpoint e he).1⟩
  · exact ⟨e, he, Or.inr (hendpoint e he).2⟩

/-- If two words agree at every edge endpoint, every paired label has the same
inverse position in both words. -/
lemma symm_eq_of_pairedAt_of_endpoint_eq {m : ℕ} {l : List (Edge m)}
    {ρ η : Equiv.Perm (Fin m)} {r : Fin m}
    (hendpoint : ∀ e ∈ l, ρ e.pos = η e.pos ∧ ρ e.succ = η e.succ)
    (hr : PairedAt l ρ r) : ρ.symm r = η.symm r := by
  obtain ⟨e, he, hre⟩ := hr
  rcases hre with rfl | rfl
  · calc
      ρ.symm (ρ e.pos) = e.pos := Equiv.symm_apply_apply ρ e.pos
      _ = η.symm (η e.pos) := (Equiv.symm_apply_apply η e.pos).symm
      _ = η.symm (ρ e.pos) := congrArg η.symm (hendpoint e he).1.symm
  · calc
      ρ.symm (ρ e.succ) = e.succ := Equiv.symm_apply_apply ρ e.succ
      _ = η.symm (η e.succ) := (Equiv.symm_apply_apply η e.succ).symm
      _ = η.symm (ρ e.succ) := congrArg η.symm (hendpoint e he).2.symm

/-- The inverse position of an unpaired label lies outside every edge. -/
lemma symm_outside_of_not_pairedAt {m : ℕ} {l : List (Edge m)}
    (w : Equiv.Perm (Fin m)) {r : Fin m} (hr : ¬ PairedAt l w r) :
    ∀ e ∈ l, w.symm r ≠ e.pos ∧ w.symm r ≠ e.succ := by
  intro e he
  constructor
  · intro hpos
    apply hr
    refine ⟨e, he, Or.inl ?_⟩
    have hval := congrArg w hpos
    rw [Equiv.apply_symm_apply] at hval
    exact hval
  · intro hsucc
    apply hr
    refine ⟨e, he, Or.inr ?_⟩
    have hval := congrArg w hsucc
    rw [Equiv.apply_symm_apply] at hval
    exact hval

/-- In terminal-free geometry, every paired label precedes every unpaired
label in every support word. -/
lemma paired_lt_free_of_support {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) (w ρ : Equiv.Perm (Fin m))
    (hρ : cubeVec (F := F) l w ρ ≠ 0) (hterm : TerminalFreeEdges l)
    {a b : Fin m} (ha : PairedAt l w a) (hb : ¬ PairedAt l w b) :
    (ρ.symm a).val < (ρ.symm b).val := by
  have haρ : PairedAt l ρ a := pairedAt_of_support hl w ρ hρ ha
  obtain ⟨e, he, hae⟩ := haρ
  have hfree : ∀ f ∈ l, b ≠ w f.pos ∧ b ≠ w f.succ := by
    intro f hf
    constructor
    · intro hbf
      exact hb ⟨f, hf, Or.inl hbf⟩
    · intro hbf
      exact hb ⟨f, hf, Or.inr hbf⟩
  have hbpos : ρ.symm b = w.symm b :=
    support_pos_of_unpaired hl w ρ hρ hfree
  have hout := symm_outside_of_not_pairedAt w hb
  rcases hae with rfl | rfl
  · rw [hbpos, Equiv.symm_apply_apply]
    exact (hterm e he (w.symm b) hout).1
  · rw [hbpos, Equiv.symm_apply_apply]
    exact (hterm e he (w.symm b) hout).2

/-- Oriented paired bases have the same paired and free labels. -/
lemma pairedAt_iff_of_oriented_base {m : ℕ} {l : List (Edge m)}
    (w v : Equiv.Perm (Fin m))
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ)
    (r : Fin m) : PairedAt l w r ↔ PairedAt l v r := by
  constructor
  · intro h
    obtain ⟨e, he, hre⟩ := h
    rcases hre with rfl | rfl
    · exact ⟨e, he, Or.inl (hbase e he).1⟩
    · exact ⟨e, he, Or.inr (hbase e he).2⟩
  · intro h
    obtain ⟨e, he, hre⟩ := h
    rcases hre with rfl | rfl
    · exact ⟨e, he, Or.inl (hbase e he).1.symm⟩
    · exact ⟨e, he, Or.inr (hbase e he).2.symm⟩

/-- Transporting a support word by the same edge flips preserves every
staircase block on a paired-only retained set. -/
lemma sameBlock_of_support_transport_of_terminalFreeEdges {m : ℕ}
    {l : List (Edge m)} (hl : DisjointEdges l) (w v ρ η : Equiv.Perm (Fin m))
    (hρ : cubeVec (F := F) l w ρ ≠ 0) (hη : cubeVec (F := F) l v η ≠ 0)
    (hendpoint : ∀ e ∈ l, ρ e.pos = η e.pos ∧ ρ e.succ = η e.succ)
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ)
    (hterm : TerminalFreeEdges l) {T : Finset (Fin m)}
    (hT : PairedOnly l w T) : SameBlock T ρ η := by
  apply (sameBlock_iff_incidentCompare T ρ η).mpr
  intro a b hab
  by_cases haT : a ∈ T
  · have haW : PairedAt l w a := hT a haT
    have haV : PairedAt l v a := (pairedAt_iff_of_oriented_base w v hbase a).mp haW
    have haρ : PairedAt l ρ a := pairedAt_of_support hl w ρ hρ haW
    by_cases hbW : PairedAt l w b
    · have hbρ : PairedAt l ρ b := pairedAt_of_support hl w ρ hρ hbW
      rw [symm_eq_of_pairedAt_of_endpoint_eq hendpoint haρ,
        symm_eq_of_pairedAt_of_endpoint_eq hendpoint hbρ]
    · have hbV : ¬ PairedAt l v b := by
        intro hb
        exact hbW ((pairedAt_iff_of_oriented_base w v hbase b).mpr hb)
      have hρlt := paired_lt_free_of_support hl w ρ hρ hterm haW hbW
      have hηlt := paired_lt_free_of_support hl v η hη hterm haV hbV
      exact iff_of_true hρlt hηlt
  · have hbT : b ∈ T := hab.resolve_left haT
    have hbW : PairedAt l w b := hT b hbT
    by_cases haW : PairedAt l w a
    · have haρ : PairedAt l ρ a := pairedAt_of_support hl w ρ hρ haW
      have hbρ : PairedAt l ρ b := pairedAt_of_support hl w ρ hρ hbW
      rw [symm_eq_of_pairedAt_of_endpoint_eq hendpoint haρ,
        symm_eq_of_pairedAt_of_endpoint_eq hendpoint hbρ]
    · have hbV : PairedAt l v b := (pairedAt_iff_of_oriented_base w v hbase b).mp hbW
      have haV : ¬ PairedAt l v a := by
        intro ha
        exact haW ((pairedAt_iff_of_oriented_base w v hbase a).mpr ha)
      have hρgt := paired_lt_free_of_support hl w ρ hρ hterm hbW haW
      have hηgt := paired_lt_free_of_support hl v η hη hterm hbV haV
      exact iff_of_false (Nat.lt_asymm hρgt) (Nat.lt_asymm hηgt)

/-- Edge coverage transfers between oriented paired bases. -/
lemma edgeCover_of_oriented_base {m : ℕ} {l : List (Edge m)}
    (w v : Equiv.Perm (Fin m))
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ)
    {T : Finset (Fin m)} (hT : EdgeCover l w T) : EdgeCover l v T := by
  intro e he
  rcases hT e he with hpos | hsucc
  · exact Or.inl ((hbase e he).1 ▸ hpos)
  · exact Or.inr ((hbase e he).2 ▸ hsucc)

/-- A nonzero block sum transports with its value between oriented paired
bases. -/
lemma partSum_eq_of_ne_zero_of_orientedPairedBase_of_terminalFreeEdges
    {m : ℕ} {l : List (Edge m)} (hl : DisjointEdges l)
    (w v : Equiv.Perm (Fin m))
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ)
    (hterm : TerminalFreeEdges l) {T : Finset (Fin m)}
    (hT : PairedOnly l w T) (hcover : EdgeCover l w T)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (cubeVec (F := F) l w) T σ ≠ 0) :
    partSum (cubeVec (F := F) l w) T σ = partSum (cubeVec (F := F) l v) T σ := by
  obtain ⟨ρ, hblock, hρ⟩ := exists_support_of_partSum_ne_zero hσ
  obtain ⟨η, hη, hendpoint, hcoeff⟩ :=
    exists_support_transport_of_orientedPairedBase hl w v ρ hρ hbase
  have hsame : SameBlock T ρ η := sameBlock_of_support_transport_of_terminalFreeEdges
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

/-- Literal block-sum equality on every paired-only retained set in
terminal-free oriented geometry. -/
theorem partSum_eq_of_orientedPairedBase_of_terminalFreeEdges
    {m : ℕ} {l : List (Edge m)} (hl : DisjointEdges l)
    (w v : Equiv.Perm (Fin m))
    (hbase : ∀ e ∈ l, w e.pos = v e.pos ∧ w e.succ = v e.succ)
    (hterm : TerminalFreeEdges l) {T : Finset (Fin m)}
    (hT : PairedOnly l w T) (hcover : EdgeCover l w T)
    (σ : Equiv.Perm (Fin m)) :
    partSum (cubeVec (F := F) l w) T σ = partSum (cubeVec (F := F) l v) T σ := by
  have hTV : PairedOnly l v T := by
    intro r hr
    exact (pairedAt_iff_of_oriented_base w v hbase r).mp (hT r hr)
  have hbaseSymm : ∀ e ∈ l, v e.pos = w e.pos ∧ v e.succ = w e.succ := by
    intro e he
    exact ⟨(hbase e he).1.symm, (hbase e he).2.symm⟩
  by_cases hw : partSum (cubeVec (F := F) l w) T σ = 0
  · by_cases hv : partSum (cubeVec (F := F) l v) T σ = 0
    · rw [hw, hv]
    · have heq := partSum_eq_of_ne_zero_of_orientedPairedBase_of_terminalFreeEdges
        hl v w hbaseSymm hterm hTV (edgeCover_of_oriented_base w v hbase hcover) hv
      rw [hw] at heq
      exact (hv heq).elim
  · exact partSum_eq_of_ne_zero_of_orientedPairedBase_of_terminalFreeEdges
      hl w v hbase hterm hT hcover hw

/-- The common geometry used for the four-cube coefficient theorem.  All
three alternatives have the same oriented paired base as `C`, with arbitrary
moves confined to terminal free positions. -/
def TerminalFreeFourGeometry {q : ℕ} (C D E G : CubeTerm F (2 * q) 3) : Prop :=
  OrientedPairedBase C D ∧ OrientedPairedBase C E ∧ OrientedPairedBase C G ∧
    TerminalFreeEdges C.edges

/-- The four-cube block sum factors as the sum of the four signed coefficients
times any one constituent's block sum on a covered paired-only set. -/
theorem partSum_fourCube_eq_coefficientSum_mul_of_terminalFreeGeometry {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalFreeFourGeometry C D E G) {T : Finset (Fin (2 * q))}
    (hT : PairedOnly C.edges C.base T) (hcover : EdgeCover C.edges C.base T)
    (σ : Equiv.Perm (Fin (2 * q))) :
    partSum (eval C + eval D + eval E + eval G) T σ =
      (C.coeff + D.coeff + E.coeff + G.coeff) *
        partSum (cubeVec (F := F) C.edges C.base) T σ := by
  have hD := partSum_eq_of_orientedPairedBase_of_terminalFreeEdges (F := F)
    C.disjoint C.base D.base hgeom.1.2 hgeom.2.2.2 hT hcover σ
  have hE := partSum_eq_of_orientedPairedBase_of_terminalFreeEdges (F := F)
    C.disjoint C.base E.base hgeom.2.1.2 hgeom.2.2.2 hT hcover σ
  have hG := partSum_eq_of_orientedPairedBase_of_terminalFreeEdges (F := F)
    C.disjoint C.base G.base hgeom.2.2.1.2 hgeom.2.2.2 hT hcover σ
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

/-- Zero total signed coefficient makes every block on a paired-only retained
set vanish, with no cardinality restriction on that set. -/
theorem partSum_fourCube_eq_zero_of_pairedOnly_of_coefficientSum_eq_zero {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalFreeFourGeometry C D E G)
    (hsum : C.coeff + D.coeff + E.coeff + G.coeff = 0)
    {T : Finset (Fin (2 * q))} (hT : PairedOnly C.edges C.base T)
    (σ : Equiv.Perm (Fin (2 * q))) :
    partSum (eval C + eval D + eval E + eval G) T σ = 0 := by
  by_cases hcover : EdgeCover C.edges C.base T
  · rw [partSum_fourCube_eq_coefficientSum_mul_of_terminalFreeGeometry
      C D E G hgeom hT hcover σ, hsum, zero_mul]
  · unfold EdgeCover at hcover
    push Not at hcover
    obtain ⟨e, he, hmiss⟩ := hcover
    have hzeroC : partSum (cubeVec (F := F) C.edges C.base) T σ = 0 :=
      partSum_cubeVec_eq_zero_of_missing C.edges C.disjoint C.base T e he hmiss σ
    have hmissD : D.base e.pos ∉ T ∧ D.base e.succ ∉ T := by
      have hbase := hgeom.1.2 e he
      rw [← hbase.1, ← hbase.2]
      exact hmiss
    have hzeroD : partSum (cubeVec (F := F) D.edges D.base) T σ = 0 :=
      partSum_cubeVec_eq_zero_of_missing D.edges D.disjoint D.base T e
        (by rwa [← hgeom.1.1]) hmissD σ
    have hmissE : E.base e.pos ∉ T ∧ E.base e.succ ∉ T := by
      have hbase := hgeom.2.1.2 e he
      rw [← hbase.1, ← hbase.2]
      exact hmiss
    have hzeroE : partSum (cubeVec (F := F) E.edges E.base) T σ = 0 :=
      partSum_cubeVec_eq_zero_of_missing E.edges E.disjoint E.base T e
        (by rwa [← hgeom.2.1.1]) hmissE σ
    have hmissG : G.base e.pos ∉ T ∧ G.base e.succ ∉ T := by
      have hbase := hgeom.2.2.1.2 e he
      rw [← hbase.1, ← hbase.2]
      exact hmiss
    have hzeroG : partSum (cubeVec (F := F) G.edges G.base) T σ = 0 :=
      partSum_cubeVec_eq_zero_of_missing G.edges G.disjoint G.base T e
        (by rwa [← hgeom.2.2.1.1]) hmissG σ
    simp only [partSum_add, eval, partSum_smul, hzeroC, hzeroD, hzeroE, hzeroG,
      mul_zero, add_zero]

/-- Detection of the zero-coefficient-sum expansion forces a retained free
label. -/
theorem exists_free_of_detected_fourCube_of_terminalFreeGeometry {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalFreeFourGeometry C D E G)
    (hsum : C.coeff + D.coeff + E.coeff + G.coeff = 0)
    {T : Finset (Fin (2 * q))}
    (hdet : Detected (eval C + eval D + eval E + eval G) T) :
    ∃ r ∈ T, ¬ PairedAt C.edges C.base r := by
  by_contra hno
  push Not at hno
  have hT : PairedOnly C.edges C.base T := by
    intro r hr
    exact hno r hr
  obtain ⟨σ, hσ⟩ := hdet
  exact hσ (partSum_fourCube_eq_zero_of_pairedOnly_of_coefficientSum_eq_zero
    C D E G hgeom hsum hT σ)

/-- A canonical three-label minimum transversal consists entirely of paired
labels and covers every edge. -/
lemma exists_pairedOnly_cover_three {q : ℕ} (C : CubeTerm F (2 * q) 3) :
    ∃ T : Finset (Fin (2 * q)), T.card = 3 ∧ EdgeCover C.edges C.base T ∧
      PairedOnly C.edges C.base T := by
  let P : Finset (Finset (Fin (2 * q))) := cubePairs C.edges C.base
  have hP : PairMatching P := by
    dsimp only [P]
    exact pairMatching_cubePairs C.disjoint C.base
  have hPcard : P.card = 3 := by
    dsimp only [P]
    exact card_cubePairs_three C
  let x : Fin 3 → Bool := fun _ => false
  let T : Finset (Fin (2 * q)) := choiceSet (matchingEndpoints P hP hPcard) x
  have hTcard : T.card = 3 := by
    dsimp only [T]
    exact choiceSet_card P hP hPcard x
  have hTcoverP : PairCover P T := by
    dsimp only [T]
    exact pairCover_choiceSet_self P hP hPcard x
  have hcover : EdgeCover C.edges C.base T := by
    apply Zpd.PaperM2.TwoCubeCancellation.edgeCover_of_pairCover_cubePairs
    exact hTcoverP
  refine ⟨T, hTcard, hcover, ?_⟩
  intro r hr
  obtain ⟨i, rfl⟩ := mem_choiceSet_iff.mp hr
  have hpoint := matchingEndpoints_mem P hP hPcard i (x i)
  have hp : threePairs P hPcard i ∈ cubePairs C.edges C.base :=
    threePairs_mem P hPcard i
  obtain ⟨e, he, hpair⟩ := mem_cubePairs.mp hp
  have hrpair : matchingEndpoints P hP hPcard i (x i) ∈ edgeLabelPair C.base e := by
    rw [← hpair]
    exact hpoint
  rw [edgeLabelPair_eq_pair] at hrpair
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrpair
  exact ⟨e, he, hrpair⟩

/-- The signed coefficients sum to zero exactly when no paired-only retained
set detects the expansion. -/
theorem coefficientSum_eq_zero_iff_not_detected_pairedOnly {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalFreeFourGeometry C D E G) :
    C.coeff + D.coeff + E.coeff + G.coeff = 0 ↔
      ∀ T : Finset (Fin (2 * q)), PairedOnly C.edges C.base T →
        ¬ Detected (eval C + eval D + eval E + eval G) T := by
  constructor
  · intro hsum T hT hdet
    obtain ⟨σ, hσ⟩ := hdet
    exact hσ (partSum_fourCube_eq_zero_of_pairedOnly_of_coefficientSum_eq_zero
      C D E G hgeom hsum hT σ)
  · intro hno
    obtain ⟨T, hTcard, hcover, hT⟩ := exists_pairedOnly_cover_three C
    have hbaseNe : cubeVec (F := F) C.edges C.base C.base ≠ 0 := by
      rw [cubeVec_base C.edges C.disjoint C.base]
      exact one_ne_zero
    have hCpart : partSum (cubeVec (F := F) C.edges C.base) T C.base = 1 := by
      rw [partSum_cubeVec_eq_apply_of_support C.disjoint C.base C.base T hcover hbaseNe]
      exact cubeVec_base C.edges C.disjoint C.base
    have hzero : partSum (eval C + eval D + eval E + eval G) T C.base = 0 := by
      by_contra hne
      exact hno T hT ⟨C.base, hne⟩
    rw [partSum_fourCube_eq_coefficientSum_mul_of_terminalFreeGeometry
      C D E G hgeom hT hcover C.base, hCpart, mul_one] at hzero
    exact hzero

/-- Higher detection at depth three forces the new exact scalar relation. -/
theorem coefficientSum_eq_zero_of_higherDetected_of_terminalFreeGeometry {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalFreeFourGeometry C D E G)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card) :
    C.coeff + D.coeff + E.coeff + G.coeff = 0 := by
  obtain ⟨T, hTcard, hcover, hT⟩ := exists_pairedOnly_cover_three C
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
  rw [partSum_fourCube_eq_coefficientSum_mul_of_terminalFreeGeometry
    C D E G hgeom hT hcover C.base, hCpart, mul_one] at hzero
  exact hzero

/-- Every minimum transversal of the three-pair cube matching is paired-only. -/
lemma pairedOnly_of_minimum_cover {q : ℕ} (C : CubeTerm F (2 * q) 3)
    {T : Finset (Fin (2 * q))}
    (hTcard : T.card = (cubePairs C.edges C.base).card)
    (hTcover : PairCover (cubePairs C.edges C.base) T) :
    PairedOnly C.edges C.base T := by
  let P : Finset (Finset (Fin (2 * q))) := cubePairs C.edges C.base
  have hP : PairMatching P := pairMatching_cubePairs C.disjoint C.base
  have hPcard : P.card = 3 := card_cubePairs_three C
  obtain ⟨x, rfl⟩ := exists_choiceSet_eq_of_min_cover P hP hPcard hTcard hTcover
  intro r hr
  obtain ⟨i, rfl⟩ := mem_choiceSet_iff.mp hr
  have hpoint := matchingEndpoints_mem P hP hPcard i (x i)
  have hp : threePairs P hPcard i ∈ cubePairs C.edges C.base :=
    threePairs_mem P hPcard i
  obtain ⟨e, he, hpair⟩ := mem_cubePairs.mp hp
  have hrpair : matchingEndpoints P hP hPcard i (x i) ∈ edgeLabelPair C.base e := by
    rw [← hpair]
    exact hpoint
  rw [edgeLabelPair_eq_pair] at hrpair
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrpair
  exact ⟨e, he, hrpair⟩

/-- In terminal oriented geometry, the zero coefficient sum is sufficient for
higher detection.  A detected set of cardinality at most three would be a
minimum paired cover, where the preceding block-vanishing theorem applies. -/
theorem higherDetected_of_coefficientSum_eq_zero_of_terminalFreeGeometry {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalFreeFourGeometry C D E G)
    (hsum : C.coeff + D.coeff + E.coeff + G.coeff = 0)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card := by
  have hmatch : ∀ X ∈ [C, D, E, G], cubePairs X.edges X.base =
      cubePairs C.edges C.base := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · rfl
    · exact (cubePairs_eq_of_orientedPairedBase hgeom.1).symm
    · exact (cubePairs_eq_of_orientedPairedBase hgeom.2.1).symm
    · exact (cubePairs_eq_of_orientedPairedBase hgeom.2.2.1).symm
  have hcoeff : ∀ X ∈ [C, D, E, G], X.coeff ≠ 0 := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact hC
    · exact hD
    · exact hE
    · exact hG
  intro T hdet
  have hdetList : Detected (evalList [C, D, E, G]) T := by
    simpa only [evalList_cons, evalList_nil, add_zero, add_assoc] using hdet
  have hTcover : PairCover (cubePairs C.edges C.base) T :=
    pairCover_of_detected_evalList_of_common_matching hmatch hcoeff hdetList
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
  obtain ⟨σ, hσ⟩ := hdet
  exact hσ (partSum_fourCube_eq_zero_of_pairedOnly_of_coefficientSum_eq_zero
    C D E G hgeom hsum hTpaired σ)

/-- **Exact terminal-free higher-detection criterion.**  Four nonzero signed
cubes in this geometry are higher-detected iff their coefficients cancel. -/
theorem higherDetected_iff_coefficientSum_eq_zero_of_terminalFreeGeometry {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalFreeFourGeometry C D E G)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    (∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card) ↔
      C.coeff + D.coeff + E.coeff + G.coeff = 0 := by
  constructor
  · exact coefficientSum_eq_zero_of_higherDetected_of_terminalFreeGeometry C D E G hgeom
  · intro hsum
    exact higherDetected_of_coefficientSum_eq_zero_of_terminalFreeGeometry
      C D E G hgeom hsum hC hD hE hG

/-- Oriented paired bases have identical position images at every paired
label. -/
lemma posImage_eq_of_paired_of_orientedPairedBase {m t : ℕ}
    {C D : CubeTerm F m t} (h : OrientedPairedBase C D) {r : Fin m}
    (hr : PairedAt C.edges C.base r) :
    posImage (F := F) C.edges C.base r = posImage (F := F) D.edges D.base r := by
  obtain ⟨e, he, hre⟩ := hr
  have heD : e ∈ D.edges := by rwa [← h.1]
  have hreD : r = D.base e.pos ∨ r = D.base e.succ := by
    rcases hre with hpos | hsucc
    · exact Or.inl (hpos.trans (h.2 e he).1)
    · exact Or.inr (hsucc.trans (h.2 e he).2)
  rw [posImage_eq_of_paired C.disjoint C.base he hre,
    posImage_eq_of_paired D.disjoint D.base heD hreD]

/-- **Free-label discrepancy normal form.**  In oriented paired geometry, a
retained-image discrepancy is exactly a retained free label whose base
position moves.  Mate retention is therefore automatic. -/
theorem retainedImageDiscrepancy_iff_free_base_move_of_orientedPairedBase
    {m t : ℕ} {C D : CubeTerm F m t} (h : OrientedPairedBase C D)
    (U : Finset (Fin m)) :
    RetainedImageDiscrepancy C D U ↔
      ∃ r ∈ U, ¬ PairedAt C.edges C.base r ∧ C.base.symm r ≠ D.base.symm r := by
  have hfree_iff (r : Fin m) : PairedAt C.edges C.base r ↔ PairedAt D.edges D.base r := by
    rw [← h.1]
    exact pairedAt_iff_of_oriented_base C.base D.base h.2 r
  constructor
  · rintro ⟨r, hrU, _hmate, hne⟩
    by_cases hp : PairedAt C.edges C.base r
    · exact (hne (posImage_eq_of_paired_of_orientedPairedBase h hp)).elim
    · refine ⟨r, hrU, hp, ?_⟩
      have hfreeC : ∀ e ∈ C.edges, r ≠ C.base e.pos ∧ r ≠ C.base e.succ := by
        intro e he
        constructor
        · intro hpos
          exact hp ⟨e, he, Or.inl hpos⟩
        · intro hsucc
          exact hp ⟨e, he, Or.inr hsucc⟩
      have hfreeD : ∀ e ∈ D.edges, r ≠ D.base e.pos ∧ r ≠ D.base e.succ := by
        intro e he
        constructor
        · intro hpos
          exact hp ((hfree_iff r).mpr ⟨e, he, Or.inl hpos⟩)
        · intro hsucc
          exact hp ((hfree_iff r).mpr ⟨e, he, Or.inr hsucc⟩)
      intro heq
      apply hne
      rw [posImage_eq_of_unpaired C.disjoint C.base hfreeC,
        posImage_eq_of_unpaired D.disjoint D.base hfreeD, heq]
  · rintro ⟨r, hrU, hp, hmove⟩
    have hfreeC : ∀ e ∈ C.edges, r ≠ C.base e.pos ∧ r ≠ C.base e.succ := by
      intro e he
      constructor
      · intro hpos
        exact hp ⟨e, he, Or.inl hpos⟩
      · intro hsucc
        exact hp ⟨e, he, Or.inr hsucc⟩
    have hfreeD : ∀ e ∈ D.edges, r ≠ D.base e.pos ∧ r ≠ D.base e.succ := by
      intro e he
      constructor
      · intro hpos
        exact hp ((hfree_iff r).mpr ⟨e, he, Or.inl hpos⟩)
      · intro hsucc
        exact hp ((hfree_iff r).mpr ⟨e, he, Or.inr hsucc⟩)
    refine ⟨r, hrU, ?_, ?_⟩
    · intro e he hre
      exact (hp ⟨e, he, hre⟩).elim
    · rw [posImage_eq_of_unpaired C.disjoint C.base hfreeC,
        posImage_eq_of_unpaired D.disjoint D.base hfreeD]
      intro himg
      apply hmove
      apply Fin.ext
      exact Finset.singleton_inj.mp himg

/-- A free pivot is a retained free label at which the distinguished cube's
base position differs from every competing base position. -/
def FourCubeFreePivot {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (U : Finset (Fin (2 * q))) : Prop :=
  ∃ r ∈ U, ¬ PairedAt C.edges C.base r ∧
    C.base.symm r ≠ D.base.symm r ∧ C.base.symm r ≠ E.base.symm r ∧
      C.base.symm r ≠ G.base.symm r

/-- A free pivot supplies all three retained-image separators and hence a
nonzero surviving block on every common-matching cover. -/
theorem detected_fourCube_of_freePivot_of_terminalFreeGeometry {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalFreeFourGeometry C D E G) (hC : C.coeff ≠ 0)
    {U : Finset (Fin (2 * q))} (hUP : PairCover (cubePairs C.edges C.base) U)
    (hpivot : FourCubeFreePivot C D E G U) :
    Detected (eval C + eval D + eval E + eval G) U := by
  obtain ⟨r, hrU, hfree, hDmove, hEmove, hGmove⟩ := hpivot
  have hDsep : RetainedImageDiscrepancy C D U :=
    (retainedImageDiscrepancy_iff_free_base_move_of_orientedPairedBase
      hgeom.1 U).mpr ⟨r, hrU, hfree, hDmove⟩
  have hEsep : RetainedImageDiscrepancy C E U :=
    (retainedImageDiscrepancy_iff_free_base_move_of_orientedPairedBase
      hgeom.2.1 U).mpr ⟨r, hrU, hfree, hEmove⟩
  have hGsep : RetainedImageDiscrepancy C G U :=
    (retainedImageDiscrepancy_iff_free_base_move_of_orientedPairedBase
      hgeom.2.2.1 U).mpr ⟨r, hrU, hfree, hGmove⟩
  exact detected_fourCube_of_retainedImageDiscrepancies C D E G
    (cubePairs C.edges C.base) rfl
    (cubePairs_eq_of_orientedPairedBase hgeom.1).symm
    (cubePairs_eq_of_orientedPairedBase hgeom.2.1).symm
    (cubePairs_eq_of_orientedPairedBase hgeom.2.2.1).symm hC hUP hDsep hEsep hGsep

/-- Every detected set of a terminal-free four-cube expansion covers the common
matching. -/
lemma pairCover_of_detected_fourCube_of_terminalFreeGeometry {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalFreeFourGeometry C D E G)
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
    · exact (cubePairs_eq_of_orientedPairedBase hgeom.1).symm
    · exact (cubePairs_eq_of_orientedPairedBase hgeom.2.1).symm
    · exact (cubePairs_eq_of_orientedPairedBase hgeom.2.2.1).symm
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

/-- **Cover-dependent free-pivot connectivity.**  One forcing label suffices,
but the private pivot cube may change from cover to cover.  No global external-
flip decomposition or fixed private anchor is required. -/
theorem middleConnected_fourCube_of_coverDependentFreePivot {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hgeom : TerminalFreeFourGeometry C D E G)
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
    exact pairCover_of_detected_fourCube_of_terminalFreeGeometry
      C D E G hgeom hC hD hE hG hdet
  apply Zpd.PaperM2.TwoCubeHub.middleConnected_of_pairCover_forcing_label
    (pairMatching_cubePairs C.disjoint C.base) hsub a
  intro U hUcard hUP haU
  have hDC : OrientedPairedBase D C := orientedPairedBase_symm hgeom.1
  have hDE : OrientedPairedBase D E := orientedPairedBase_trans hDC hgeom.2.1
  have hDG : OrientedPairedBase D G := orientedPairedBase_trans hDC hgeom.2.2.1
  have hgeomD : TerminalFreeFourGeometry D C E G := by
    refine ⟨hDC, hDE, hDG, ?_⟩
    rw [← hgeom.1.1]
    exact hgeom.2.2.2
  have hEC : OrientedPairedBase E C := orientedPairedBase_symm hgeom.2.1
  have hED : OrientedPairedBase E D := orientedPairedBase_trans hEC hgeom.1
  have hEG : OrientedPairedBase E G := orientedPairedBase_trans hEC hgeom.2.2.1
  have hgeomE : TerminalFreeFourGeometry E C D G := by
    refine ⟨hEC, hED, hEG, ?_⟩
    rw [← hgeom.2.1.1]
    exact hgeom.2.2.2
  have hGC : OrientedPairedBase G C := orientedPairedBase_symm hgeom.2.2.1
  have hGD : OrientedPairedBase G D := orientedPairedBase_trans hGC hgeom.1
  have hGE : OrientedPairedBase G E := orientedPairedBase_trans hGC hgeom.2.1
  have hgeomG : TerminalFreeFourGeometry G C D E := by
    refine ⟨hGC, hGD, hGE, ?_⟩
    rw [← hgeom.2.2.1.1]
    exact hgeom.2.2.2
  rcases hpivot U hUcard hUP haU with hp | hp | hp | hp
  · exact detected_fourCube_of_freePivot_of_terminalFreeGeometry
      C D E G hgeom hC hUP hp
  · have hUP' : PairCover (cubePairs D.edges D.base) U := by
      rw [← cubePairs_eq_of_orientedPairedBase hgeom.1]
      exact hUP
    have hdet := detected_fourCube_of_freePivot_of_terminalFreeGeometry
      D C E G hgeomD hD hUP' hp
    have hsum : eval D + eval C + eval E + eval G =
        eval C + eval D + eval E + eval G := by abel
    rwa [hsum] at hdet
  · have hUP' : PairCover (cubePairs E.edges E.base) U := by
      rw [← cubePairs_eq_of_orientedPairedBase hgeom.2.1]
      exact hUP
    have hdet := detected_fourCube_of_freePivot_of_terminalFreeGeometry
      E C D G hgeomE hE hUP' hp
    have hsum : eval E + eval C + eval D + eval G =
        eval C + eval D + eval E + eval G := by abel
    rwa [hsum] at hdet
  · have hUP' : PairCover (cubePairs G.edges G.base) U := by
      rw [← cubePairs_eq_of_orientedPairedBase hgeom.2.2.1]
      exact hUP
    have hdet := detected_fourCube_of_freePivot_of_terminalFreeGeometry
      G C D E hgeomG hG hUP' hp
    have hsum : eval G + eval C + eval D + eval E =
        eval C + eval D + eval E + eval G := by abel
    rwa [hsum] at hdet

/-! ## A ten-label sharp-residual realization

The following four coefficient-one cubes over `ZMod 2` use position edges
`(0,1)`, `(2,3)`, `(4,5)`.  Their paired bases are identical.  The four free
bases are the identity and the three displayed nontrivial assignments used in
the q=5 non-two-flip search configuration.  No connectivity argument below
uses or assumes an external-flip decomposition.
-/

/-- First generating position edge for the ten-label witness. -/
def qFiveEdge0 : Edge 10 :=
  ⟨⟨0, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- Second generating position edge for the ten-label witness. -/
def qFiveEdge1 : Edge 10 :=
  ⟨⟨2, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- Third generating position edge for the ten-label witness. -/
def qFiveEdge2 : Edge 10 :=
  ⟨⟨4, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- Common position-edge list of the four witness cubes. -/
def qFiveEdges : List (Edge 10) := [qFiveEdge0, qFiveEdge1, qFiveEdge2]

/-- The three generating edges are disjoint. -/
lemma qFiveEdges_disjoint : DisjointEdges qFiveEdges := by
  unfold qFiveEdges DisjointEdges
  constructor
  · constructor
    · constructor
      · trivial
      · intro f hf
        exact (List.not_mem_nil hf).elim
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst f
      unfold EdgeDisjoint qFiveEdge1 qFiveEdge2
      exact Or.inl (of_decide_eq_true rfl)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · unfold EdgeDisjoint qFiveEdge0 qFiveEdge1
      exact Or.inl (of_decide_eq_true rfl)
    · unfold EdgeDisjoint qFiveEdge0 qFiveEdge2
      exact Or.inl (of_decide_eq_true rfl)

/-- Identity base word on ten labels. -/
def qFiveBase0 : Equiv.Perm (Fin 10) := Equiv.refl _

/-- First free-label move, exchanging labels `8` and `9`. -/
def qFiveBase1 : Equiv.Perm (Fin 10) := Equiv.swap 8 9

/-- Second free-label move, exchanging labels `7` and `8`. -/
def qFiveBase2 : Equiv.Perm (Fin 10) := Equiv.swap 7 8

/-- Third free-label move, exchanging labels `7` and `9`. -/
def qFiveBase3 : Equiv.Perm (Fin 10) := Equiv.swap 7 9

/-- A coefficient-one depth-three cube on a witness base. -/
def qFiveCube (base : Equiv.Perm (Fin 10)) : CubeTerm (ZMod 2) 10 3 :=
  { coeff := 1
    edges := qFiveEdges
    base := base
    disjoint := qFiveEdges_disjoint
    length_eq := rfl }

/-- The four cubes in the sharp-residual realization. -/
def qFiveC0 : CubeTerm (ZMod 2) 10 3 := qFiveCube qFiveBase0
def qFiveC1 : CubeTerm (ZMod 2) 10 3 := qFiveCube qFiveBase1
def qFiveC2 : CubeTerm (ZMod 2) 10 3 := qFiveCube qFiveBase2
def qFiveC3 : CubeTerm (ZMod 2) 10 3 := qFiveCube qFiveBase3

/-- Common label matching of the witness cubes. -/
def qFivePairs : Finset (Finset (Fin 10)) := {{0, 1}, {2, 3}, {4, 5}}

/-- Every free position outside the three witness edges is at least six. -/
lemma qFive_six_le_of_outside {i : Fin 10}
    (hi : ∀ f ∈ qFiveEdges, i ≠ f.pos ∧ i ≠ f.succ) : 6 ≤ i.val := by
  have h0 : i ≠ (0 : Fin 10) :=
    (hi qFiveEdge0 (by exact of_decide_eq_true rfl)).1
  have h1 : i ≠ (1 : Fin 10) :=
    (hi qFiveEdge0 (by exact of_decide_eq_true rfl)).2
  have h2 : i ≠ (2 : Fin 10) :=
    (hi qFiveEdge1 (by exact of_decide_eq_true rfl)).1
  have h3 : i ≠ (3 : Fin 10) :=
    (hi qFiveEdge1 (by exact of_decide_eq_true rfl)).2
  have h4 : i ≠ (4 : Fin 10) :=
    (hi qFiveEdge2 (by exact of_decide_eq_true rfl)).1
  have h5 : i ≠ (5 : Fin 10) :=
    (hi qFiveEdge2 (by exact of_decide_eq_true rfl)).2
  fin_cases i
  · exact (h0 rfl).elim
  · exact (h1 rfl).elim
  · exact (h2 rfl).elim
  · exact (h3 rfl).elim
  · exact (h4 rfl).elim
  · exact (h5 rfl).elim
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl

/-- The witness edges satisfy the terminal-free normal form. -/
lemma qFiveEdges_terminalFree : TerminalFreeEdges qFiveEdges := by
  intro e he i hi
  have hi6 := qFive_six_le_of_outside hi
  simp only [qFiveEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · change 0 < i.val ∧ 1 < i.val
    exact ⟨Nat.lt_of_lt_of_le (of_decide_eq_true rfl) hi6,
      Nat.lt_of_lt_of_le (of_decide_eq_true rfl) hi6⟩
  · change 2 < i.val ∧ 3 < i.val
    exact ⟨Nat.lt_of_lt_of_le (of_decide_eq_true rfl) hi6,
      Nat.lt_of_lt_of_le (of_decide_eq_true rfl) hi6⟩
  · change 4 < i.val ∧ 5 < i.val
    exact ⟨Nat.lt_of_lt_of_le (of_decide_eq_true rfl) hi6,
      Nat.lt_of_lt_of_le (of_decide_eq_true rfl) hi6⟩

/-- The four witness cubes have the terminal oriented-paired geometry. -/
lemma qFiveGeometry : TerminalFreeFourGeometry (q := 5) qFiveC0 qFiveC1 qFiveC2 qFiveC3 := by
  have hor01 : OrientedPairedBase qFiveC0 qFiveC1 := by
    refine ⟨rfl, ?_⟩
    change ∀ e ∈ qFiveEdges, qFiveBase0 e.pos = qFiveBase1 e.pos ∧
      qFiveBase0 e.succ = qFiveBase1 e.succ
    intro e he
    simp only [qFiveEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hor02 : OrientedPairedBase qFiveC0 qFiveC2 := by
    refine ⟨rfl, ?_⟩
    change ∀ e ∈ qFiveEdges, qFiveBase0 e.pos = qFiveBase2 e.pos ∧
      qFiveBase0 e.succ = qFiveBase2 e.succ
    intro e he
    simp only [qFiveEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hor03 : OrientedPairedBase qFiveC0 qFiveC3 := by
    refine ⟨rfl, ?_⟩
    change ∀ e ∈ qFiveEdges, qFiveBase0 e.pos = qFiveBase3 e.pos ∧
      qFiveBase0 e.succ = qFiveBase3 e.succ
    intro e he
    simp only [qFiveEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  exact ⟨hor01, hor02, hor03, qFiveEdges_terminalFree⟩

/-- The four coefficient-one terms cancel on every paired-only cover. -/
lemma qFiveCoefficientSum :
    qFiveC0.coeff + qFiveC1.coeff + qFiveC2.coeff + qFiveC3.coeff = 0 := by
  exact of_decide_eq_true rfl

/-- The witness has higher detection by the exact coefficient criterion. -/
lemma qFiveHigherDetected : ∀ T : Finset (Fin 10),
    Detected (eval qFiveC0 + eval qFiveC1 + eval qFiveC2 + eval qFiveC3) T →
      3 < T.card := by
  exact higherDetected_of_coefficientSum_eq_zero_of_terminalFreeGeometry (q := 5)
    qFiveC0 qFiveC1 qFiveC2 qFiveC3 qFiveGeometry qFiveCoefficientSum
      one_ne_zero one_ne_zero one_ne_zero one_ne_zero

/-- The first base leaves label `7` outside every generating edge. -/
lemma qFiveBase0_free_seven : ∀ e ∈ qFiveEdges,
    (7 : Fin 10) ≠ qFiveBase0 e.pos ∧ (7 : Fin 10) ≠ qFiveBase0 e.succ := by
  intro e he
  simp only [qFiveEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact of_decide_eq_true rfl

/-- The second base leaves label `7` outside every generating edge. -/
lemma qFiveBase1_free_seven : ∀ e ∈ qFiveEdges,
    (7 : Fin 10) ≠ qFiveBase1 e.pos ∧ (7 : Fin 10) ≠ qFiveBase1 e.succ := by
  intro e he
  simp only [qFiveEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact of_decide_eq_true rfl

/-- The pivot base leaves label `7` outside every generating edge. -/
lemma qFiveBase2_free_seven : ∀ e ∈ qFiveEdges,
    (7 : Fin 10) ≠ qFiveBase2 e.pos ∧ (7 : Fin 10) ≠ qFiveBase2 e.succ := by
  intro e he
  simp only [qFiveEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact of_decide_eq_true rfl

/-- The fourth base leaves label `7` outside every generating edge. -/
lemma qFiveBase3_free_seven : ∀ e ∈ qFiveEdges,
    (7 : Fin 10) ≠ qFiveBase3 e.pos ∧ (7 : Fin 10) ≠ qFiveBase3 e.succ := by
  intro e he
  simp only [qFiveEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact of_decide_eq_true rfl

/-- The first base leaves label `8` outside every generating edge. -/
lemma qFiveBase0_free_eight : ∀ e ∈ qFiveEdges,
    (8 : Fin 10) ≠ qFiveBase0 e.pos ∧ (8 : Fin 10) ≠ qFiveBase0 e.succ := by
  intro e he
  simp only [qFiveEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact of_decide_eq_true rfl

/-- The second base leaves label `8` outside every generating edge. -/
lemma qFiveBase1_free_eight : ∀ e ∈ qFiveEdges,
    (8 : Fin 10) ≠ qFiveBase1 e.pos ∧ (8 : Fin 10) ≠ qFiveBase1 e.succ := by
  intro e he
  simp only [qFiveEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact of_decide_eq_true rfl

/-- The first cube puts free label `7` in position `7`. -/
lemma qFive_posImage_C0_seven :
    posImage (F := ZMod 2) qFiveC0.edges qFiveC0.base 7 = {7} := by
  change posImage (F := ZMod 2) qFiveEdges qFiveBase0 7 = {7}
  rw [posImage_eq_of_unpaired qFiveEdges_disjoint qFiveBase0 qFiveBase0_free_seven]
  exact of_decide_eq_true rfl

/-- The second cube also puts free label `7` in position `7`. -/
lemma qFive_posImage_C1_seven :
    posImage (F := ZMod 2) qFiveC1.edges qFiveC1.base 7 = {7} := by
  change posImage (F := ZMod 2) qFiveEdges qFiveBase1 7 = {7}
  rw [posImage_eq_of_unpaired qFiveEdges_disjoint qFiveBase1 qFiveBase1_free_seven]
  exact of_decide_eq_true rfl

/-- The pivot cube puts free label `7` in position `8`. -/
lemma qFive_posImage_C2_seven :
    posImage (F := ZMod 2) qFiveC2.edges qFiveC2.base 7 = {8} := by
  change posImage (F := ZMod 2) qFiveEdges qFiveBase2 7 = {8}
  rw [posImage_eq_of_unpaired qFiveEdges_disjoint qFiveBase2 qFiveBase2_free_seven]
  exact of_decide_eq_true rfl

/-- The fourth cube puts free label `7` in position `9`. -/
lemma qFive_posImage_C3_seven :
    posImage (F := ZMod 2) qFiveC3.edges qFiveC3.base 7 = {9} := by
  change posImage (F := ZMod 2) qFiveEdges qFiveBase3 7 = {9}
  rw [posImage_eq_of_unpaired qFiveEdges_disjoint qFiveBase3 qFiveBase3_free_seven]
  exact of_decide_eq_true rfl

/-- The first cube puts free label `8` in position `8`. -/
lemma qFive_posImage_C0_eight :
    posImage (F := ZMod 2) qFiveC0.edges qFiveC0.base 8 = {8} := by
  change posImage (F := ZMod 2) qFiveEdges qFiveBase0 8 = {8}
  rw [posImage_eq_of_unpaired qFiveEdges_disjoint qFiveBase0 qFiveBase0_free_eight]
  exact of_decide_eq_true rfl

/-- The second cube puts free label `8` in position `9`. -/
lemma qFive_posImage_C1_eight :
    posImage (F := ZMod 2) qFiveC1.edges qFiveC1.base 8 = {9} := by
  change posImage (F := ZMod 2) qFiveEdges qFiveBase1 8 = {9}
  rw [posImage_eq_of_unpaired qFiveEdges_disjoint qFiveBase1 qFiveBase1_free_eight]
  exact of_decide_eq_true rfl

/-- All six pairs of witness cubes have different global position images. -/
lemma qFive_pairwiseDistinctPosImage :
    PairwiseDistinctPosImage qFiveC0 qFiveC1 qFiveC2 qFiveC3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h8 := h 8
    rw [qFive_posImage_C0_eight, qFive_posImage_C1_eight] at h8
    exact (of_decide_eq_false rfl) h8
  · intro h
    have h7 := h 7
    rw [qFive_posImage_C0_seven, qFive_posImage_C2_seven] at h7
    exact (of_decide_eq_false rfl) h7
  · intro h
    have h7 := h 7
    rw [qFive_posImage_C0_seven, qFive_posImage_C3_seven] at h7
    exact (of_decide_eq_false rfl) h7
  · intro h
    have h7 := h 7
    rw [qFive_posImage_C1_seven, qFive_posImage_C2_seven] at h7
    exact (of_decide_eq_false rfl) h7
  · intro h
    have h7 := h 7
    rw [qFive_posImage_C1_seven, qFive_posImage_C3_seven] at h7
    exact (of_decide_eq_false rfl) h7
  · intro h
    have h7 := h 7
    rw [qFive_posImage_C2_seven, qFive_posImage_C3_seven] at h7
    exact (of_decide_eq_false rfl) h7

/-- The witness cubes explicitly share one label matching. -/
lemma qFiveCommonMatching :
    cubePairs qFiveC0.edges qFiveC0.base = cubePairs qFiveC1.edges qFiveC1.base ∧
      cubePairs qFiveC0.edges qFiveC0.base = cubePairs qFiveC2.edges qFiveC2.base ∧
      cubePairs qFiveC0.edges qFiveC0.base = cubePairs qFiveC3.edges qFiveC3.base := by
  have h0 : cubePairs qFiveC0.edges qFiveC0.base = qFivePairs := by
    exact of_decide_eq_true rfl
  have h1 : cubePairs qFiveC1.edges qFiveC1.base = qFivePairs := by
    exact of_decide_eq_true rfl
  have h2 : cubePairs qFiveC2.edges qFiveC2.base = qFivePairs := by
    exact of_decide_eq_true rfl
  have h3 : cubePairs qFiveC3.edges qFiveC3.base = qFivePairs := by
    exact of_decide_eq_true rfl
  exact ⟨h0.trans h1.symm, h0.trans h2.symm, h0.trans h3.symm⟩

/-- The ten-label witness realizes the actual P146 sharp residual. -/
lemma qFiveSharpResidual : FourCubeSharpResidual (q := 5) qFiveC0 qFiveC1 qFiveC2 qFiveC3 := by
  refine ⟨Or.inl ⟨qFiveCommonMatching,
    noTripleCommonPosImage_of_pairwiseDistinctPosImage (q := 5)
      qFiveC0 qFiveC1 qFiveC2 qFiveC3 qFive_pairwiseDistinctPosImage⟩,
    fun _ => qFive_pairwiseDistinctPosImage⟩

/-- Free label `7` always selects the third cube as a free pivot. -/
lemma qFive_freePivot_C2 {U : Finset (Fin 10)} (h7 : 7 ∈ U) :
    FourCubeFreePivot (q := 5) qFiveC2 qFiveC0 qFiveC1 qFiveC3 U := by
  have hfree : ¬ PairedAt qFiveC2.edges qFiveC2.base 7 := by
    rintro ⟨e, he, hre⟩
    have hf := qFiveBase2_free_seven e he
    rcases hre with hpos | hsucc
    · exact hf.1 hpos
    · exact hf.2 hsucc
  refine ⟨7, h7, hfree, of_decide_eq_true rfl, of_decide_eq_true rfl,
    of_decide_eq_true rfl⟩

/-- An explicit middle set detected by the four-cube expansion. -/
def qFiveDetectedSet : Finset (Fin 10) := {0, 2, 4, 7, 8}

/-- The explicit detected set has middle cardinality five. -/
lemma qFiveDetectedSet_card : qFiveDetectedSet.card = 5 := by
  exact of_decide_eq_true rfl

/-- The explicit set covers the common matching. -/
lemma qFiveDetectedSet_pairCover :
    PairCover (cubePairs qFiveC0.edges qFiveC0.base) qFiveDetectedSet := by
  have h0 : cubePairs qFiveC0.edges qFiveC0.base = qFivePairs := by
    exact of_decide_eq_true rfl
  rw [h0]
  intro p hp
  simp only [qFivePairs, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, of_decide_eq_true rfl⟩
  · exact ⟨2, of_decide_eq_true rfl⟩
  · exact ⟨4, of_decide_eq_true rfl⟩

/-- The rotated terminal geometry with the pivot cube first. -/
lemma qFiveGeometry_C2 : TerminalFreeFourGeometry (q := 5)
    qFiveC2 qFiveC0 qFiveC1 qFiveC3 := by
  have h20 : OrientedPairedBase qFiveC2 qFiveC0 :=
    orientedPairedBase_symm qFiveGeometry.2.1
  have h21 : OrientedPairedBase qFiveC2 qFiveC1 :=
    orientedPairedBase_trans h20 qFiveGeometry.1
  have h23 : OrientedPairedBase qFiveC2 qFiveC3 :=
    orientedPairedBase_trans h20 qFiveGeometry.2.2.1
  exact ⟨h20, h21, h23, qFiveEdges_terminalFree⟩

/-- Nonvacuity of the detected middle graph: the explicit five-set is detected
by the surviving pivot block, not merely inferred from connectivity. -/
theorem qFiveDetected : Detected
    (eval qFiveC0 + eval qFiveC1 + eval qFiveC2 + eval qFiveC3) qFiveDetectedSet := by
  have hUP : PairCover (cubePairs qFiveC2.edges qFiveC2.base) qFiveDetectedSet := by
    rw [← qFiveCommonMatching.2.1]
    exact qFiveDetectedSet_pairCover
  have h7 : (7 : Fin 10) ∈ qFiveDetectedSet := of_decide_eq_true rfl
  have hdet := detected_fourCube_of_freePivot_of_terminalFreeGeometry (q := 5)
    qFiveC2 qFiveC0 qFiveC1 qFiveC3 qFiveGeometry_C2 one_ne_zero hUP
      (qFive_freePivot_C2 h7)
  have hsum : eval qFiveC2 + eval qFiveC0 + eval qFiveC1 + eval qFiveC3 =
      eval qFiveC0 + eval qFiveC1 + eval qFiveC2 + eval qFiveC3 := by abel
  rwa [hsum] at hdet

/-- The sharp-residual witness is middle-connected by the new free-pivot
criterion, independently of any two-external-flip split. -/
theorem qFiveMiddleConnected :
    MiddleConnected (eval qFiveC0 + eval qFiveC1 + eval qFiveC2 + eval qFiveC3)
      5 (5 + 1) := by
  apply middleConnected_fourCube_of_coverDependentFreePivot (q := 5)
    qFiveC0 qFiveC1 qFiveC2 qFiveC3 qFiveGeometry
      one_ne_zero one_ne_zero one_ne_zero one_ne_zero 7
  intro U _hUcard _hUP h7
  exact Or.inr (Or.inr (Or.inl (qFive_freePivot_C2 h7)))

/-- Packaged nonvacuity: an explicitly detected, higher-detected,
middle-connected sharp residual in terminal oriented geometry, with
pairwise-distinct images and zero signed coefficient sum. -/
theorem qFive_verified_sharpResidual_package :
    FourCubeSharpResidual (q := 5) qFiveC0 qFiveC1 qFiveC2 qFiveC3 ∧
      Detected (eval qFiveC0 + eval qFiveC1 + eval qFiveC2 + eval qFiveC3)
        qFiveDetectedSet ∧
      (∀ T : Finset (Fin 10),
        Detected (eval qFiveC0 + eval qFiveC1 + eval qFiveC2 + eval qFiveC3) T →
          3 < T.card) ∧
      MiddleConnected (eval qFiveC0 + eval qFiveC1 + eval qFiveC2 + eval qFiveC3)
        5 (5 + 1) ∧
      qFiveC0.coeff + qFiveC1.coeff + qFiveC2.coeff + qFiveC3.coeff = 0 := by
  exact ⟨qFiveSharpResidual, qFiveDetected, qFiveHigherDetected,
    qFiveMiddleConnected, qFiveCoefficientSum⟩

end Zpd.PaperM2.TerminalFreeResidual
