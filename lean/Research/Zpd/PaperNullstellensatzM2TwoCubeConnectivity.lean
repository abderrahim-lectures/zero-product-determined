import Research.Zpd.PaperNullstellensatzM2TwoCubeSupport
import Research.Zpd.PaperNullstellensatzM2MixedDepthCubes
import Research.Zpd.PaperNullstellensatzM2BlockScalar

/-!
# Arbitrary pairs of disjoint-edge cubes

P119 proved middle connectivity for scalar combinations of two cubes whenever
the scalar avoids `{1,-1}`, and P122 `MixedDepthCubes` handles unequal depths
for every scalar.  This module proves the full two-cube connectivity theorem, including the
remaining equal-depth cancellation case.  If a common `q`-cover is undetected, equality of the block-key images
forces the two cubes to use the same label matching and the same adjacent
position slots for every pair.  When a free label moves between the two base
words, that label forces every matching cover containing it to be detected,
and the forcing-label hub theorem gives middle connectivity.  When no free
label moves, the two cubes differ only by pair flips, hence the combination is
a scalar multiple of a single cube (or zero), so its detected middle graph is
again connected.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TwoCubeConnectivity

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeBlockSign
open Zpd.PaperM2.SupportEquality
open Zpd.PaperM2.MixedDepthCubes
open Zpd.PaperM2.TwoCubeHub
open Zpd.PaperM2.TwoCubePosition
open Zpd.PaperM2.TwoCubeCancellation
open Zpd.PaperM2.RepresentationMarginals

variable {m : ℕ} {F : Type*} [Field F]

/-! ## Support positions of a label in a cube -/

/-- A label is paired by a cube when it occurs at an endpoint of one of the
cube's adjacent position edges. -/
def PairedAt {m : ℕ} (l : List (Edge m)) (w : Equiv.Perm (Fin m)) (r : Fin m) : Prop :=
  ∃ e ∈ l, r = w e.pos ∨ r = w e.succ

/-- In any nonzero support word of a covered edge, a paired label stays at one
of the two positions of that edge. -/
lemma support_pos_of_paired {l : List (Edge m)} (hl : DisjointEdges l)
    (w σ : Equiv.Perm (Fin m)) (hσ : cubeVec (F := F) l w σ ≠ 0)
    {e : Edge m} (he : e ∈ l) {r : Fin m}
    (hr : r = w e.pos ∨ r = w e.succ) :
    σ.symm r = e.pos ∨ σ.symm r = e.succ := by
  have hor := cubeVec_support_pairOrientation l hl w σ hσ e he
  rcases hor with ⟨hp, hs⟩ | ⟨hp, hs⟩
  · have hpos : σ.symm (w e.pos) = e.pos := by
      rw [← hp]
      exact Equiv.symm_apply_apply σ e.pos
    have hsucc : σ.symm (w e.succ) = e.succ := by
      rw [← hs]
      exact Equiv.symm_apply_apply σ e.succ
    rcases hr with rfl | rfl
    · exact Or.inl hpos
    · exact Or.inr hsucc
  · have hpos : σ.symm (w e.pos) = e.succ := by
      rw [← hs]
      exact Equiv.symm_apply_apply σ e.succ
    have hsucc : σ.symm (w e.succ) = e.pos := by
      rw [← hp]
      exact Equiv.symm_apply_apply σ e.pos
    rcases hr with rfl | rfl
    · exact Or.inr hpos
    · exact Or.inl hsucc

/-- A label that is not paired stays at the same position in every support word
of the cube. -/
lemma support_pos_of_unpaired {l : List (Edge m)} (hl : DisjointEdges l)
    (w σ : Equiv.Perm (Fin m)) (hσ : cubeVec (F := F) l w σ ≠ 0)
    {r : Fin m}
    (hfree : ∀ e ∈ l, r ≠ w e.pos ∧ r ≠ w e.succ) :
    σ.symm r = w.symm r := by
  let i : Fin m := w.symm r
  have hi : ∀ e ∈ l, i ≠ e.pos ∧ i ≠ e.succ := by
    intro e he
    constructor
    · intro hie
      apply (hfree e he).1
      have hv := congrArg w hie
      simpa only [i, Equiv.apply_symm_apply] using hv
    · intro hie
      apply (hfree e he).2
      have hv := congrArg w hie
      simpa only [i, Equiv.apply_symm_apply] using hv
  have hfix := cubeVec_support_fixed_outside l hl w σ hσ i hi
  have hr : σ i = r := by
    rw [hfix]
    exact Equiv.apply_symm_apply w r
  have hsymm : σ.symm r = i := by
    rw [← hr]
    exact Equiv.symm_apply_apply σ i
  exact hsymm

/-- The finite set of positions occupied by a label over the support of a cube. -/
noncomputable def posImage {m : ℕ} (l : List (Edge m))
    (w : Equiv.Perm (Fin m)) (r : Fin m) : Finset ℕ :=
  (wordSupport (cubeVec (F := F) l w)).image (fun σ => (σ.symm r).val)

lemma mem_posImage {l : List (Edge m)} {w : Equiv.Perm (Fin m)} {r : Fin m}
    {d : ℕ} :
    d ∈ posImage (F := F) l w r ↔
      ∃ σ : Equiv.Perm (Fin m), cubeVec (F := F) l w σ ≠ 0 ∧ (σ.symm r).val = d := by
  unfold posImage
  constructor
  · intro hd
    obtain ⟨σ, hσ, hval⟩ := Finset.mem_image.mp hd
    exact ⟨σ, mem_wordSupport.mp hσ, hval⟩
  · rintro ⟨σ, hσ, hval⟩
    exact Finset.mem_image.mpr ⟨σ, mem_wordSupport.mpr hσ, hval⟩

/-- The base word and its single-edge flip give both endpoint positions of a
paired label. -/
lemma posImage_eq_of_paired {l : List (Edge m)} (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) {e : Edge m} (he : e ∈ l) {r : Fin m}
    (hr : r = w e.pos ∨ r = w e.succ) :
    posImage (F := F) l w r = {e.pos.val, e.succ.val} := by
  ext d
  rw [mem_posImage]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rcases support_pos_of_paired hl w σ hσ he hr with h | h
    · rw [h]
      exact Finset.mem_insert_self e.pos.val {e.succ.val}
    · rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e.succ.val)
  · intro hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    have hbase : cubeVec (F := F) l w w ≠ 0 := by
      rw [cubeVec_base l hl w]
      exact one_ne_zero
    have hflip : cubeVec (F := F) l w (w * edgePerm e) ≠ 0 := by
      have hneg := cubeVec_mul_edge_eq_neg (F := F) l hl w w e he
      rw [cubeVec_base l hl w] at hneg
      rw [hneg]
      exact neg_ne_zero.mpr one_ne_zero
    rcases hr with hr | hr
    · rcases hd with hd | hd
      · refine ⟨w, hbase, ?_⟩
        rw [hr, Equiv.symm_apply_apply, hd]
      · refine ⟨w * edgePerm e, hflip, ?_⟩
        have hpos : (w * edgePerm e).symm r = e.succ := by
          have happ : (w * edgePerm e) e.succ = r := by
            rw [hr, Equiv.Perm.mul_apply, edgePerm_apply_succ]
          rw [← happ]
          exact Equiv.symm_apply_apply (w * edgePerm e) e.succ
        rw [hpos, hd]
    · rcases hd with hd | hd
      · refine ⟨w * edgePerm e, hflip, ?_⟩
        have hpos : (w * edgePerm e).symm r = e.pos := by
          have happ : (w * edgePerm e) e.pos = r := by
            rw [hr, Equiv.Perm.mul_apply, edgePerm_apply_pos]
          rw [← happ]
          exact Equiv.symm_apply_apply (w * edgePerm e) e.pos
        rw [hpos, hd]
      · refine ⟨w, hbase, ?_⟩
        rw [hr, Equiv.symm_apply_apply, hd]

/-- An unpaired label has a singleton position image. -/
lemma posImage_eq_of_unpaired {l : List (Edge m)} (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) {r : Fin m}
    (hfree : ∀ e ∈ l, r ≠ w e.pos ∧ r ≠ w e.succ) :
    posImage (F := F) l w r = {(w.symm r).val} := by
  ext d
  rw [mem_posImage]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [support_pos_of_unpaired hl w σ hσ hfree]
    exact Finset.mem_singleton_self (w.symm r).val
  · intro hd
    simp only [Finset.mem_singleton] at hd
    have hbase : cubeVec (F := F) l w w ≠ 0 := by
      rw [cubeVec_base l hl w]
      exact one_ne_zero
    refine ⟨w, hbase, ?_⟩
    exact hd.symm

/-- Equality of the two endpoint position pairs forces equality of edges. -/
lemma edge_eq_of_val_pair_eq {e f : Edge m}
    (h : ({e.pos.val, e.succ.val} : Finset ℕ) = {f.pos.val, f.succ.val}) :
    e = f := by
  have hpos : e.pos.val ∈ ({f.pos.val, f.succ.val} : Finset ℕ) := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  have hsucc : e.succ.val ∈ ({f.pos.val, f.succ.val} : Finset ℕ) := by
    rw [← h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpos hsucc
  have hpos' : e.pos.val = f.pos.val ∨ e.pos.val = f.pos.val + 1 := by
    simpa only [Edge.succ, Fin.val_mk] using hpos
  have hsucc' : e.pos.val + 1 = f.pos.val ∨ e.pos.val + 1 = f.pos.val + 1 := by
    simpa only [Edge.succ, Fin.val_mk] using hsucc
  have hv : e.pos.val = f.pos.val := by
    rcases hpos' with h1 | h1 <;> rcases hsucc' with h2 | h2 <;> omega
  exact Edge.ext (Fin.ext hv)

/-- If two covered cubes cancel on a common covered set, every retained label
has equal position images in the two cubes. -/
lemma posImage_eq_of_not_detected_add_smul
    {l₁ l₂ : List (Edge m)} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) {c : F} (hc : c ≠ 0) {V : Finset (Fin m)}
    (hcover₁ : EdgeCover l₁ w₁ V) (hcover₂ : EdgeCover l₂ w₂ V)
    (hV : ¬ Detected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) V)
    {r : Fin m} (hrV : r ∈ V) :
    posImage (F := F) l₁ w₁ r = posImage (F := F) l₂ w₂ r := by
  have hzero : ∀ σ : Equiv.Perm (Fin m), partSum
      (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) V σ = 0 := by
    intro σ
    by_contra hne
    exact hV ⟨σ, hne⟩
  have hrel : ∀ σ : Equiv.Perm (Fin m),
      partSum (cubeVec (F := F) l₁ w₁) V σ =
        (-c) * partSum (cubeVec (F := F) l₂ w₂) V σ := by
    intro σ
    have hz := hzero σ
    rw [partSum_add, partSum_smul] at hz
    linear_combination hz
  have hkeys : cubeBlockKeys (F := F) l₁ w₁ V =
      cubeBlockKeys (F := F) l₂ w₂ V :=
    cubeBlockKeys_eq_of_partSum_eq hl₁ hl₂ w₁ w₂ V hcover₁ hcover₂
      (neg_ne_zero.mpr hc) hrel
  ext d
  rw [mem_posImage, mem_posImage]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have hmem : blockKey V σ ∈ cubeBlockKeys (F := F) l₂ w₂ V := by
      rw [← hkeys]
      unfold cubeBlockKeys
      exact Finset.mem_image.mpr ⟨σ, mem_wordSupport.mpr hσ, rfl⟩
    obtain ⟨τ, hτ, hkey⟩ := Finset.mem_image.mp hmem
    have hsame : SameBlock V τ σ := sameBlock_iff_blockKey.mpr hkey
    have hpos := symm_eq_of_sameBlock_of_mem hsame hrV
    exact ⟨τ, mem_wordSupport.mp hτ, by rw [hpos]⟩
  · rintro ⟨τ, hτ, rfl⟩
    have hmem : blockKey V τ ∈ cubeBlockKeys (F := F) l₁ w₁ V := by
      rw [hkeys]
      unfold cubeBlockKeys
      exact Finset.mem_image.mpr ⟨τ, mem_wordSupport.mpr hτ, rfl⟩
    obtain ⟨σ, hσ, hkey⟩ := Finset.mem_image.mp hmem
    have hsame : SameBlock V σ τ := sameBlock_iff_blockKey.mpr hkey
    have hpos := symm_eq_of_sameBlock_of_mem hsame hrV
    exact ⟨σ, mem_wordSupport.mp hσ, by rw [hpos]⟩


/-! ## Equal label matchings forced by cancellation -/

/-- A paired label has a unique mate in its two-element edge pair. -/
lemma exists_mate_of_paired {w : Equiv.Perm (Fin m)} {e : Edge m} {r : Fin m}
    (hr : r = w e.pos ∨ r = w e.succ) :
    ∃ b : Fin m, r ≠ b ∧ edgeLabelPair w e = {r, b} := by
  rcases hr with rfl | rfl
  · refine ⟨w e.succ, ?_, ?_⟩
    · intro h
      exact Edge.pos_ne_succ e (w.injective h)
    · rw [edgeLabelPair_eq_pair]
  · refine ⟨w e.pos, ?_, ?_⟩
    · intro h
      exact Edge.pos_ne_succ e (w.injective h).symm
    · rw [edgeLabelPair_eq_pair, Finset.pair_comm]

/-- If a common covered set is undetected, every retained label paired in the
first cube is paired in the second cube at the same adjacent position edge. -/
lemma paired_edge_eq_of_not_detected_add_smul
    {l₁ l₂ : List (Edge m)} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) {c : F} (hc : c ≠ 0) {V : Finset (Fin m)}
    (hcover₁ : EdgeCover l₁ w₁ V) (hcover₂ : EdgeCover l₂ w₂ V)
    (hV : ¬ Detected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) V)
    {r : Fin m} (hrV : r ∈ V) {e₁ : Edge m} (he₁ : e₁ ∈ l₁)
    (hr₁ : r = w₁ e₁.pos ∨ r = w₁ e₁.succ) :
    ∃ e₂ ∈ l₂, e₂ = e₁ ∧ (r = w₂ e₂.pos ∨ r = w₂ e₂.succ) := by
  have himg := posImage_eq_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ hc
    hcover₁ hcover₂ hV hrV
  have hcard₁ : (posImage (F := F) l₁ w₁ r).card = 2 := by
    rw [posImage_eq_of_paired hl₁ w₁ he₁ hr₁]
    apply Finset.card_pair
    intro hv
    have hs : e₁.succ.val = e₁.pos.val + 1 := rfl
    have hne : e₁.pos.val ≠ e₁.succ.val := by
      rw [hs]
      exact Nat.ne_of_lt (Nat.lt_succ_self _)
    exact hne hv
  have hpaired₂ : PairedAt l₂ w₂ r := by
    by_contra hno
    have hfree : ∀ e ∈ l₂, r ≠ w₂ e.pos ∧ r ≠ w₂ e.succ := by
      intro e he
      constructor
      · intro h; exact hno ⟨e, he, Or.inl h⟩
      · intro h; exact hno ⟨e, he, Or.inr h⟩
    have hcard₂ : (posImage (F := F) l₂ w₂ r).card = 1 := by
      rw [posImage_eq_of_unpaired hl₂ w₂ hfree]
      exact Finset.card_singleton _
    rw [himg] at hcard₁
    have hcontra : (2 : ℕ) = 1 := hcard₁.symm.trans hcard₂
    exact Nat.one_ne_zero (Nat.succ.inj hcontra)
  obtain ⟨e₂, he₂, hr₂⟩ := hpaired₂
  have himg₂ := posImage_eq_of_paired (F := F) hl₂ w₂ he₂ hr₂
  have hvals : ({e₁.pos.val, e₁.succ.val} : Finset ℕ) =
      {e₂.pos.val, e₂.succ.val} := by
    rw [← posImage_eq_of_paired (F := F) hl₁ w₁ he₁ hr₁, himg, himg₂]
  have heq : e₂ = e₁ := (edge_eq_of_val_pair_eq hvals).symm
  exact ⟨e₂, he₂, heq, hr₂⟩

/-- At a common covered undetected set, a retained label's mate in the two
cubes is the same. -/
lemma mate_eq_of_not_detected_add_smul
    {l₁ l₂ : List (Edge m)} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) {c : F} (_hc : c ≠ 0) {V : Finset (Fin m)}
    (hcover₁ : EdgeCover l₁ w₁ V) (hcover₂ : EdgeCover l₂ w₂ V)
    (hV : ¬ Detected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) V)
    {r : Fin m} (hrV : r ∈ V) {e : Edge m} (he₁ : e ∈ l₁) (he₂ : e ∈ l₂)
    (hr₁ : r = w₁ e.pos ∨ r = w₁ e.succ)
    (hr₂ : r = w₂ e.pos ∨ r = w₂ e.succ) :
    edgeLabelPair w₁ e = edgeLabelPair w₂ e := by
  obtain ⟨b₁, hrb₁, hpair₁⟩ := exists_mate_of_paired hr₁
  obtain ⟨b₂, hrb₂, hpair₂⟩ := exists_mate_of_paired hr₂
  by_cases hb : b₁ = b₂
  · rw [hpair₁, hpair₂, hb]
  · exfalso
    -- In the first cube, flipping the pair preserves the comparison of `r` with `b₂`.
    have hb₂_not : b₂ ∉ edgeLabelPair w₁ e := by
      rw [hpair₁]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hrb₂.symm h
      · exact hb h.symm
    have hb₂pair : b₂ ≠ w₁ e.pos ∧ b₂ ≠ w₁ e.succ := by
      constructor
      · intro h
        apply hb₂_not
        rw [edgeLabelPair_eq_pair, h]
        exact Finset.mem_insert_self _ _
      · intro h
        apply hb₂_not
        rw [edgeLabelPair_eq_pair, h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    let σ : Equiv.Perm (Fin m) := w₁
    let σ' : Equiv.Perm (Fin m) := w₁ * edgePerm e
    have hσ : cubeVec (F := F) l₁ w₁ σ ≠ 0 := by
      change cubeVec (F := F) l₁ w₁ w₁ ≠ 0
      rw [cubeVec_base l₁ hl₁ w₁]
      exact one_ne_zero
    have hσ' : cubeVec (F := F) l₁ w₁ σ' ≠ 0 := by
      change cubeVec (F := F) l₁ w₁ (w₁ * edgePerm e) ≠ 0
      have hneg := cubeVec_mul_edge_eq_neg (F := F) l₁ hl₁ w₁ w₁ e he₁
      rw [cubeVec_base l₁ hl₁ w₁] at hneg
      rw [hneg]
      exact neg_ne_zero.mpr one_ne_zero
    obtain ⟨τ, hτ, hblock, _hcancel⟩ :=
      exists_support_sameBlock_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ c
        hcover₁ hcover₂ hV hσ
    obtain ⟨τ', hτ', hblock', _hcancel'⟩ :=
      exists_support_sameBlock_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ c
        hcover₁ hcover₂ hV hσ'
    have hposσ : σ.symm r = τ.symm r := symm_eq_of_sameBlock_of_mem hblock hrV
    have hposσ' : σ'.symm r = τ'.symm r := symm_eq_of_sameBlock_of_mem hblock' hrV
    have hposneσ : σ'.symm r ≠ σ.symm r := by
      exact symm_mul_edgePerm_ne_of_mem (w := w₁) (e := e) hr₁
    have hposneτ : τ.symm r ≠ τ'.symm r := by
      intro heq
      apply hposneσ.symm
      calc
        σ.symm r = τ.symm r := hposσ
        _ = τ'.symm r := heq
        _ = σ'.symm r := hposσ'.symm
    have horτ := pairOrientation_of_edgeLabelPair_eq
      (cubeVec_support_pairOrientation l₂ hl₂ w₂ τ hτ e he₂) hpair₂ hrb₂
    have horτ' := pairOrientation_of_edgeLabelPair_eq
      (cubeVec_support_pairOrientation l₂ hl₂ w₂ τ' hτ' e he₂) hpair₂ hrb₂
    have hreverse := lt_pairOrientation_iff_not_of_pos_ne
      (ρ := τ) (τ := τ') (i := e.pos) (j := e.succ) (a := r) (b := b₂)
      rfl horτ horτ' hposneτ
    have hflip := lt_mul_edgePerm_iff_of_ne (w := w₁) (e := e)
      (a := r) (b := b₂) hr₁ hb₂pair.1 hb₂pair.2
    have hcomp := (sameBlock_iff_incidentCompare V w₁ τ).mp hblock r b₂
      (Or.inl hrV)
    have hcomp' := (sameBlock_iff_incidentCompare V σ' τ').mp hblock' r b₂
      (Or.inl hrV)
    have hBB' : ((τ.symm r).val < (τ.symm b₂).val ↔
        (τ'.symm r).val < (τ'.symm b₂).val) := hcomp.symm.trans (hflip.trans hcomp')
    by_cases hB : (τ.symm r).val < (τ.symm b₂).val
    · have hB' := hBB'.mp hB
      exact (hreverse.mp hB) hB'
    · have hnotB' : ¬ ((τ'.symm r).val < (τ'.symm b₂).val) := by
        intro hB'
        exact hB (hBB'.mpr hB')
      exact hB (hreverse.mpr hnotB')

/-- Left-to-right inclusion of the label matchings forced by an undetected
common covered set. -/
lemma cubePairs_subset_of_not_detected_add_smul
    {l₁ l₂ : List (Edge m)} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) {c : F} (hc : c ≠ 0) {V : Finset (Fin m)}
    (hcover₁ : EdgeCover l₁ w₁ V) (hcover₂ : EdgeCover l₂ w₂ V)
    (hV : ¬ Detected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) V) :
    cubePairs l₁ w₁ ⊆ cubePairs l₂ w₂ := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := mem_cubePairs.mp hp
  rcases hcover₁ e he with hrV | hrV
  · have hr₁ : w₁ e.pos = w₁ e.pos ∨ w₁ e.pos = w₁ e.succ := Or.inl rfl
    obtain ⟨e₂, he₂, heq, hr₂⟩ :=
      paired_edge_eq_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ hc
        hcover₁ hcover₂ hV hrV he hr₁
    subst e₂
    have hmate := mate_eq_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ hc
      hcover₁ hcover₂ hV hrV he he₂ hr₁ hr₂
    exact mem_cubePairs.mpr ⟨e, he₂, hmate⟩
  · have hr₁ : w₁ e.succ = w₁ e.pos ∨ w₁ e.succ = w₁ e.succ := Or.inr rfl
    obtain ⟨e₂, he₂, heq, hr₂⟩ :=
      paired_edge_eq_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ hc
        hcover₁ hcover₂ hV hrV he hr₁
    subst e₂
    have hmate := mate_eq_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ hc
      hcover₁ hcover₂ hV hrV he he₂ hr₁ hr₂
    exact mem_cubePairs.mpr ⟨e, he₂, hmate⟩

/-- A nonzero scalar multiple preserves detection. -/
lemma detected_smul_of_ne_zero {α : Equiv.Perm (Fin m) → F} {c : F} (hc : c ≠ 0)
    {U : Finset (Fin m)} (h : Detected α U) : Detected (c • α) U := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, ?_⟩
  rw [partSum_smul]
  exact mul_ne_zero hc hσ

/-- At a common covered undetected set, the two cubes have the same label
matching. -/
theorem cubePairs_eq_of_not_detected_add_smul
    {l₁ l₂ : List (Edge m)} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) {c : F} (hc : c ≠ 0) {V : Finset (Fin m)}
    (hcover₁ : EdgeCover l₁ w₁ V) (hcover₂ : EdgeCover l₂ w₂ V)
    (hV : ¬ Detected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) V) :
    cubePairs l₁ w₁ = cubePairs l₂ w₂ := by
  have hleft : cubePairs l₁ w₁ ⊆ cubePairs l₂ w₂ :=
    cubePairs_subset_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ hc
      hcover₁ hcover₂ hV
  have hV' : ¬ Detected (cubeVec (F := F) l₂ w₂ +
      c⁻¹ • cubeVec (F := F) l₁ w₁) V := by
    intro hdet
    apply hV
    have hvec : cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂ =
        c • (cubeVec (F := F) l₂ w₂ + c⁻¹ • cubeVec (F := F) l₁ w₁) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul, add_comm]
    rw [hvec]
    exact detected_smul_of_ne_zero hc hdet
  have hright : cubePairs l₂ w₂ ⊆ cubePairs l₁ w₁ :=
    cubePairs_subset_of_not_detected_add_smul hl₂ hl₁ w₂ w₁
      (inv_ne_zero hc) hcover₂ hcover₁ hV'
  exact Finset.Subset.antisymm hleft hright

/-! ## Reordering and base flips -/

/-- A disjoint-edge list has no duplicate entries. -/
lemma nodup_of_disjointEdges {l : List (Edge m)} (hl : DisjointEdges l) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons e rest ih =>
      have htail := disjointEdges_tail hl
      have hhead := disjointEdges_head hl
      rw [List.nodup_cons]
      refine ⟨?_, ih htail⟩
      intro he
      exact edgeDisjoint_ne (hhead e he) rfl

/-- Flipping the base by any sublist of cube edges only changes the cube by a
sign. -/
def flipWord {m : ℕ} (w : Equiv.Perm (Fin m)) : List (Edge m) → Equiv.Perm (Fin m)
  | [] => w
  | e :: rest => flipWord (w * edgePerm e) rest

lemma flipWord_cubeVec_eq_smul {l : List (Edge m)} (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) :
    ∀ (edges : List (Edge m)), (∀ e ∈ edges, e ∈ l) →
      ∃ s : F, (s = 1 ∨ s = -1) ∧
        cubeVec (F := F) l (flipWord w edges) = s • cubeVec (F := F) l w := by
  intro edges
  induction edges generalizing w with
  | nil =>
      intro _hsub
      refine ⟨1, Or.inl rfl, ?_⟩
      simp only [flipWord, one_smul]
  | cons e rest ih =>
      intro hsub
      have he : e ∈ l := hsub e (List.mem_cons_self)
      have hrest : ∀ f ∈ rest, f ∈ l := fun f hf => hsub f (List.mem_cons_of_mem _ hf)
      obtain ⟨s, hs, hcube⟩ := ih (w * edgePerm e) hrest
      have hneg : cubeVec (F := F) l (w * edgePerm e) =
          -cubeVec (F := F) l w := by
        funext σ
        exact cubeVec_base_edge_eq_neg l hl w σ e he
      refine ⟨-s, ?_, ?_⟩
      · rcases hs with h | h
        · right; rw [h]
        · left; rw [h]; ring
      · change cubeVec (F := F) l (flipWord (w * edgePerm e) rest) = (-s) • cubeVec (F := F) l w
        rw [hcube, hneg, smul_neg, neg_smul]

/-- Flipping a disjoint edge list fixes any position outside all its edges. -/
lemma flipWord_fixed_outside (w : Equiv.Perm (Fin m)) :
    ∀ (edges : List (Edge m)) (i : Fin m),
      (∀ e ∈ edges, i ≠ e.pos ∧ i ≠ e.succ) →
      flipWord w edges i = w i := by
  intro edges
  induction edges generalizing w with
  | nil => intro i _; rfl
  | cons e rest ih =>
      intro i hi
      have hie := hi e (List.mem_cons_self)
      have hrest : ∀ f ∈ rest, i ≠ f.pos ∧ i ≠ f.succ :=
        fun f hf => hi f (List.mem_cons_of_mem _ hf)
      change flipWord (w * edgePerm e) rest i = w i
      rw [ih (w * edgePerm e) i hrest]
      rw [Equiv.Perm.mul_apply, edgePerm_apply_of_ne e hie.1 hie.2]

/-- Flipping a sublist of a disjoint-edge list at an endpoint of a member edge
swaps the two endpoint labels. -/
lemma flipWord_apply_endpoint_of_mem {l : List (Edge m)} (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) (S : List (Edge m))
    (hS : ∀ e ∈ S, e ∈ l) (hSnodup : S.Nodup)
    {e : Edge m} (heS : e ∈ S) :
    flipWord w S e.pos = w e.succ ∧ flipWord w S e.succ = w e.pos := by
  induction S generalizing w with
  | nil => exact (List.not_mem_nil heS).elim
  | cons f rest ih =>
      have hfS : f ∈ l := hS f (List.mem_cons_self)
      have hrestSub : ∀ g ∈ rest, g ∈ l := fun g hg => hS g (List.mem_cons_of_mem _ hg)
      have hrestNodup : rest.Nodup := (List.nodup_cons.mp hSnodup).2
      by_cases hfe : f = e
      · subst f
        have heNotRest : e ∉ rest := (List.nodup_cons.mp hSnodup).1
        have hfix := flipWord_fixed_outside (w * edgePerm e) rest e.pos (by
          intro g hg
          constructor
          · intro hpos
            have hdis := edgeDisjoint_of_disjointEdges_of_mem hl hfS (hrestSub g hg)
              (fun h => heNotRest (h ▸ hg))
            exact edgeDisjoint_pos_ne hdis hpos
          · intro hsucc
            have hdis := edgeDisjoint_of_disjointEdges_of_mem hl hfS (hrestSub g hg)
              (fun h => heNotRest (h ▸ hg))
            exact edgeDisjoint_pos_ne_succ hdis hsucc)
        have hfixSucc := flipWord_fixed_outside (w * edgePerm e) rest e.succ (by
          intro g hg
          constructor
          · intro hpos
            have hdis := edgeDisjoint_of_disjointEdges_of_mem hl hfS (hrestSub g hg)
              (fun h => heNotRest (h ▸ hg))
            exact edgeDisjoint_succ_ne_pos hdis hpos
          · intro hsucc
            have hdis := edgeDisjoint_of_disjointEdges_of_mem hl hfS (hrestSub g hg)
              (fun h => heNotRest (h ▸ hg))
            exact edgeDisjoint_succ_ne_succ hdis hsucc)
        constructor
        · change flipWord (w * edgePerm e) rest e.pos = w e.succ
          rw [hfix, Equiv.Perm.mul_apply, edgePerm_apply_pos]
        · change flipWord (w * edgePerm e) rest e.succ = w e.pos
          rw [hfixSucc, Equiv.Perm.mul_apply, edgePerm_apply_succ]
      · have heRest : e ∈ rest := by
          rcases List.mem_cons.mp heS with h | h
          · exact (hfe h.symm).elim
          · exact h
        have hfdisj : EdgeDisjoint f e :=
          edgeDisjoint_of_disjointEdges_of_mem hl hfS (hrestSub e heRest) hfe
        obtain ⟨ihpos, ihsucc⟩ := ih (w * edgePerm f) hrestSub hrestNodup heRest
        constructor
        · change flipWord (w * edgePerm f) rest e.pos = w e.succ
          rw [ihpos]
          rw [Equiv.Perm.mul_apply, edgePerm_apply_of_ne f]
          · intro h; exact edgeDisjoint_succ_ne_pos (edgeDisjoint_symm hfdisj) h
          · intro h; exact edgeDisjoint_succ_ne_succ (edgeDisjoint_symm hfdisj) h
        · change flipWord (w * edgePerm f) rest e.succ = w e.pos
          rw [ihsucc]
          rw [Equiv.Perm.mul_apply, edgePerm_apply_of_ne f]
          · intro h; exact edgeDisjoint_pos_ne (edgeDisjoint_symm hfdisj) h
          · intro h; exact edgeDisjoint_pos_ne_succ (edgeDisjoint_symm hfdisj) h

/-- Flipping a sublist of a disjoint-edge list at an endpoint of a member edge
that is not in the sublist leaves both endpoint positions fixed. -/
lemma flipWord_apply_endpoint_of_not_mem {l : List (Edge m)} (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) (S : List (Edge m))
    (hS : ∀ e ∈ S, e ∈ l) {e : Edge m} (heL : e ∈ l) (heS : e ∉ S) :
    flipWord w S e.pos = w e.pos ∧ flipWord w S e.succ = w e.succ := by
  induction S generalizing w with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rest ih =>
      have hfS : f ∈ l := hS f (List.mem_cons_self)
      have hrestSub : ∀ g ∈ rest, g ∈ l := fun g hg => hS g (List.mem_cons_of_mem _ hg)
      have hfe : f ≠ e := by
        intro h; apply heS; rw [h]; exact List.mem_cons_self
      have heRest : e ∉ rest := fun h => heS (List.mem_cons_of_mem _ h)
      have hdis := edgeDisjoint_of_disjointEdges_of_mem hl hfS heL hfe
      obtain ⟨ihpos, ihsucc⟩ := ih (w * edgePerm f) hrestSub heRest
      constructor
      · change flipWord (w * edgePerm f) rest e.pos = w e.pos
        rw [ihpos, Equiv.Perm.mul_apply, edgePerm_apply_of_ne f]
        · intro h; exact edgeDisjoint_pos_ne (edgeDisjoint_symm hdis) h
        · intro h; exact edgeDisjoint_pos_ne_succ (edgeDisjoint_symm hdis) h
      · change flipWord (w * edgePerm f) rest e.succ = w e.succ
        rw [ihsucc, Equiv.Perm.mul_apply, edgePerm_apply_of_ne f]
        · intro h; exact edgeDisjoint_succ_ne_pos (edgeDisjoint_symm hdis) h
        · intro h; exact edgeDisjoint_succ_ne_succ (edgeDisjoint_symm hdis) h

/-- A permutation of a disjoint-edge list is again disjoint. -/
lemma disjointEdges_of_perm {l₁ l₂ : List (Edge m)} (p : List.Perm l₁ l₂)
    (hl₁ : DisjointEdges l₁) : DisjointEdges l₂ := by
  induction p with
  | nil => exact hl₁
  | cons x p ih =>
      have htail := ih (disjointEdges_tail hl₁)
      apply disjointEdges_cons htail
      intro f hf
      have hf₁ : f ∈ _ := (p.mem_iff).mpr hf
      exact disjointEdges_head hl₁ f hf₁
  | swap x y l =>
      have htail := disjointEdges_tail hl₁
      have hy := disjointEdges_head hl₁
      have hx := disjointEdges_head htail
      have hl : DisjointEdges l := disjointEdges_tail htail
      apply disjointEdges_cons
      · apply disjointEdges_cons hl
        intro g hg
        exact hy g (List.mem_cons_of_mem x hg)
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hgl
        · exact edgeDisjoint_symm (hy x List.mem_cons_self)
        · exact hx g hgl
  | trans p q ihp ihq => exact ihq (ihp hl₁)

/-- A permutation of a disjoint-edge list preserves its cube vector. -/
lemma cubeVec_eq_of_perm {l₁ l₂ : List (Edge m)} (p : List.Perm l₁ l₂)
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂) (w : Equiv.Perm (Fin m)) :
    cubeVec (F := F) l₁ w = cubeVec (F := F) l₂ w := by
  induction p generalizing w with
  | nil => rfl
  | cons x p ih =>
      funext σ
      simp only [cubeVec_cons]
      rw [ih (disjointEdges_tail hl₁) (disjointEdges_tail hl₂) w,
        ih (disjointEdges_tail hl₁) (disjointEdges_tail hl₂) (w * edgePerm x)]
  | swap x y l =>
      have htail := disjointEdges_tail hl₁
      have hxy : EdgeDisjoint x y :=
        edgeDisjoint_symm (disjointEdges_head hl₁ x List.mem_cons_self)
      funext σ
      simp only [cubeVec_cons]
      have hcomm : (w * edgePerm x) * edgePerm y =
          (w * edgePerm y) * edgePerm x := by
        rw [mul_assoc, mul_assoc, edgePerm_mul_comm hxy]
      rw [hcomm]
      ring
  | trans p q ihp ihq =>
      have hmid : DisjointEdges _ := disjointEdges_of_perm p hl₁
      exact (ihp hl₁ hmid w).trans (ihq hmid hl₂ w)

/-! ## Edge slots and free labels -/

/-- Negating and inverting the coefficient swaps the two cube summands without
changing whether the set is detected. -/
lemma notDetected_swap {α β : Equiv.Perm (Fin m) → F} {c : F} (hc : c ≠ 0)
    {V : Finset (Fin m)}
    (h : ¬ Detected (α + c • β) V) :
    ¬ Detected (β + c⁻¹ • α) V := by
  intro hdet
  apply h
  have hvec : α + c • β = c • (β + c⁻¹ • α) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul, add_comm]
  rw [hvec]
  exact detected_smul_of_ne_zero hc hdet

/-- At a common covered undetected set, the two edge lists occupy the same
position slots and the two base words assign the same label pair to each slot. -/
lemma edgeSet_and_pairs_eq_of_not_detected_add_smul
    {l₁ l₂ : List (Edge m)} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) {c : F} (hc : c ≠ 0) {V : Finset (Fin m)}
    (hcover₁ : EdgeCover l₁ w₁ V) (hcover₂ : EdgeCover l₂ w₂ V)
    (hV : ¬ Detected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) V) :
    l₁.toFinset = l₂.toFinset ∧
      ∀ e ∈ l₁, edgeLabelPair w₁ e = edgeLabelPair w₂ e ∧ e ∈ l₂ := by
  have hV' : ¬ Detected (cubeVec (F := F) l₂ w₂ +
      c⁻¹ • cubeVec (F := F) l₁ w₁) V :=
    notDetected_swap hc hV
  have hleft : ∀ e ∈ l₁, edgeLabelPair w₁ e = edgeLabelPair w₂ e ∧ e ∈ l₂ := by
    intro e he
    rcases hcover₁ e he with hrV | hrV
    · have hr₁ : w₁ e.pos = w₁ e.pos ∨ w₁ e.pos = w₁ e.succ := Or.inl rfl
      obtain ⟨e₂, he₂, heq, hr₂⟩ :=
        paired_edge_eq_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ hc
          hcover₁ hcover₂ hV hrV he hr₁
      subst e₂
      have hmate := mate_eq_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ hc
        hcover₁ hcover₂ hV hrV he he₂ hr₁ hr₂
      exact ⟨hmate, he₂⟩
    · have hr₁ : w₁ e.succ = w₁ e.pos ∨ w₁ e.succ = w₁ e.succ := Or.inr rfl
      obtain ⟨e₂, he₂, heq, hr₂⟩ :=
        paired_edge_eq_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ hc
          hcover₁ hcover₂ hV hrV he hr₁
      subst e₂
      have hmate := mate_eq_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ hc
        hcover₁ hcover₂ hV hrV he he₂ hr₁ hr₂
      exact ⟨hmate, he₂⟩
  have hright : ∀ e ∈ l₂, edgeLabelPair w₂ e = edgeLabelPair w₁ e ∧ e ∈ l₁ := by
    intro e he
    rcases hcover₂ e he with hrV | hrV
    · have hr₂ : w₂ e.pos = w₂ e.pos ∨ w₂ e.pos = w₂ e.succ := Or.inl rfl
      obtain ⟨e₁, he₁, heq, hr₁⟩ :=
        paired_edge_eq_of_not_detected_add_smul hl₂ hl₁ w₂ w₁ (inv_ne_zero hc)
          hcover₂ hcover₁ hV' hrV he hr₂
      subst e₁
      have hmate := mate_eq_of_not_detected_add_smul hl₂ hl₁ w₂ w₁ (inv_ne_zero hc)
        hcover₂ hcover₁ hV' hrV he he₁ hr₂ hr₁
      exact ⟨hmate, he₁⟩
    · have hr₂ : w₂ e.succ = w₂ e.pos ∨ w₂ e.succ = w₂ e.succ := Or.inr rfl
      obtain ⟨e₁, he₁, heq, hr₁⟩ :=
        paired_edge_eq_of_not_detected_add_smul hl₂ hl₁ w₂ w₁ (inv_ne_zero hc)
          hcover₂ hcover₁ hV' hrV he hr₂
      subst e₁
      have hmate := mate_eq_of_not_detected_add_smul hl₂ hl₁ w₂ w₁ (inv_ne_zero hc)
        hcover₂ hcover₁ hV' hrV he he₁ hr₂ hr₁
      exact ⟨hmate, he₁⟩
  have hset : l₁.toFinset = l₂.toFinset := by
    ext e
    rw [List.mem_toFinset, List.mem_toFinset]
    constructor
    · intro he; exact (hleft e he).2
    · intro he; exact (hright e he).2
  exact ⟨hset, hleft⟩

/-- If the two cubes have the same label matching, a label unpaired in the
first cube is unpaired in the second cube as well. -/
lemma free_right_of_cubePairs_eq
    {l₁ l₂ : List (Edge m)} {w₁ w₂ : Equiv.Perm (Fin m)} {r : Fin m}
    (hP : cubePairs l₁ w₁ = cubePairs l₂ w₂)
    (hfree₁ : ∀ e ∈ l₁, r ≠ w₁ e.pos ∧ r ≠ w₁ e.succ) :
    ∀ e ∈ l₂, r ≠ w₂ e.pos ∧ r ≠ w₂ e.succ := by
  intro e he
  constructor
  · intro hpos
    have hmem₂ : edgeLabelPair w₂ e ∈ cubePairs l₂ w₂ :=
      mem_cubePairs.mpr ⟨e, he, rfl⟩
    have hmem₁ : edgeLabelPair w₂ e ∈ cubePairs l₁ w₁ := by rw [hP]; exact hmem₂
    obtain ⟨f, hf, hp⟩ := mem_cubePairs.mp hmem₁
    have hrp : r ∈ edgeLabelPair w₂ e := by
      rw [edgeLabelPair_eq_pair, ← hpos]
      exact Finset.mem_insert_self _ _
    have hrp₁ : r ∈ edgeLabelPair w₁ f := by rwa [hp] at hrp
    rw [edgeLabelPair_eq_pair] at hrp₁
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrp₁
    rcases hrp₁ with h | h
    · exact (hfree₁ f hf).1 h
    · exact (hfree₁ f hf).2 h
  · intro hsucc
    have hmem₂ : edgeLabelPair w₂ e ∈ cubePairs l₂ w₂ :=
      mem_cubePairs.mpr ⟨e, he, rfl⟩
    have hmem₁ : edgeLabelPair w₂ e ∈ cubePairs l₁ w₁ := by rw [hP]; exact hmem₂
    obtain ⟨f, hf, hp⟩ := mem_cubePairs.mp hmem₁
    have hrp : r ∈ edgeLabelPair w₂ e := by
      rw [edgeLabelPair_eq_pair, ← hsucc]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hrp₁ : r ∈ edgeLabelPair w₁ f := by rwa [hp] at hrp
    rw [edgeLabelPair_eq_pair] at hrp₁
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrp₁
    rcases hrp₁ with h | h
    · exact (hfree₁ f hf).1 h
    · exact (hfree₁ f hf).2 h

/-- The position pair of a label pair determines whether the two base words
agree or swap the two endpoints. -/
lemma pair_endpoint_relations {w₁ w₂ : Equiv.Perm (Fin m)} {e : Edge m}
    (hpair : ({w₁ e.pos, w₁ e.succ} : Finset (Fin m)) =
      {w₂ e.pos, w₂ e.succ}) :
    (w₂ e.pos = w₁ e.pos ∧ w₂ e.succ = w₁ e.succ) ∨
      (w₂ e.pos = w₁ e.succ ∧ w₂ e.succ = w₁ e.pos) := by
  have hpos : w₂ e.pos ∈ ({w₁ e.pos, w₁ e.succ} : Finset (Fin m)) := by
    rw [hpair]
    exact Finset.mem_insert_self _ _
  have hsucc : w₂ e.succ ∈ ({w₁ e.pos, w₁ e.succ} : Finset (Fin m)) := by
    rw [hpair]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpos hsucc
  have hne : w₂ e.pos ≠ w₂ e.succ := by
    intro h
    exact Edge.pos_ne_succ e (w₂.injective h)
  rcases hpos with hp | hp
  · left
    refine ⟨hp, ?_⟩
    rcases hsucc with hs | hs
    · exact (hne (hp.trans hs.symm)).elim
    · exact hs
  · right
    refine ⟨hp, ?_⟩
    rcases hsucc with hs | hs
    · exact hs
    · exact (hne (hp.trans hs.symm)).elim

/-- If the base words agree on every free position and assign the same label
pair to each edge slot, then one is obtained from the other by flipping the
edge slots with reversed orientation. -/
lemma flipWord_reconstruct {l : List (Edge m)} (hl : DisjointEdges l)
    (w₁ w₂ : Equiv.Perm (Fin m))
    (hfree : ∀ i : Fin m, (∀ e ∈ l, i ≠ e.pos ∧ i ≠ e.succ) → w₁ i = w₂ i)
    (hpair : ∀ e ∈ l, ({w₁ e.pos, w₁ e.succ} : Finset (Fin m)) =
      {w₂ e.pos, w₂ e.succ}) :
    flipWord w₁ (l.filter (fun e => decide (w₂ e.pos ≠ w₁ e.pos))) = w₂ := by
  classical
  let S : List (Edge m) := l.filter (fun e => decide (w₂ e.pos ≠ w₁ e.pos))
  have hSsub : ∀ e ∈ S, e ∈ l := by
    intro e he
    exact (List.mem_filter.mp he).1
  have hSnodup : S.Nodup :=
    (List.filter_sublist (p := fun e => decide (w₂ e.pos ≠ w₁ e.pos))).nodup
      (nodup_of_disjointEdges hl)
  ext i
  by_cases hout : ∀ e ∈ l, i ≠ e.pos ∧ i ≠ e.succ
  · have hfix := flipWord_fixed_outside w₁ S i (by
      intro e he
      exact hout e (hSsub e he))
    rw [show flipWord w₁ S i = w₁ i from hfix, hfree i hout]
  · have hex : ∃ e : Edge m, e ∈ l ∧ ¬ (i ≠ e.pos ∧ i ≠ e.succ) := by
      by_contra hn
      apply hout
      intro e he
      by_contra hnot
      exact hn ⟨e, he, hnot⟩
    obtain ⟨e, he, hnot⟩ := hex
    have hi : i = e.pos ∨ i = e.succ := by
      by_contra h
      apply hnot
      constructor
      · intro hpos
        exact h (Or.inl hpos)
      · intro hsucc
        exact h (Or.inr hsucc)
    rcases pair_endpoint_relations (hpair e he) with hagree | hswap
    · have hnot : e ∉ S := by
        intro heS
        have hcond := (List.mem_filter.mp heS).2
        simp only [decide_eq_true_eq] at hcond
        exact hcond hagree.1
      have hfix := flipWord_apply_endpoint_of_not_mem hl w₁ S hSsub he hnot
      rcases hi with rfl | rfl
      · rw [hfix.1, hagree.1]
      · rw [hfix.2, hagree.2]
    · have hcond : decide (w₂ e.pos ≠ w₁ e.pos) = true := by
        rw [decide_eq_true_eq]
        intro h
        rw [hswap.1] at h
        exact (Edge.pos_ne_succ e) (w₁.injective h).symm
      have heS : e ∈ S := List.mem_filter.mpr ⟨he, hcond⟩
      have hflip := flipWord_apply_endpoint_of_mem hl w₁ S hSsub hSnodup heS
      rcases hi with rfl | rfl
      · rw [hflip.1, hswap.1]
      · rw [hflip.2, hswap.2]

/-- Every scalar multiple of a cube is middle-connected as soon as the scalar
is nonzero. -/
lemma middleConnected_smul_cubeVec_of_ne_zero {q : ℕ} {l : List (Edge (2 * q))}
    (hl : DisjointEdges l) (w : Equiv.Perm (Fin (2 * q))) {a : F} (ha : a ≠ 0) :
    MiddleConnected (a • cubeVec (F := F) l w) q (q + 1) := by
  have hD : MatchingDetected (a • cubeVec (F := F) l w) (cubePairs l w) := by
    intro U
    constructor
    · intro hdet
      have hdet' : Detected (cubeVec (F := F) l w) U := by
        have hinv := detected_smul_of_ne_zero (inv_ne_zero ha) hdet
        have hvec : a⁻¹ • (a • cubeVec (F := F) l w) = cubeVec (F := F) l w := by
          rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        rwa [hvec] at hinv
      exact (matchingDetected_cubeVec (F := F) hl w U).mp hdet'
    · intro hcov
      exact detected_smul_of_ne_zero ha ((matchingDetected_cubeVec (F := F) hl w U).mpr hcov)
  exact middleConnected_of_matchingDetected (Nat.le_refl (q + 1))
    (pairMatching_cubePairs hl w) hD

/-! ## Middle paths inside one matching at the middle cardinality -/

/-- Covers of one fixed pair matching form a connected subgraph of the detected
middle graph, using only detection at `q`-sets. -/
lemma middlePath_of_pairCover_q {q : ℕ}
    {α : Equiv.Perm (Fin m) → F}
    {P : Finset (Finset (Fin m))} (hP : PairMatching P)
    (hdet : ∀ U : Finset (Fin m), U.card = q → PairCover P U → Detected α U)
    {T V : Finset (Fin m)} (hTcard : T.card = q) (hVcard : V.card = q)
    (hT : PairCover P T) (hV : PairCover P V) :
    Relation.ReflTransGen (MiddleStep α q (q + 1)) T V := by
  suffices Main : ∀ n : ℕ, ∀ T V : Finset (Fin m), (T \ V).card = n →
      T.card = q → V.card = q → PairCover P T → PairCover P V →
      Relation.ReflTransGen (MiddleStep α q (q + 1)) T V by
    exact Main (T \ V).card T V rfl hTcard hVcard hT hV
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro T V hdist hTcard hVcard hT hV
      by_cases hEq : T = V
      · subst V
        exact Relation.ReflTransGen.refl
      have hnotSub : ¬ T ⊆ V := by
        intro hsub
        apply hEq
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hTcard, hVcard])
      obtain ⟨a, haT, haV⟩ := Finset.not_subset.mp hnotSub
      obtain ⟨b, hbV, hbT, hT'cover⟩ :=
        pairCover_targetedExchange hP hTcard hVcard hT hV haT haV
      let T' := insert b (T.erase a)
      have hstepCard : CardStep q (q + 1) T T' :=
        cardStep_erase_insert haT hbT hTcard (Nat.le_refl (q + 1))
      have hT'card : T'.card = q := hstepCard.2.1
      have hstep : MiddleStep α q (q + 1) T T' :=
        ⟨hTcard, hT'card, hdet T hTcard hT, hdet T' hT'card hT'cover,
          hstepCard.2.2⟩
      have hcloseSub : T' \ V ⊆ T \ V := by
        intro x hx
        have hxT' := (Finset.mem_sdiff.mp hx).1
        have hxNotV := (Finset.mem_sdiff.mp hx).2
        rcases Finset.mem_insert.mp hxT' with rfl | hxErase
        · exact (hxNotV hbV).elim
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hxErase, hxNotV⟩
      have haT' : a ∉ T' := by
        intro ha
        rcases Finset.mem_insert.mp ha with hba | haErase
        · apply hbT
          rw [← hba]
          exact haT
        · exact (Finset.mem_erase.mp haErase).1 rfl
      have haDiff : a ∈ T \ V := Finset.mem_sdiff.mpr ⟨haT, haV⟩
      have haNotDiff : a ∉ T' \ V := fun h => haT' (Finset.mem_sdiff.mp h).1
      have hstrict : T' \ V ⊂ T \ V :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hcloseSub, by
          intro heq
          apply haNotDiff
          rw [heq]
          exact haDiff⟩
      have hcloser : (T' \ V).card < (T \ V).card :=
        Finset.card_lt_card hstrict
      have hrec : Relation.ReflTransGen (MiddleStep α q (q + 1)) T' V := by
        apply ih (T' \ V).card ?_ T' V rfl hT'card hVcard hT'cover hV
        rw [← hdist]
        exact hcloser
      exact (Relation.ReflTransGen.single hstep).trans hrec

/-- The zero coefficient vector has the (vacuous) middle-connectivity
property. -/
lemma middleConnected_zero_vector {α : Equiv.Perm (Fin m) → F} {q u : ℕ}
    (h : α = 0) : MiddleConnected α q u := by
  subst α
  intro T V _hTcard _hVcard hT _
  rcases hT with ⟨σ, hσ⟩
  exact (hσ (partSum_zero (F := F) T σ)).elim

/-! ## Full assembly for two cubes -/

/-- **Two-cube middle connectivity over every field.**  For any two
disjoint-edge cubes and every scalar coefficient, the detected middle graph of
their combination is connected. -/
theorem middleConnected_add_smul_cubeVec {q : ℕ} {F : Type*} [Field F]
    {l₁ l₂ : List (Edge (2 * q))} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin (2 * q))) (c : F) :
    MiddleConnected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂)
      q (q + 1) := by
  by_cases hc : c = 0
  · subst c
    rw [zero_smul, add_zero]
    exact middleConnected_cubeVec (Nat.le_refl (q + 1)) hl₁ w₁
  · let C₁ := cubeVec (F := F) l₁ w₁
    let C₂ := cubeVec (F := F) l₂ w₂
    let P₁ := cubePairs l₁ w₁
    let P₂ := cubePairs l₂ w₂
    by_cases hcancel : ∃ V : Finset (Fin (2 * q)),
        V.card = q ∧ EdgeCover l₁ w₁ V ∧ EdgeCover l₂ w₂ V ∧
          ¬ Detected (C₁ + c • C₂) V
    · obtain ⟨V, hVcard, hcov1, hcov2, hV⟩ := hcancel
      have hP_eq : P₁ = P₂ :=
        cubePairs_eq_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ hc hcov1 hcov2 hV
      obtain ⟨hEset, hpairs1⟩ :=
        edgeSet_and_pairs_eq_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ hc
          hcov1 hcov2 hV
      by_cases hfreeFixed : ∀ i : Fin (2 * q),
          (∀ e ∈ l₁, i ≠ e.pos ∧ i ≠ e.succ) → w₁ i = w₂ i
      · -- No free label moves: the two cubes are scalar multiples.
        have hpair2 : ∀ e ∈ l₂,
            ({w₁ e.pos, w₁ e.succ} : Finset (Fin (2 * q))) =
              {w₂ e.pos, w₂ e.succ} := by
          intro e he2
          have he1 : e ∈ l₁ := by
            have hmem : e ∈ l₂.toFinset := List.mem_toFinset.mpr he2
            rw [← hEset] at hmem
            exact List.mem_toFinset.mp hmem
          have hlabel := (hpairs1 e he1).1
          rw [edgeLabelPair_eq_pair, edgeLabelPair_eq_pair] at hlabel
          exact hlabel
        have hfree2 : ∀ i : Fin (2 * q),
            (∀ e ∈ l₂, i ≠ e.pos ∧ i ≠ e.succ) → w₁ i = w₂ i := by
          intro i hi2
          apply hfreeFixed i
          intro e he1
          exact hi2 e (hpairs1 e he1).2
        have hrec := flipWord_reconstruct hl₂ w₁ w₂ hfree2 hpair2
        let S : List (Edge (2 * q)) :=
          l₂.filter (fun e => decide (w₂ e.pos ≠ w₁ e.pos))
        have hSsub : ∀ e ∈ S, e ∈ l₂ := by
          intro e he
          exact (List.mem_filter.mp he).1
        obtain ⟨s, hs, hcube₂⟩ :=
          flipWord_cubeVec_eq_smul (F := F) hl₂ w₁ S hSsub
        have hcube₂' : cubeVec (F := F) l₂ w₂ = s • cubeVec (F := F) l₂ w₁ := by
          rw [← hrec]
          exact hcube₂
        have hperm : List.Perm l₁ l₂ :=
          List.perm_of_nodup_nodup_toFinset_eq
            (nodup_of_disjointEdges hl₁) (nodup_of_disjointEdges hl₂) hEset
        have hcube12 : cubeVec (F := F) l₂ w₁ = cubeVec (F := F) l₁ w₁ :=
          (cubeVec_eq_of_perm hperm hl₁ hl₂ w₁).symm
        have hC₂_eq : C₂ = s • C₁ := by
          change cubeVec (F := F) l₂ w₂ = s • cubeVec (F := F) l₁ w₁
          rw [hcube₂', hcube12]
        let lam : F := 1 + c * s
        have hsum_eq : C₁ + c • C₂ = lam • C₁ := by
          rw [hC₂_eq, smul_smul]
          change C₁ + (c * s) • C₁ = (1 + c * s) • C₁
          rw [add_smul, one_smul]
        by_cases hlam : lam = 0
        · rw [hsum_eq, hlam, zero_smul]
          exact middleConnected_zero_vector rfl
        · rw [hsum_eq]
          exact middleConnected_smul_cubeVec_of_ne_zero hl₁ w₁ hlam
      · -- A free label moves: it is a forcing label for the common matching.
        have hmove : ∃ i : Fin (2 * q),
            (∀ e ∈ l₁, i ≠ e.pos ∧ i ≠ e.succ) ∧ w₁ i ≠ w₂ i := by
          by_contra hn
          apply hfreeFixed
          intro i hi
          by_contra hne
          exact hn ⟨i, hi, hne⟩
        obtain ⟨i, hiout, hidiff⟩ := hmove
        let r : Fin (2 * q) := w₁ i
        have hfree₁ : ∀ e ∈ l₁, r ≠ w₁ e.pos ∧ r ≠ w₁ e.succ := by
          intro e he
          constructor
          · intro hr
            apply (hiout e he).1
            apply w₁.injective
            exact hr
          · intro hr
            apply (hiout e he).2
            apply w₁.injective
            exact hr
        have hfree₂ : ∀ e ∈ l₂, r ≠ w₂ e.pos ∧ r ≠ w₂ e.succ :=
          free_right_of_cubePairs_eq hP_eq hfree₁
        have hsymm_diff : w₁.symm r ≠ w₂.symm r := by
          intro heq
          apply hidiff
          have h1 : w₁.symm r = i := Equiv.symm_apply_apply w₁ i
          have hpos : w₂.symm r = i := by rw [← heq, h1]
          have h2 : w₂ i = r := by
            rw [← hpos]
            exact Equiv.apply_symm_apply w₂ r
          exact h2.symm
        have hsub : ∀ U : Finset (Fin (2 * q)), U.card = q →
            Detected (C₁ + c • C₂) U → PairCover P₁ U := by
          intro U _hUcard hdet
          by_contra hnot
          have hnd1 : ¬ Detected C₁ U := by
            intro h1
            exact hnot ((matchingDetected_cubeVec (F := F) hl₁ w₁ U).mp h1)
          have hnd2 : ¬ Detected C₂ U := by
            intro h2
            have hcov2U : PairCover P₂ U := (matchingDetected_cubeVec (F := F) hl₂ w₂ U).mp h2
            apply hnot
            rw [hP_eq]
            exact hcov2U
          rcases hdet with ⟨σ, hσ⟩
          apply hσ
          rw [partSum_add, partSum_smul]
          have z1 : partSum C₁ U σ = 0 := by
            by_contra hne
            exact hnd1 ⟨σ, hne⟩
          have z2 : partSum C₂ U σ = 0 := by
            by_contra hne
            exact hnd2 ⟨σ, hne⟩
          rw [z1, z2, mul_zero, add_zero]
        have hforce : ∀ U : Finset (Fin (2 * q)), U.card = q →
            PairCover P₁ U → r ∈ U → Detected (C₁ + c • C₂) U := by
          intro U _hUcard hcov hrU
          by_contra hUdet
          have hcov2 : PairCover P₂ U := by
            rw [← hP_eq]
            exact hcov
          have hcovE1 : EdgeCover l₁ w₁ U := edgeCover_of_pairCover_cubePairs hcov
          have hcovE2 : EdgeCover l₂ w₂ U := edgeCover_of_pairCover_cubePairs hcov2
          have hσ : C₁ w₁ ≠ 0 := by
            change cubeVec (F := F) l₁ w₁ w₁ ≠ 0
            rw [cubeVec_base l₁ hl₁ w₁]
            exact one_ne_zero
          obtain ⟨τ, hτ, hblock, _hcancel⟩ :=
            exists_support_sameBlock_of_not_detected_add_smul hl₁ hl₂ w₁ w₂ c
              hcovE1 hcovE2 hUdet hσ
          have hpos1 : w₁.symm r = τ.symm r :=
            symm_eq_of_sameBlock_of_mem hblock hrU
          have hpos2 : τ.symm r = w₂.symm r :=
            support_pos_of_unpaired hl₂ w₂ τ hτ hfree₂
          exact hsymm_diff (hpos1.trans hpos2)
        exact middleConnected_of_pairCover_forcing_label
          (pairMatching_cubePairs hl₁ w₁) hsub r hforce
    · -- No common middle cover cancels: detected sets are the union of the two cover families.
      have noCancel : ∀ W : Finset (Fin (2 * q)), W.card = q →
          EdgeCover l₁ w₁ W → EdgeCover l₂ w₂ W → Detected (C₁ + c • C₂) W := by
        intro W hWcard hc1 hc2
        by_contra hnd
        exact hcancel ⟨W, hWcard, hc1, hc2, hnd⟩
      have hdet1q : ∀ U : Finset (Fin (2 * q)), U.card = q →
          PairCover P₁ U → Detected (C₁ + c • C₂) U := by
        intro U hUcard hcov1
        have hc1 : EdgeCover l₁ w₁ U := edgeCover_of_pairCover_cubePairs hcov1
        by_cases hcov2 : PairCover P₂ U
        · exact noCancel U hUcard hc1 (edgeCover_of_pairCover_cubePairs hcov2)
        · obtain ⟨σ, hσ⟩ := (matchingDetected_cubeVec (F := F) hl₁ w₁ U).mpr hcov1
          refine ⟨σ, ?_⟩
          rw [partSum_add, partSum_smul]
          have hzero2 : partSum C₂ U σ = 0 := by
            by_contra hne
            exact hcov2 ((matchingDetected_cubeVec (F := F) hl₂ w₂ U).mp ⟨σ, hne⟩)
          rw [hzero2, mul_zero, add_zero]
          exact hσ
      have hdet2q : ∀ U : Finset (Fin (2 * q)), U.card = q →
          PairCover P₂ U → Detected (C₁ + c • C₂) U := by
        intro U hUcard hcov2
        have hc2 : EdgeCover l₂ w₂ U := edgeCover_of_pairCover_cubePairs hcov2
        by_cases hcov1 : PairCover P₁ U
        · exact noCancel U hUcard (edgeCover_of_pairCover_cubePairs hcov1) hc2
        · obtain ⟨σ, hσ⟩ := (matchingDetected_cubeVec (F := F) hl₂ w₂ U).mpr hcov2
          refine ⟨σ, ?_⟩
          rw [partSum_add, partSum_smul]
          have hzero1 : partSum C₁ U σ = 0 := by
            by_contra hne
            exact hcov1 ((matchingDetected_cubeVec (F := F) hl₁ w₁ U).mp ⟨σ, hne⟩)
          rw [hzero1, zero_add]
          exact mul_ne_zero hc hσ
      have hcov_or : ∀ U : Finset (Fin (2 * q)), U.card = q →
          Detected (C₁ + c • C₂) U → PairCover P₁ U ∨ PairCover P₂ U := by
        intro U hUcard hdet
        by_contra hno
        have hn1 : ¬ PairCover P₁ U := fun h1 => hno (Or.inl h1)
        have hn2 : ¬ PairCover P₂ U := fun h2 => hno (Or.inr h2)
        rcases hdet with ⟨σ, hσ⟩
        apply hσ
        rw [partSum_add, partSum_smul]
        have z1 : partSum C₁ U σ = 0 := by
          by_contra hne
          exact hn1 ((matchingDetected_cubeVec (F := F) hl₁ w₁ U).mp ⟨σ, hne⟩)
        have z2 : partSum C₂ U σ = 0 := by
          by_contra hne
          exact hn2 ((matchingDetected_cubeVec (F := F) hl₂ w₂ U).mp ⟨σ, hne⟩)
        rw [z1, z2, mul_zero, add_zero]
      obtain ⟨W, hWcard, hW1, hW2⟩ :=
        exists_common_cover_pairMatching (pairMatching_cubePairs hl₁ w₁)
          (pairMatching_cubePairs hl₂ w₂)
      have hpathToW : ∀ U : Finset (Fin (2 * q)), U.card = q →
          Detected (C₁ + c • C₂) U →
          Relation.ReflTransGen (MiddleStep (C₁ + c • C₂) q (q + 1)) U W := by
        intro U hUcard hdet
        rcases hcov_or U hUcard hdet with hcov1 | hcov2
        · exact middlePath_of_pairCover_q (pairMatching_cubePairs hl₁ w₁) hdet1q
            hUcard hWcard hcov1 hW1
        · exact middlePath_of_pairCover_q (pairMatching_cubePairs hl₂ w₂) hdet2q
            hUcard hWcard hcov2 hW2
      intro T V hTcard hVcard hTdet hVdet
      have hTW := hpathToW T hTcard hTdet
      have hVW := hpathToW V hVcard hVdet
      exact hTW.trans (reflTransGen_middleStep_symm hVW)

end Zpd.PaperM2.TwoCubeConnectivity
