import Research.Zpd.PaperNullstellensatzM2CubeFiltration
import Research.Zpd.PaperNullstellensatzM2SparseSupport

/-!
# Exact support size of a disjoint-edge cube

For a cube built from pairwise disjoint adjacent-position edges, the two
recursive supports at a cons edge are disjoint: every word in the first support
has the base label at the new edge position, while every word in the second
support has the swapped label.  Consequently the support cardinality doubles
at each edge.  Together with the canonical low-margin vanishing theorem this
shows that the exponential support bound is sharp over every field.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SupportEquality

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel

variable {m : ℕ} {F : Type*} [Field F]

/-- The false non-strict strengthening of small-support isolation: support at
most `2^t` would give a detected set of cardinality strictly below `t`. -/
def SupportIsolationAtMost (F : Type*) [Field F] (m t : ℕ) : Prop :=
  ∀ α : Equiv.Perm (Fin m) → F, α ≠ 0 → (wordSupport α).card ≤ 2 ^ t →
    ∃ U : Finset (Fin m), U.card < t ∧ Detected α U

/-- A nonzero word of the recursive cube has the base label at a new disjoint
head-edge position. -/
lemma apply_head_eq_base_of_cubeVec_ne_zero
    {e : Edge m} {rest : List (Edge m)}
    (hl : DisjointEdges (e :: rest)) {B σ : Equiv.Perm (Fin m)}
    (hne : cubeVec (F := F) rest B σ ≠ 0) :
    σ e.pos = B e.pos := by
  obtain ⟨hrest, hfrest⟩ := hl
  apply cubeVec_support_fixed_outside rest hrest B σ hne e.pos
  intro f hf
  have hef : EdgeDisjoint e f := hfrest f hf
  exact ⟨edgeDisjoint_pos_ne hef, edgeDisjoint_pos_ne_succ hef⟩

/-- The two recursive supports at a disjoint cons edge are disjoint. -/
lemma disjoint_wordSupport_cubeVec_cons
    {e : Edge m} {rest : List (Edge m)}
    (hl : DisjointEdges (e :: rest)) (w : Equiv.Perm (Fin m)) :
    Disjoint (wordSupport (cubeVec (F := F) rest w))
      (wordSupport (cubeVec (F := F) rest (w * edgePerm e))) := by
  apply Finset.disjoint_left.mpr
  intro σ hσ hτ
  have hσne : cubeVec (F := F) rest w σ ≠ 0 := mem_wordSupport.mp hσ
  have hτne : cubeVec (F := F) rest (w * edgePerm e) σ ≠ 0 :=
    mem_wordSupport.mp hτ
  have hposσ : σ e.pos = w e.pos :=
    apply_head_eq_base_of_cubeVec_ne_zero hl hσne
  have hposτ : σ e.pos = w e.succ := by
    have h := apply_head_eq_base_of_cubeVec_ne_zero hl hτne
    rw [Equiv.Perm.mul_apply, edgePerm_apply_pos] at h
    exact h
  apply Edge.pos_ne_succ e
  apply w.injective
  exact hposσ.symm.trans hposτ

/-- The support of a cons cube is the union of its two recursive supports. -/
lemma wordSupport_cubeVec_cons
    {e : Edge m} {rest : List (Edge m)}
    (hl : DisjointEdges (e :: rest)) (w : Equiv.Perm (Fin m)) :
    wordSupport (cubeVec (F := F) (e :: rest) w) =
      wordSupport (cubeVec (F := F) rest w) ∪
        wordSupport (cubeVec (F := F) rest (w * edgePerm e)) := by
  have hdis := disjoint_wordSupport_cubeVec_cons (F := F) hl w
  ext σ
  simp only [mem_wordSupport, Finset.mem_union]
  constructor
  · intro hne
    by_cases hA : cubeVec (F := F) rest w σ = 0
    · apply Or.inr
      intro hB
      apply hne
      rw [cubeVec_cons, hA, hB, sub_self]
    · exact Or.inl hA
  · rintro (hA | hB)
    · have hBzero : cubeVec (F := F) rest (w * edgePerm e) σ = 0 := by
        by_contra hBne
        exact False.elim (Finset.disjoint_left.mp hdis
          (mem_wordSupport.mpr hA) (mem_wordSupport.mpr hBne))
      rw [cubeVec_cons, hBzero, sub_zero]
      exact hA
    · have hAzero : cubeVec (F := F) rest w σ = 0 := by
        by_contra hAne
        exact False.elim (Finset.disjoint_left.mp hdis
          (mem_wordSupport.mpr hAne) (mem_wordSupport.mpr hB))
      rw [cubeVec_cons, hAzero, zero_sub]
      exact neg_ne_zero.mpr hB

/-- The empty cube is supported at exactly its base word. -/
lemma wordSupport_cubeVec_nil (w : Equiv.Perm (Fin m)) :
    wordSupport (cubeVec (F := F) [] w) = {w} := by
  ext σ
  simp only [mem_wordSupport, cubeVec_nil, Finset.mem_singleton]
  constructor
  · intro hne
    by_contra hσ
    rw [ite_eq_right hσ] at hne
    exact hne rfl
  · intro hσ
    subst σ
    rw [ite_eq_left rfl]
    exact one_ne_zero

/-- A disjoint-edge cube with `n` edges has exactly `2^n` support words over
every field, including characteristic two. -/
theorem card_wordSupport_cubeVec (l : List (Edge m))
    (hl : DisjointEdges l) (w : Equiv.Perm (Fin m)) :
    (wordSupport (cubeVec (F := F) l w)).card = 2 ^ l.length := by
  induction l generalizing w with
  | nil =>
      rw [wordSupport_cubeVec_nil, Finset.card_singleton, List.length_nil, pow_zero]
  | cons e rest ih =>
      obtain ⟨hrest, hfrest⟩ := hl
      have hlcons : DisjointEdges (e :: rest) := ⟨hrest, hfrest⟩
      rw [wordSupport_cubeVec_cons (F := F) hlcons,
        Finset.card_union_of_disjoint
          (disjoint_wordSupport_cubeVec_cons (F := F) hlcons w),
        ih hrest w, ih hrest (w * edgePerm e), List.length_cons, pow_succ]
      exact (Nat.mul_two (2 ^ rest.length)).symm

/-- Every disjoint-edge cube is nonzero, since its base coefficient is one. -/
lemma cubeVec_ne_zero (l : List (Edge m)) (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) : cubeVec (F := F) l w ≠ 0 := by
  intro hzero
  have hbase := cubeVec_base (F := F) l hl w
  rw [hzero] at hbase
  have hfalse : (0 : F) = 1 := by
    simpa only [Pi.zero_apply] using hbase
  exact zero_ne_one hfalse

/-- No set smaller than the number of cube edges detects the cube. -/
lemma not_detected_cubeVec_of_card_lt {t : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) (hlen : l.length = t) (w : Equiv.Perm (Fin m))
    {U : Finset (Fin m)} (hU : U.card < t) :
    ¬ Detected (cubeVec (F := F) l w) U := by
  rintro ⟨σ, hσ⟩
  exact hσ (partSum_cubeVec_eq_zero_of_card_lt hl hlen w hU σ)

/-- A nonempty disjoint-edge cube has total coefficient sum zero. -/
lemma sum_cubeVec_eq_zero_of_length_pos {l : List (Edge m)}
    (hl : DisjointEdges l) (w : Equiv.Perm (Fin m)) (hlen : 0 < l.length) :
    (∑ σ : Equiv.Perm (Fin m), cubeVec (F := F) l w σ) = 0 := by
  have hcard : (∅ : Finset (Fin m)).card < l.length := by
    rw [Finset.card_empty]
    exact hlen
  have hzero := partSum_cubeVec_eq_zero_of_card_lt
    (F := F) (t := l.length) hl rfl w hcard w
  rw [Zpd.PaperM2.StaircasePencil.partSum_empty] at hzero
  exact hzero

/-- The strict small-support isolation statement with both inequalities relaxed
to non-strict ones.  This follows by applying the canonical strict theorem at
depth `t + 1`. -/
theorem exists_isolatesIn_of_card_le_two_pow (t : ℕ) :
    ∀ S : Finset (Equiv.Perm (Fin m)), S.Nonempty → S.card ≤ 2 ^ t →
      ∃ U : Finset (Fin m), ∃ σ : Equiv.Perm (Fin m),
        U.card ≤ t ∧ σ ∈ S ∧ IsolatesIn S U σ := by
  intro S hS hcard
  have hpos : 0 < 2 ^ t := pow_pos zero_lt_two t
  have hpow : 2 ^ t < 2 ^ (t + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right hpos one_lt_two
  have hlt : S.card < 2 ^ (t + 1) := lt_of_le_of_lt hcard hpow
  obtain ⟨U, σ, hU, hσ, hiso⟩ :=
    exists_isolatesIn_of_card_lt_two_pow (t + 1) S hS hlt
  exact ⟨U, σ, Nat.le_of_lt_succ hU, hσ, hiso⟩

/-- Endpoint detected-set form: support at most `2^t` gives a detected set of
cardinality at most `t`. -/
theorem exists_detected_of_support_card_le_two_pow
    {α : Equiv.Perm (Fin m) → F} (hα : α ≠ 0) (t : ℕ)
    (hcard : (wordSupport α).card ≤ 2 ^ t) :
    ∃ U : Finset (Fin m), U.card ≤ t ∧ Detected α U := by
  have hpos : 0 < 2 ^ t := pow_pos zero_lt_two t
  have hpow : 2 ^ t < 2 ^ (t + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right hpos one_lt_two
  have hlt : (wordSupport α).card < 2 ^ (t + 1) :=
    lt_of_le_of_lt hcard hpow
  obtain ⟨U, hU, hdet⟩ :=
    exists_detected_of_support_card_lt_two_pow hα (t + 1) hlt
  exact ⟨U, Nat.le_of_lt_succ hU, hdet⟩

/-- At exact support `2^t`, vanishing below depth `t` forces the endpoint
detected set to have cardinality exactly `t`. -/
theorem exists_detected_card_eq_of_support_card_eq_two_pow
    {α : Equiv.Perm (Fin m) → F} (hα : α ≠ 0) (t : ℕ)
    (hcard : (wordSupport α).card = 2 ^ t)
    (hk : LowMarginKernel α t) :
    ∃ U : Finset (Fin m), U.card = t ∧ Detected α U := by
  obtain ⟨U, hUle, hdet⟩ := exists_detected_of_support_card_le_two_pow
    hα t hcard.le
  have hge : t ≤ U.card := by
    by_contra hnot
    have hlt : U.card < t := Nat.lt_of_not_ge hnot
    obtain ⟨σ, hσ⟩ := hdet
    exact hσ (hk U hlt σ)
  exact ⟨U, le_antisymm hUle hge, hdet⟩

/-- A top cube has exactly `2^q` support words. -/
theorem card_wordSupport_topCube {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) :
    (wordSupport (topCube (F := F) w)).card = 2 ^ q := by
  change (wordSupport (cubeVec (F := F) (topEdgeList q) w)).card = 2 ^ q
  rw [card_wordSupport_cubeVec (topEdgeList q) (disjointEdges_topEdgeList q) w]
  simp only [topEdgeList, List.length_ofFn]

/-- A top cube is nonzero over every field. -/
lemma topCube_ne_zero {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) :
    topCube (F := F) w ≠ 0 := by
  exact cubeVec_ne_zero (topEdgeList q) (disjointEdges_topEdgeList q) w

/-- A top cube lies in the low-margin kernel of depth `q`. -/
lemma lowMarginKernel_topCube {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) :
    LowMarginKernel (topCube (F := F) w) q := by
  intro U hU σ
  have hlen : (topEdgeList q).length = q := by
    simp only [topEdgeList, List.length_ofFn]
  change partSum (cubeVec (F := F) (topEdgeList q) w) U σ = 0
  exact partSum_cubeVec_eq_zero_of_card_lt
    (disjointEdges_topEdgeList q) hlen w hU σ

/-- Top cubes are explicit counterexamples to `SupportIsolationAtMost`: their
support is exactly `2^q`, but no set of cardinality below `q` detects them. -/
theorem not_supportIsolationAtMost_topCube {q : ℕ}
    (w : Equiv.Perm (Fin (2 * q))) :
    ¬ SupportIsolationAtMost F (2 * q) q := by
  intro h
  have hcard : (wordSupport (topCube (F := F) w)).card ≤ 2 ^ q := by
    rw [card_wordSupport_topCube]
  obtain ⟨U, hU, hdet⟩ := h (topCube (F := F) w) (topCube_ne_zero w) hcard
  have hlen : (topEdgeList q).length = q := by
    simp only [topEdgeList, List.length_ofFn]
  have hno : ¬ Detected (topCube (F := F) w) U := by
    change ¬ Detected (cubeVec (F := F) (topEdgeList q) w) U
    exact not_detected_cubeVec_of_card_lt
      (disjointEdges_topEdgeList q) hlen w hU
  exact hno hdet

/-- A positive-depth top cube has total coefficient sum zero. -/
lemma sum_topCube_eq_zero {q : ℕ} (hq : 0 < q)
    (w : Equiv.Perm (Fin (2 * q))) :
    (∑ σ : Equiv.Perm (Fin (2 * q)), topCube (F := F) w σ) = 0 := by
  change (∑ σ : Equiv.Perm (Fin (2 * q)),
    cubeVec (F := F) (topEdgeList q) w σ) = 0
  apply sum_cubeVec_eq_zero_of_length_pos (disjointEdges_topEdgeList q) w
  simp only [topEdgeList, List.length_ofFn]
  exact hq

/-- Sharpness packet for the exponential support bound: a nonzero zero-total
vector with exactly `2^q` support words and no detected set of size below `q`.
-/
theorem topCube_sharpSupport {q : ℕ} (hq : 0 < q)
    (w : Equiv.Perm (Fin (2 * q))) :
    topCube (F := F) w ≠ 0 ∧
      (wordSupport (topCube (F := F) w)).card = 2 ^ q ∧
      (∑ σ : Equiv.Perm (Fin (2 * q)), topCube (F := F) w σ) = 0 ∧
      LowMarginKernel (topCube (F := F) w) q := by
  exact ⟨topCube_ne_zero w, card_wordSupport_topCube w,
    sum_topCube_eq_zero hq w, lowMarginKernel_topCube w⟩

end Zpd.PaperM2.SupportEquality
