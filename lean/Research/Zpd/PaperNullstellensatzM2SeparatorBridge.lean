import Research.Zpd.PaperNullstellensatzM2UniformTarget
import Research.Zpd.PaperNullstellensatzM2SupportedParityPath

/-!
# A field-free interface for the uniform-target separator

The C++ separator computation does not enumerate values of a top cube.  It
enumerates the 32 orientation choices of its five consecutive position pairs,
and it represents a common isolating partition as the complement of a
four-set which is independent in two adjacency paths.  This module proves
both translations in Lean.  The remaining geometric certificate below uses
only permutations, finite label sets, run data, and adjacency independence.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SeparatorBridge

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.UniformTarget
open Zpd.PaperM2.SupportedParityPath

universe u

/-- No adjacency edge of `σ` has both endpoints in `Q`.  Equivalently, `Q`
is an independent set in the path whose vertices are labelled by `σ`. -/
def WordIndependent {m : ℕ} (σ : Equiv.Perm (Fin m)) (Q : Finset (Fin m)) : Prop :=
  ∀ (i : Fin m) (hi : i.val + 1 < m),
    σ i ∈ Q → σ (⟨i.val + 1, hi⟩ : Fin m) ∉ Q

/-- The complement of an independent set is a position cover. -/
lemma positionCover_compl_of_wordIndependent {m : ℕ}
    {σ : Equiv.Perm (Fin m)} {Q : Finset (Fin m)}
    (hind : WordIndependent σ Q) : PositionCover σ Qᶜ := by
  intro i hi
  by_cases hleft : σ i ∈ Q
  · exact Or.inr (Finset.mem_compl.mpr (hind i hi hleft))
  · exact Or.inl (Finset.mem_compl.mpr hleft)

/-- A common independent set in two words gives one staircase partition
isolating both words. -/
theorem common_isolates_compl_of_wordIndependent {m : ℕ}
    {σ τ : Equiv.Perm (Fin m)} {Q : Finset (Fin m)}
    (hσ : WordIndependent σ Q) (hτ : WordIndependent τ Q) :
    Isolates Qᶜ σ ∧ Isolates Qᶜ τ := by
  exact ⟨isolates_of_positionCover (positionCover_compl_of_wordIndependent hσ),
    isolates_of_positionCover (positionCover_compl_of_wordIndependent hτ)⟩

/-- Every retained-orientation word constructed by `privateBase` is a support
word of the same top cube.  No transversality assumption on the retained set
is needed: the triangular base-change identity has unit coefficient at the
constructed base word. -/
theorem topCube_privateBase_apply_ne_zero {q : ℕ} {F : Type u} [Field F]
    (w : Equiv.Perm (Fin (2 * q))) (C : Finset (Fin (2 * q))) :
    topCube (F := F) w (privateBase w C) ≠ 0 := by
  have hrel := cubeVec_privateWord (F := F) (topEdgeList q)
    (disjointEdges_topEdgeList q) w w C (privateWord (topEdgeList q) w w C)
  rw [cubeVec_base (topEdgeList q) (disjointEdges_topEdgeList q)] at hrel
  change (1 : F) = privateSign (F := F) (topEdgeList q) w C *
    topCube (F := F) w (privateBase w C) at hrel
  intro hzero
  rw [hzero, mul_zero] at hrel
  exact one_ne_zero hrel

/-- The exact finite statement encoded by the separator computation.  The
bound variable `C` selects the orientation at every cube edge; `Q` is a
four-set independent in the selected cube word and in the residual word. -/
def GeometricTopCubeSeparatorCertificate
    (A T : Finset (Fin 10)) : Prop :=
  ∀ w : TopBase 5,
    (∀ C : Finset (Fin 10),
      runCoverBound (privateBase w.val C) A = 7 ∧
        oddGapCount A (privateBase w.val C) = 0) →
    ∀ τ : Equiv.Perm (Fin 10),
      runCoverBound τ T = 7 → oddGapCount T τ = 1 →
      runCoverBound τ Tᶜ = 7 → oddGapCount Tᶜ τ = 1 →
      ∃ (C Q : Finset (Fin 10)), Q.card = 4 ∧
        WordIndependent (privateBase w.val C) Q ∧ WordIndependent τ Q

/-- A geometric separator implies the canonical field-valued separator.  Its
complement has six labels, hence cardinality below the depth-seven bound. -/
theorem topCubeSeparatorCertificate_of_geometric {F : Type u} [Field F]
    (A T : Finset (Fin 10))
    (hcert : GeometricTopCubeSeparatorCertificate A T) :
    TopCubeSeparatorCertificate F A T := by
  intro w hw τ hTbound hTodd hTCbound hTCodd
  have heligible : ∀ C : Finset (Fin 10),
      runCoverBound (privateBase w.val C) A = 7 ∧
        oddGapCount A (privateBase w.val C) = 0 := by
    intro C
    exact hw (privateBase w.val C) (topCube_privateBase_apply_ne_zero w.val C)
  obtain ⟨C, Q, hQcard, hσind, hτind⟩ :=
    hcert w heligible τ hTbound hTodd hTCbound hTCodd
  have hcard : (Qᶜ : Finset (Fin 10)).card = 6 := by
    rw [Finset.card_compl, Fintype.card_fin, hQcard]
  have hcardlt : (Qᶜ : Finset (Fin 10)).card < 7 := by omega
  obtain ⟨hσisol, hτisol⟩ := common_isolates_compl_of_wordIndependent hσind hτind
  exact ⟨privateBase w.val C, Qᶜ, topCube_privateBase_apply_ne_zero w.val C,
    hcardlt, hσisol, hτisol⟩

/-- The labels occurring in the left positions of the consecutive slots. -/
def slotLeftLabels {q : ℕ} (σ : Equiv.Perm (Fin (2 * q))) : Finset (Fin (2 * q)) :=
  Finset.univ.image (fun i => σ (topLeft i))

/-- Distinct left slot positions are distinct. -/
lemma topLeft_injective {q : ℕ} : Function.Injective (topLeft (q := q)) := by
  intro i j hij
  apply Fin.ext
  have hval := congrArg Fin.val hij
  simp only [topLeft] at hval
  have hval' : i.val = j.val := by omega
  exact hval'

/-- A left slot position is never a right slot position, even at different
indices: their values are respectively even and odd. -/
lemma topLeft_ne_topRight {q : ℕ} (i j : Fin q) :
    topLeft i ≠ topRight j := by
  intro hij
  have hval := congrArg Fin.val hij
  simp only [topLeft, topRight] at hval
  have hfalse : False := by omega
  exact hfalse

/-- Every position is the left or right position of its consecutive slot. -/
lemma exists_topLeft_or_topRight {q : ℕ} (p : Fin (2 * q)) :
    ∃ i : Fin q, p = topLeft i ∨ p = topRight i := by
  have hi : p.val / 2 < q := by omega
  let i : Fin q := ⟨p.val / 2, hi⟩
  refine ⟨i, ?_⟩
  by_cases hp : p.val % 2 = 0
  · have hval : p.val = 2 * (p.val / 2) := by omega
    have heq : p = topLeft i := by
      apply Fin.ext
      simpa only [topLeft, i] using hval
    exact Or.inl heq
  · have hval : p.val = 2 * (p.val / 2) + 1 := by omega
    have heq : p = topRight i := by
      apply Fin.ext
      simpa only [topRight, i] using hval
    exact Or.inr heq

/-- For a word with the same slot pairs as `w`, membership of a left base
label among `σ`'s left labels detects exactly the unflipped orientation. -/
lemma mem_slotLeftLabels_left_iff {q : ℕ}
    (w σ : Equiv.Perm (Fin (2 * q)))
    (hor : ∀ i, PairOrientation w σ (topEdge i)) (i : Fin q) :
    w (topLeft i) ∈ slotLeftLabels σ ↔ σ (topLeft i) = w (topLeft i) := by
  constructor
  · intro hmem
    obtain ⟨j, _hj, heq⟩ := Finset.mem_image.mp hmem
    rcases hor j with h | h
    · have hpos : topLeft j = topLeft i := w.injective (h.1.symm.trans heq)
      have hji : j = i := topLeft_injective hpos
      subst j
      exact heq
    · have hpos : topRight j = topLeft i := w.injective (h.1.symm.trans heq)
      exact (topLeft_ne_topRight i j hpos.symm).elim
  · intro heq
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩

/-- Every word with the same two orientations at every top slot is obtained
by `privateBase`.  The retained set consists of its own left labels. -/
theorem privateBase_eq_of_pairOrientation {q : ℕ}
    (w σ : Equiv.Perm (Fin (2 * q)))
    (hor : ∀ i, PairOrientation w σ (topEdge i)) :
    privateBase w (slotLeftLabels σ) = σ := by
  have hmem := mem_slotLeftLabels_left_iff w σ hor
  apply Equiv.ext
  intro p
  obtain ⟨i, hp⟩ := exists_topLeft_or_topRight p
  have hon := privateWord_on_edge (topEdgeList q) (disjointEdges_topEdgeList q)
    w w (slotLeftLabels σ) (topEdge i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  change (privateBase w (slotLeftLabels σ) (topLeft i) =
      if w (topLeft i) ∈ slotLeftLabels σ then w (topLeft i) else w (topRight i)) ∧
    (privateBase w (slotLeftLabels σ) (topRight i) =
      if w (topLeft i) ∈ slotLeftLabels σ then w (topRight i) else w (topLeft i)) at hon
  rcases hor i with h | h
  · have hi : w (topLeft i) ∈ slotLeftLabels σ := (hmem i).mpr h.1
    simp only [hi, ↓reduceIte] at hon
    rcases hp with rfl | rfl
    · exact hon.1.trans h.1.symm
    · exact hon.2.trans h.2.symm
  · have hi : w (topLeft i) ∉ slotLeftLabels σ := by
      intro hleft
      have heq := (hmem i).mp hleft
      have hpos : topLeft i = topRight i := w.injective (heq.symm.trans h.1)
      exact topLeft_ne_topRight i i hpos
    simp only [hi, ↓reduceIte] at hon
    rcases hp with rfl | rfl
    · exact hon.1.trans h.1.symm
    · exact hon.2.trans h.2.symm

/-- Exact field-independent support of a top cube.  Thus enumerating all
retained-orientation words is the same as enumerating nonzero support, even
in characteristic two. -/
theorem topCube_ne_zero_iff_exists_privateBase {q : ℕ} {F : Type u} [Field F]
    (w σ : Equiv.Perm (Fin (2 * q))) :
    topCube (F := F) w σ ≠ 0 ↔ ∃ C : Finset (Fin (2 * q)), privateBase w C = σ := by
  constructor
  · intro hne
    have hor : ∀ i, PairOrientation w σ (topEdge i) := by
      intro i
      exact cubeVec_support_pairOrientation (topEdgeList q) (disjointEdges_topEdgeList q)
        w σ hne (topEdge i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact ⟨slotLeftLabels σ, privateBase_eq_of_pairOrientation w σ hor⟩
  · rintro ⟨C, rfl⟩
    exact topCube_privateBase_apply_ne_zero w C

/-- Independence of `Q` is equivalent to its complement being a position
cover, in either direction. -/
lemma wordIndependent_iff_positionCover_compl {m : ℕ}
    {σ : Equiv.Perm (Fin m)} {Q : Finset (Fin m)} :
    WordIndependent σ Q ↔ PositionCover σ Qᶜ := by
  constructor
  · exact positionCover_compl_of_wordIndependent
  · intro hcover i hi hleft hright
    rcases hcover i hi with h | h
    · exact (Finset.mem_compl.mp h) hleft
    · exact (Finset.mem_compl.mp h) hright

/-- Conversely, the canonical separator gives a geometric separator.  An
isolating set of size below seven is enlarged to size six; its complementary
four-set is independent because isolation implies the position-cover
property. -/
theorem geometric_of_topCubeSeparatorCertificate {F : Type u} [Field F]
    (A T : Finset (Fin 10)) (hcert : TopCubeSeparatorCertificate F A T) :
    GeometricTopCubeSeparatorCertificate A T := by
  intro w hw τ hTbound hTodd hTCbound hTCodd
  have heligible : ∀ σ, topCube (F := F) w.val σ ≠ 0 →
      runCoverBound σ A = 7 ∧ oddGapCount A σ = 0 := by
    intro σ hσ
    obtain ⟨C, hC⟩ := (topCube_ne_zero_iff_exists_privateBase w.val σ).mp hσ
    subst σ
    exact hw C
  obtain ⟨σ, U, hσ, hUcard, hσisol, hτisol⟩ :=
    hcert w heligible τ hTbound hTodd hTCbound hTCodd
  obtain ⟨C, hC⟩ := (topCube_ne_zero_iff_exists_privateBase w.val σ).mp hσ
  subst σ
  have hUle : U.card ≤ 6 := by omega
  have hsix : 6 ≤ Fintype.card (Fin 10) := by
    rw [Fintype.card_fin]
    exact of_decide_eq_true rfl
  obtain ⟨V, hUV, hVcard⟩ := Finset.exists_superset_card_eq hUle hsix
  have hVσ : Isolates V (privateBase w.val C) := hσisol.mono hUV
  have hVτ : Isolates V τ := hτisol.mono hUV
  have hQcard : (Vᶜ : Finset (Fin 10)).card = 4 := by
    rw [Finset.card_compl, Fintype.card_fin, hVcard]
  refine ⟨C, Vᶜ, hQcard, ?_, ?_⟩
  · apply wordIndependent_iff_positionCover_compl.mpr
    simpa only [compl_compl] using positionCover_of_isolates (q := 5) hVσ
  · apply wordIndependent_iff_positionCover_compl.mpr
    simpa only [compl_compl] using positionCover_of_isolates (q := 5) hVτ

/-- The canonical separator is exactly its finite geometric encoding.  In
particular its truth does not depend on the coefficient field. -/
theorem topCubeSeparatorCertificate_iff_geometric {F : Type u} [Field F]
    (A T : Finset (Fin 10)) :
    TopCubeSeparatorCertificate F A T ↔ GeometricTopCubeSeparatorCertificate A T := by
  exact ⟨geometric_of_topCubeSeparatorCertificate A T,
    topCubeSeparatorCertificate_of_geometric A T⟩

/-- Transport of a separator between any two coefficient fields. -/
theorem topCubeSeparatorCertificate_field_independent
    {F K : Type u} [Field F] [Field K] (A T : Finset (Fin 10))
    (hcert : TopCubeSeparatorCertificate F A T) :
    TopCubeSeparatorCertificate K A T := by
  apply topCubeSeparatorCertificate_of_geometric A T
  exact geometric_of_topCubeSeparatorCertificate A T hcert

end Zpd.PaperM2.SeparatorBridge
