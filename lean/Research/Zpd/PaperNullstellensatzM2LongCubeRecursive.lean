import Research.Zpd.PaperNullstellensatzM2RecursiveJointPrivacy

set_option maxRecDepth 100000

/-!
# Recursive retained-position privacy for long cube expansions

The unpaired-label recursion in `RecursiveJointPrivacy` filters cubes by one
fixed base position.  This module supplies a recursion which is also valid at
paired labels.  At stage `r`, a cube is retained only if its `posImage` contains
the proposed position of `r`.  A single support word which agrees on every
stage survives every filter.  Consequently an empty recursive filter certifies
joint retained-position privacy, without enumerating support words.

The connectivity theorem accepts this finite certificate on every relevant
middle cover.  A second theorem generates the certificate from pairwise
`Disjoint` position images.  Unlike one-position privacy, the separating label
may depend on the competitor and on the cover.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.LongCubeRecursive

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.RecursiveJointPrivacy

universe u

variable {F : Type u} [Field F]

/-- Competitors which can realize the proposed position of `r` in at least one
support word.  Later recursion stages impose further retained positions. -/
noncomputable def PositionCompatibleTerms {m t : ℕ}
    (Cs : List (CubeTerm F m t)) (τ : Equiv.Perm (Fin m)) (r : Fin m) :
    List (CubeTerm F m t) :=
  Cs.filter (fun D => decide ((τ.symm r).val ∈ posImage (F := F) D.edges D.base r))

/-- Membership in one position-compatibility filter. -/
lemma mem_positionCompatibleTerms {m t : ℕ} {Cs : List (CubeTerm F m t)}
    {τ : Equiv.Perm (Fin m)} {r : Fin m} {D : CubeTerm F m t} :
    D ∈ PositionCompatibleTerms Cs τ r ↔
      D ∈ Cs ∧ (τ.symm r).val ∈ posImage (F := F) D.edges D.base r := by
  unfold PositionCompatibleTerms
  exact by simp only [List.mem_filter, decide_eq_true_eq]

/-- Recursively impose the retained positions in `R`, from left to right.
This is an over-approximation of the competitors having one support word which
realizes the whole tuple; that over-approximation is enough for soundness. -/
noncomputable def RecursivePositionTerms {m t : ℕ} (τ : Equiv.Perm (Fin m)) :
    List (Fin m) → List (CubeTerm F m t) → List (CubeTerm F m t)
  | [], Cs => Cs
  | r :: R, Cs => RecursivePositionTerms τ R (PositionCompatibleTerms Cs τ r)

/-- A support word agreeing on every recursive label keeps its cube in every
filter.  The same word is used at all stages; this is the key soundness step. -/
lemma mem_recursivePositionTerms_of_support {m t : ℕ}
    {D : CubeTerm F m t} {τ ρ : Equiv.Perm (Fin m)} (R : List (Fin m))
    (Cs : List (CubeTerm F m t)) (hD : D ∈ Cs)
    (hρ : cubeVec (F := F) D.edges D.base ρ ≠ 0)
    (hmatch : ∀ r ∈ R, ρ.symm r = τ.symm r) :
    D ∈ RecursivePositionTerms τ R Cs := by
  induction R generalizing Cs with
  | nil => exact hD
  | cons r R ih =>
      apply ih
      · apply mem_positionCompatibleTerms.mpr
        refine ⟨hD, mem_posImage.mpr ⟨ρ, hρ, ?_⟩⟩
        exact congrArg Fin.val (hmatch r List.mem_cons_self)
      · intro s hs
        exact hmatch s (List.mem_cons_of_mem r hs)

/-- If recursive compatibility filtering removes every competitor, every
actual competitor support word has a mismatch in the original retained set. -/
theorem jointPositionPrivate_of_recursivePositionTerms_eq_nil {m t : ℕ}
    {Cs : List (CubeTerm F m t)} {U : Finset (Fin m)}
    {τ : Equiv.Perm (Fin m)} (R : List (Fin m))
    (hRU : ∀ r ∈ R, r ∈ U)
    (hrecursive : RecursivePositionTerms (F := F) τ R Cs = []) :
    JointPositionPrivate Cs U τ := by
  intro D hD ρ hρ
  by_contra hno
  push Not at hno
  have hsurvive := mem_recursivePositionTerms_of_support R Cs hD hρ
    (fun r hr => hno r (hRU r hr))
  rw [hrecursive] at hsurvive
  exact List.not_mem_nil hsurvive

/-- A per-competitor incompatible label makes the recursive filter empty.
The label may be different for different competitors. -/
lemma recursivePositionTerms_eq_nil_of_incompatible {m t : ℕ}
    {τ : Equiv.Perm (Fin m)} (R : List (Fin m)) (Cs : List (CubeTerm F m t))
    (hseparate : ∀ D ∈ Cs, ∃ r ∈ R,
      (τ.symm r).val ∉ posImage (F := F) D.edges D.base r) :
    RecursivePositionTerms τ R Cs = [] := by
  induction R generalizing Cs with
  | nil =>
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro D hD
      obtain ⟨r, hr, _hrnot⟩ := hseparate D hD
      exact (List.not_mem_nil hr).elim
  | cons r R ih =>
      apply ih
      intro D hD
      have hDdata := mem_positionCompatibleTerms.mp hD
      obtain ⟨s, hs, hsnot⟩ := hseparate D hDdata.1
      rcases List.mem_cons.mp hs with rfl | hsR
      · exact (hsnot hDdata.2).elim
      · exact ⟨s, hsR, hsnot⟩

/-- Joint privacy from a finite list of position-image incompatibilities. -/
theorem jointPositionPrivate_of_posImage_incompatible {m t : ℕ}
    {Cs : List (CubeTerm F m t)} {U : Finset (Fin m)}
    {τ : Equiv.Perm (Fin m)} (R : List (Fin m))
    (hRU : ∀ r ∈ R, r ∈ U)
    (hseparate : ∀ D ∈ Cs, ∃ r ∈ R,
      (τ.symm r).val ∉ posImage (F := F) D.edges D.base r) :
    JointPositionPrivate Cs U τ := by
  apply jointPositionPrivate_of_recursivePositionTerms_eq_nil R hRU
  exact recursivePositionTerms_eq_nil_of_incompatible R Cs hseparate

/-- The base word of every disjoint-edge cube is a support word, so its
position of every label belongs to that cube's `posImage`. -/
lemma base_mem_posImage {m t : ℕ} (C : CubeTerm F m t) (r : Fin m) :
    (C.base.symm r).val ∈ posImage (F := F) C.edges C.base r := by
  apply mem_posImage.mpr
  refine ⟨C.base, ?_, rfl⟩
  rw [cubeVec_base C.edges C.disjoint C.base]
  exact one_ne_zero

/-- Recursive compatibility proves middle connectivity for an expansion of
arbitrary length and depth.  The certificate can use a different source word
and label list on each middle cover. -/
theorem middleConnected_eval_add_evalList_of_recursivePositionTerms {q t : ℕ}
    (C : CubeTerm F (2 * q) t) (Cs : List (CubeTerm F (2 * q) t))
    (P : Finset (Finset (Fin (2 * q)))) (a : Fin (2 * q))
    (hmatch : ∀ D ∈ C :: Cs, cubePairs D.edges D.base = P)
    (hcoeff : ∀ D ∈ C :: Cs, D.coeff ≠ 0)
    (hrecursive : ∀ U : Finset (Fin (2 * q)), U.card = q →
      PairCover P U → a ∈ U →
        ∃ (τ : Equiv.Perm (Fin (2 * q))) (R : List (Fin (2 * q))),
          cubeVec (F := F) C.edges C.base τ ≠ 0 ∧
          (∀ r ∈ R, r ∈ U) ∧ RecursivePositionTerms τ R Cs = []) :
    MiddleConnected (eval C + evalList Cs) q (q + 1) := by
  apply Zpd.PaperM2.JointPositionCancellation.middleConnected_eval_add_evalList_of_jointPrivate
    C Cs P a hmatch hcoeff
  intro U hUcard hUcover haU
  obtain ⟨τ, R, hτ, hRU, hnil⟩ := hrecursive U hUcard hUcover haU
  exact ⟨τ, hτ, jointPositionPrivate_of_recursivePositionTerms_eq_nil R hRU hnil⟩

/-- Coverwise pairwise position-image separation gives the recursive
certificate with the distinguished base word and the cover's own label list. -/
theorem middleConnected_eval_add_evalList_of_disjoint_posImage_separation {q t : ℕ}
    (C : CubeTerm F (2 * q) t) (Cs : List (CubeTerm F (2 * q) t))
    (P : Finset (Finset (Fin (2 * q)))) (a : Fin (2 * q))
    (hmatch : ∀ D ∈ C :: Cs, cubePairs D.edges D.base = P)
    (hcoeff : ∀ D ∈ C :: Cs, D.coeff ≠ 0)
    (hseparate : ∀ U : Finset (Fin (2 * q)), U.card = q →
      PairCover P U → a ∈ U → ∀ D ∈ Cs, ∃ r ∈ U,
        Disjoint (posImage (F := F) C.edges C.base r)
          (posImage (F := F) D.edges D.base r)) :
    MiddleConnected (eval C + evalList Cs) q (q + 1) := by
  apply middleConnected_eval_add_evalList_of_recursivePositionTerms
    C Cs P a hmatch hcoeff
  intro U hUcard hUcover haU
  have hCbase : cubeVec (F := F) C.edges C.base C.base ≠ 0 := by
    rw [cubeVec_base C.edges C.disjoint C.base]
    exact one_ne_zero
  refine ⟨C.base, U.toList, hCbase, ?_, ?_⟩
  · intro r hr
    exact Finset.mem_toList.mp hr
  · apply recursivePositionTerms_eq_nil_of_incompatible
    intro D hD
    obtain ⟨r, hrU, hdis⟩ := hseparate U hUcard hUcover haU D hD
    refine ⟨r, Finset.mem_toList.mpr hrU, ?_⟩
    intro hdD
    exact (Finset.disjoint_left.mp hdis (base_mem_posImage C r)) hdD

/-! ## External-edge block invariance

An adjacent edge disjoint from a cube's edges transports the base without
changing any block sum, provided both labels on that external edge are outside
the retained set.  This is the cancellation mechanism for the same-gap grid
example below.
-/

/-- Support words agree with the base on an edge disjoint from all cube edges. -/
lemma cubeVec_support_externalEdge {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) {e : Edge m} (he : ∀ f ∈ l, EdgeDisjoint e f)
    (w τ : Equiv.Perm (Fin m)) (hτ : cubeVec (F := F) l w τ ≠ 0) :
    τ e.pos = w e.pos ∧ τ e.succ = w e.succ := by
  constructor
  · apply cubeVec_support_fixed_outside l hl w τ hτ
    intro f hf
    exact ⟨edgeDisjoint_pos_ne (he f hf), edgeDisjoint_pos_ne_succ (he f hf)⟩
  · apply cubeVec_support_fixed_outside l hl w τ hτ
    intro f hf
    exact ⟨edgeDisjoint_succ_ne_pos (he f hf), edgeDisjoint_succ_ne_succ (he f hf)⟩

/-- **External-edge block invariance.**  Right multiplication of the base by
an external adjacent edge preserves every `U`-block sum when both of its base
labels are unretained. -/
theorem partSum_cubeVec_base_mul_externalEdge {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) {e : Edge m} (he : ∀ f ∈ l, EdgeDisjoint e f)
    (w : Equiv.Perm (Fin m)) {U : Finset (Fin m)}
    (hpos : w e.pos ∉ U) (hsucc : w e.succ ∉ U) (σ : Equiv.Perm (Fin m)) :
    partSum (cubeVec (F := F) l (w * edgePerm e)) U σ =
      partSum (cubeVec (F := F) l w) U σ := by
  unfold partSum
  apply Finset.sum_bij_ne_zero (fun a _ha _ha0 => a * edgePerm e)
  · intro a ha ha0
    have hC : cubeVec (F := F) l w (a * edgePerm e) ≠ 0 := by
      rw [cubeVec_mul_edge_translate l hl e he w a]
      exact ha0
    have hsupp := cubeVec_support_externalEdge hl he w (a * edgePerm e) hC
    have hblock := sameBlock_mul_edgePerm_of_outside (w := a * edgePerm e) e
      (by rw [hsupp.1]; exact hpos) (by rw [hsupp.2]; exact hsucc)
    have hinv : (a * edgePerm e) * edgePerm e = a := by
      rw [mul_assoc, edgePerm_mul_self, mul_one]
    rw [hinv] at hblock
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact sameBlock_trans (Finset.mem_filter.mp ha).2 (sameBlock_symm hblock)
  · intro a₁ _ha₁ _ha₁0 a₂ _ha₂ _ha₂0 heq
    have htwo := congrArg (fun τ : Equiv.Perm (Fin m) => τ * edgePerm e) heq
    simpa only [mul_assoc, edgePerm_mul_self, mul_one] using htwo
  · intro b hb hb0
    have hsupp := cubeVec_support_externalEdge hl he w b hb0
    have hblock := sameBlock_mul_edgePerm_of_outside (w := b) e
      (by rw [hsupp.1]; exact hpos) (by rw [hsupp.2]; exact hsucc)
    refine ⟨b * edgePerm e, ?_, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      exact sameBlock_trans (Finset.mem_filter.mp hb).2 hblock
    · rw [← cubeVec_mul_edge_translate l hl e he w (b * edgePerm e)]
      simpa only [mul_assoc, edgePerm_mul_self, mul_one] using hb0
    · rw [mul_assoc, edgePerm_mul_self, mul_one]
  · intro a _ha _ha0
    exact (cubeVec_mul_edge_translate l hl e he w a).symm

/-! ## A four-cube depth-three example with no private first label

The position edges are `(0,1)`, `(3,4)`, and `(6,7)`.  Three nontrivial base
words exchange two of the corresponding label pairs.  Thus every cube has the
same label matching.  Each competitor moves a prescribed pair to a different
position edge, so every cover of the common matching contains a separating
label for that competitor.  At label zero, however, the second competitor has
exactly the same position image as the distinguished cube, so one-position
privacy fails there.
-/

/-- First separated adjacent edge on eight positions. -/
def longEdge0 : Edge 8 :=
  ⟨⟨0, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- Second separated adjacent edge on eight positions. -/
def longEdge1 : Edge 8 :=
  ⟨⟨3, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- Third separated adjacent edge on eight positions. -/
def longEdge2 : Edge 8 :=
  ⟨⟨6, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- The common three-edge position matching. -/
def longEdges : List (Edge 8) := [longEdge0, longEdge1, longEdge2]

/-- The three position edges are pairwise disjoint and separated. -/
lemma longEdges_disjoint : DisjointEdges longEdges := by
  unfold longEdges DisjointEdges
  constructor
  · constructor
    · constructor
      · trivial
      · intro f hf
        exact (List.not_mem_nil hf).elim
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst f
      unfold EdgeDisjoint longEdge1 longEdge2
      exact Or.inl (of_decide_eq_true rfl)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · unfold EdgeDisjoint longEdge0 longEdge1
      exact Or.inl (of_decide_eq_true rfl)
    · unfold EdgeDisjoint longEdge0 longEdge2
      exact Or.inl (of_decide_eq_true rfl)

/-- Exchange the first two label pairs. -/
def longBase1 : Equiv.Perm (Fin 8) := Equiv.swap 0 3 * Equiv.swap 1 4

/-- Exchange the last two label pairs. -/
def longBase2 : Equiv.Perm (Fin 8) := Equiv.swap 3 6 * Equiv.swap 4 7

/-- Exchange the first and last label pairs. -/
def longBase3 : Equiv.Perm (Fin 8) := Equiv.swap 0 6 * Equiv.swap 1 7

/-- A coefficient-one depth-three cube on the common position edges. -/
def longCube (F : Type u) [Field F] (base : Equiv.Perm (Fin 8)) : CubeTerm F 8 3 :=
  { coeff := 1
    edges := longEdges
    base := base
    disjoint := longEdges_disjoint
    length_eq := rfl }

/-- The three competitors obtained by exchanging label pairs. -/
def longCubes (F : Type u) [Field F] : List (CubeTerm F 8 3) :=
  [longCube F longBase1, longCube F longBase2, longCube F longBase3]

/-- Exchanging the first two label pairs preserves the label matching. -/
lemma cubePairs_longBase1 :
    cubePairs longEdges longBase1 = cubePairs longEdges (1 : Equiv.Perm (Fin 8)) := by
  exact of_decide_eq_true rfl

/-- Exchanging the last two label pairs preserves the label matching. -/
lemma cubePairs_longBase2 :
    cubePairs longEdges longBase2 = cubePairs longEdges (1 : Equiv.Perm (Fin 8)) := by
  exact of_decide_eq_true rfl

/-- Exchanging the first and last label pairs preserves the label matching. -/
lemma cubePairs_longBase3 :
    cubePairs longEdges longBase3 = cubePairs longEdges (1 : Equiv.Perm (Fin 8)) := by
  exact of_decide_eq_true rfl

/-- All four explicit cubes have the same label matching. -/
lemma longCubes_matching (F : Type u) [Field F] :
    ∀ D ∈ longCube F 1 :: longCubes F,
      cubePairs D.edges D.base = cubePairs longEdges (1 : Equiv.Perm (Fin 8)) := by
  intro D hD
  simp only [longCubes, longCube, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · exact rfl
  · exact cubePairs_longBase1
  · exact cubePairs_longBase2
  · exact cubePairs_longBase3

/-- Every coefficient in the explicit expansion is nonzero. -/
lemma longCubes_coeff (F : Type u) [Field F] :
    ∀ D ∈ longCube F 1 :: longCubes F, D.coeff ≠ 0 := by
  intro D hD
  simp only [longCubes, longCube, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · exact one_ne_zero
  · exact one_ne_zero
  · exact one_ne_zero
  · exact one_ne_zero

/-- At either label of the first pair, the first exchanged base word moves the
position image from the first edge to the second. -/
lemma disjoint_posImage_longBase1 (F : Type u) [Field F] (r : Fin 8)
    (hr : r = 0 ∨ r = 1) :
    Disjoint (posImage (F := F) longEdges 1 r)
      (posImage (F := F) longEdges longBase1 r) := by
  rcases hr with rfl | rfl
  · have hC : posImage (F := F) longEdges (1 : Equiv.Perm (Fin 8)) 0 =
        {longEdge0.pos.val, longEdge0.succ.val} := by
      apply posImage_eq_of_paired longEdges_disjoint 1
        (show longEdge0 ∈ longEdges from List.mem_cons_self)
      exact Or.inl (of_decide_eq_true rfl)
    have hD : posImage (F := F) longEdges longBase1 0 =
        {longEdge1.pos.val, longEdge1.succ.val} := by
      apply posImage_eq_of_paired longEdges_disjoint longBase1
        (show longEdge1 ∈ longEdges from List.mem_cons_of_mem longEdge0 List.mem_cons_self)
      exact Or.inl (of_decide_eq_true rfl)
    rw [hC, hD]
    change Disjoint ({0, 1} : Finset ℕ) {3, 4}
    exact of_decide_eq_true rfl
  · have hC : posImage (F := F) longEdges (1 : Equiv.Perm (Fin 8)) 1 =
        {longEdge0.pos.val, longEdge0.succ.val} := by
      apply posImage_eq_of_paired longEdges_disjoint 1
        (show longEdge0 ∈ longEdges from List.mem_cons_self)
      exact Or.inr (of_decide_eq_true rfl)
    have hD : posImage (F := F) longEdges longBase1 1 =
        {longEdge1.pos.val, longEdge1.succ.val} := by
      apply posImage_eq_of_paired longEdges_disjoint longBase1
        (show longEdge1 ∈ longEdges from List.mem_cons_of_mem longEdge0 List.mem_cons_self)
      exact Or.inr (of_decide_eq_true rfl)
    rw [hC, hD]
    change Disjoint ({0, 1} : Finset ℕ) {3, 4}
    exact of_decide_eq_true rfl

/-- At either label of the middle pair, the second exchanged base word moves
the position image from the second edge to the third. -/
lemma disjoint_posImage_longBase2 (F : Type u) [Field F] (r : Fin 8)
    (hr : r = 3 ∨ r = 4) :
    Disjoint (posImage (F := F) longEdges 1 r)
      (posImage (F := F) longEdges longBase2 r) := by
  rcases hr with rfl | rfl
  · have hC : posImage (F := F) longEdges (1 : Equiv.Perm (Fin 8)) 3 =
        {longEdge1.pos.val, longEdge1.succ.val} := by
      apply posImage_eq_of_paired longEdges_disjoint 1
        (show longEdge1 ∈ longEdges from List.mem_cons_of_mem longEdge0 List.mem_cons_self)
      exact Or.inl (of_decide_eq_true rfl)
    have hD : posImage (F := F) longEdges longBase2 3 =
        {longEdge2.pos.val, longEdge2.succ.val} := by
      apply posImage_eq_of_paired longEdges_disjoint longBase2
        (show longEdge2 ∈ longEdges from List.mem_cons_of_mem longEdge0
          (List.mem_cons_of_mem longEdge1 List.mem_cons_self))
      exact Or.inl (of_decide_eq_true rfl)
    rw [hC, hD]
    change Disjoint ({3, 4} : Finset ℕ) {6, 7}
    exact of_decide_eq_true rfl
  · have hC : posImage (F := F) longEdges (1 : Equiv.Perm (Fin 8)) 4 =
        {longEdge1.pos.val, longEdge1.succ.val} := by
      apply posImage_eq_of_paired longEdges_disjoint 1
        (show longEdge1 ∈ longEdges from List.mem_cons_of_mem longEdge0 List.mem_cons_self)
      exact Or.inr (of_decide_eq_true rfl)
    have hD : posImage (F := F) longEdges longBase2 4 =
        {longEdge2.pos.val, longEdge2.succ.val} := by
      apply posImage_eq_of_paired longEdges_disjoint longBase2
        (show longEdge2 ∈ longEdges from List.mem_cons_of_mem longEdge0
          (List.mem_cons_of_mem longEdge1 List.mem_cons_self))
      exact Or.inr (of_decide_eq_true rfl)
    rw [hC, hD]
    change Disjoint ({3, 4} : Finset ℕ) {6, 7}
    exact of_decide_eq_true rfl

/-- At either label of the first pair, the third exchanged base word moves the
position image from the first edge to the third. -/
lemma disjoint_posImage_longBase3 (F : Type u) [Field F] (r : Fin 8)
    (hr : r = 0 ∨ r = 1) :
    Disjoint (posImage (F := F) longEdges 1 r)
      (posImage (F := F) longEdges longBase3 r) := by
  rcases hr with rfl | rfl
  · have hC : posImage (F := F) longEdges (1 : Equiv.Perm (Fin 8)) 0 =
        {longEdge0.pos.val, longEdge0.succ.val} := by
      apply posImage_eq_of_paired longEdges_disjoint 1
        (show longEdge0 ∈ longEdges from List.mem_cons_self)
      exact Or.inl (of_decide_eq_true rfl)
    have hD : posImage (F := F) longEdges longBase3 0 =
        {longEdge2.pos.val, longEdge2.succ.val} := by
      apply posImage_eq_of_paired longEdges_disjoint longBase3
        (show longEdge2 ∈ longEdges from List.mem_cons_of_mem longEdge0
          (List.mem_cons_of_mem longEdge1 List.mem_cons_self))
      exact Or.inl (of_decide_eq_true rfl)
    rw [hC, hD]
    change Disjoint ({0, 1} : Finset ℕ) {6, 7}
    exact of_decide_eq_true rfl
  · have hC : posImage (F := F) longEdges (1 : Equiv.Perm (Fin 8)) 1 =
        {longEdge0.pos.val, longEdge0.succ.val} := by
      apply posImage_eq_of_paired longEdges_disjoint 1
        (show longEdge0 ∈ longEdges from List.mem_cons_self)
      exact Or.inr (of_decide_eq_true rfl)
    have hD : posImage (F := F) longEdges longBase3 1 =
        {longEdge2.pos.val, longEdge2.succ.val} := by
      apply posImage_eq_of_paired longEdges_disjoint longBase3
        (show longEdge2 ∈ longEdges from List.mem_cons_of_mem longEdge0
          (List.mem_cons_of_mem longEdge1 List.mem_cons_self))
      exact Or.inr (of_decide_eq_true rfl)
    rw [hC, hD]
    change Disjoint ({0, 1} : Finset ℕ) {6, 7}
    exact of_decide_eq_true rfl

/-- A common-matching cover separates the first competitor on the first pair. -/
lemma exists_separator_longBase1 {U : Finset (Fin 8)}
    (hUcover : PairCover (cubePairs longEdges (1 : Equiv.Perm (Fin 8))) U) :
    ∃ r ∈ U, Disjoint (posImage (F := F) longEdges 1 r)
      (posImage (F := F) longEdges longBase1 r) := by
  obtain ⟨r, hr⟩ := hUcover ({0, 1} : Finset (Fin 8)) (by exact of_decide_eq_true rfl)
  have hrdata := Finset.mem_inter.mp hr
  have hrpair : r = 0 ∨ r = 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
  exact ⟨r, hrdata.2, disjoint_posImage_longBase1 F r hrpair⟩

/-- A common-matching cover separates the second competitor on the middle pair. -/
lemma exists_separator_longBase2 {U : Finset (Fin 8)}
    (hUcover : PairCover (cubePairs longEdges (1 : Equiv.Perm (Fin 8))) U) :
    ∃ r ∈ U, Disjoint (posImage (F := F) longEdges 1 r)
      (posImage (F := F) longEdges longBase2 r) := by
  obtain ⟨r, hr⟩ := hUcover ({3, 4} : Finset (Fin 8)) (by exact of_decide_eq_true rfl)
  have hrdata := Finset.mem_inter.mp hr
  have hrpair : r = 3 ∨ r = 4 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
  exact ⟨r, hrdata.2, disjoint_posImage_longBase2 F r hrpair⟩

/-- A common-matching cover separates the third competitor on the first pair. -/
lemma exists_separator_longBase3 {U : Finset (Fin 8)}
    (hUcover : PairCover (cubePairs longEdges (1 : Equiv.Perm (Fin 8))) U) :
    ∃ r ∈ U, Disjoint (posImage (F := F) longEdges 1 r)
      (posImage (F := F) longEdges longBase3 r) := by
  obtain ⟨r, hr⟩ := hUcover ({0, 1} : Finset (Fin 8)) (by exact of_decide_eq_true rfl)
  have hrdata := Finset.mem_inter.mp hr
  have hrpair : r = 0 ∨ r = 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
  exact ⟨r, hrdata.2, disjoint_posImage_longBase3 F r hrpair⟩

/-- **Four-cube depth-three middle connectivity.**  The expansion has one
identity-base cube and three exchanged-pair competitors.  The proof uses
joint paired-label privacy; it does not invoke a three-cube grouping or a
no-triple-common-cover assumption. -/
theorem middleConnected_longFourCubes (F : Type u) [Field F] :
    MiddleConnected (eval (longCube F 1) + evalList (longCubes F)) 4 (4 + 1) := by
  refine middleConnected_eval_add_evalList_of_disjoint_posImage_separation
    (q := 4) (t := 3) (longCube F 1) (longCubes F)
    (cubePairs longEdges (1 : Equiv.Perm (Fin 8))) 0
    (longCubes_matching F) (longCubes_coeff F) ?_
  intro U _hUcard hUcover _ha D hD
  simp only [longCubes, longCube, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact exists_separator_longBase1 hUcover
  · exact exists_separator_longBase2 hUcover
  · exact exists_separator_longBase3 hUcover

/-- At label zero the second competitor has the same position image as the
identity-base cube.  Hence the old one-private-position premise fails at this
label, while the joint certificate still succeeds on every cover. -/
lemma no_private_longCubes_at_zero (F : Type u) [Field F] :
    ¬ ∃ d : ℕ, d ∈ posImage (F := F) longEdges (1 : Equiv.Perm (Fin 8)) 0 ∧
      ∀ D ∈ longCubes F, d ∉ posImage (F := F) D.edges D.base 0 := by
  rintro ⟨d, hd, hprivate⟩
  have hC : posImage (F := F) longEdges (1 : Equiv.Perm (Fin 8)) 0 =
      {longEdge0.pos.val, longEdge0.succ.val} := by
    apply posImage_eq_of_paired longEdges_disjoint 1
      (show longEdge0 ∈ longEdges from List.mem_cons_self)
    exact Or.inl (of_decide_eq_true rfl)
  have hD : posImage (F := F) longEdges longBase2 0 =
      {longEdge0.pos.val, longEdge0.succ.val} := by
    apply posImage_eq_of_paired longEdges_disjoint longBase2
      (show longEdge0 ∈ longEdges from List.mem_cons_self)
    exact Or.inl (of_decide_eq_true rfl)
  have hdD : d ∈ posImage (F := F) longEdges longBase2 0 := by
    rw [hD]
    rw [hC] at hd
    exact hd
  apply hprivate (longCube F longBase2) ?_ hdD
  exact List.mem_cons_of_mem (longCube F longBase1) List.mem_cons_self

/-! ## A higher long-lower four-cube grid over `ZMod 2`

The next example uses twelve labels and the three old position edges.  Two
additional adjacent edges lie in the terminal gap.  Four bases form the product
of their two flips.  Their coefficient-one sum has no detected triple and has
minimal detected five-sets at middle cardinality six.
-/

/-- First position edge of the twelve-label grid. -/
def gridEdge0 : Edge 12 :=
  ⟨⟨0, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- Second position edge of the twelve-label grid. -/
def gridEdge1 : Edge 12 :=
  ⟨⟨3, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- Third position edge of the twelve-label grid. -/
def gridEdge2 : Edge 12 :=
  ⟨⟨6, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- First external adjacent edge in the terminal gap. -/
def gridGapA : Edge 12 :=
  ⟨⟨8, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- Second external adjacent edge in the terminal gap. -/
def gridGapB : Edge 12 :=
  ⟨⟨10, by exact of_decide_eq_true rfl⟩, by exact of_decide_eq_true rfl⟩

/-- The three edges generating every cube in the grid expansion. -/
def gridEdges : List (Edge 12) := [gridEdge0, gridEdge1, gridEdge2]

/-- Disjointness of the three generating edges. -/
lemma gridEdges_disjoint : DisjointEdges gridEdges := by
  unfold gridEdges DisjointEdges
  constructor
  · constructor
    · constructor
      · trivial
      · intro f hf
        exact (List.not_mem_nil hf).elim
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst f
      unfold EdgeDisjoint gridEdge1 gridEdge2
      exact Or.inl (of_decide_eq_true rfl)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · unfold EdgeDisjoint gridEdge0 gridEdge1
      exact Or.inl (of_decide_eq_true rfl)
    · unfold EdgeDisjoint gridEdge0 gridEdge2
      exact Or.inl (of_decide_eq_true rfl)

/-- The first gap edge is external to all generating edges. -/
lemma gridGapA_external : ∀ f ∈ gridEdges, EdgeDisjoint gridGapA f := by
  intro f hf
  simp only [gridEdges, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · unfold EdgeDisjoint gridGapA gridEdge0
    exact Or.inr (of_decide_eq_true rfl)
  · unfold EdgeDisjoint gridGapA gridEdge1
    exact Or.inr (of_decide_eq_true rfl)
  · unfold EdgeDisjoint gridGapA gridEdge2
    exact Or.inr (of_decide_eq_true rfl)

/-- The second gap edge is external to all generating edges. -/
lemma gridGapB_external : ∀ f ∈ gridEdges, EdgeDisjoint gridGapB f := by
  intro f hf
  simp only [gridEdges, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · unfold EdgeDisjoint gridGapB gridEdge0
    exact Or.inr (of_decide_eq_true rfl)
  · unfold EdgeDisjoint gridGapB gridEdge1
    exact Or.inr (of_decide_eq_true rfl)
  · unfold EdgeDisjoint gridGapB gridEdge2
    exact Or.inr (of_decide_eq_true rfl)

/-- The two terminal gap edges are disjoint. -/
lemma gridGapAB_disjoint : EdgeDisjoint gridGapA gridGapB := by
  unfold EdgeDisjoint gridGapA gridGapB
  exact Or.inl (of_decide_eq_true rfl)

/-- Flip only the first terminal coordinate pair. -/
def gridBaseA : Equiv.Perm (Fin 12) := edgePerm gridGapA

/-- Flip only the second terminal coordinate pair. -/
def gridBaseB : Equiv.Perm (Fin 12) := edgePerm gridGapB

/-- Flip both terminal coordinate pairs. -/
def gridBaseAB : Equiv.Perm (Fin 12) := edgePerm gridGapA * edgePerm gridGapB

/-- A coefficient-one depth-three cube with one of the four grid bases. -/
def gridCube (F : Type u) [Field F] (base : Equiv.Perm (Fin 12)) : CubeTerm F 12 3 :=
  { coeff := 1
    edges := gridEdges
    base := base
    disjoint := gridEdges_disjoint
    length_eq := rfl }

/-- The three nonidentity grid competitors. -/
def gridCubes (F : Type u) [Field F] : List (CubeTerm F 12 3) :=
  [gridCube F gridBaseB, gridCube F gridBaseA, gridCube F gridBaseAB]

/-- Evaluation of a grid cube is its unsigned cube vector. -/
lemma eval_gridCube (F : Type u) [Field F] (base : Equiv.Perm (Fin 12)) :
    eval (gridCube F base) = cubeVec (F := F) gridEdges base := by
  unfold eval gridCube
  rw [one_smul]

/-- The original three label pairs. -/
def gridCubePairs : Finset (Finset (Fin 12)) := {{0, 1}, {3, 4}, {6, 7}}

/-- The original pairs together with the two terminal coordinate pairs. -/
def gridPairs : Finset (Finset (Fin 12)) :=
  gridCubePairs ∪ {{8, 9}, {10, 11}}

/-- The identity base has exactly the original three label pairs. -/
lemma cubePairs_gridEdges_identity :
    cubePairs gridEdges (1 : Equiv.Perm (Fin 12)) = gridCubePairs := by
  exact of_decide_eq_true rfl

/-- The five displayed label pairs are pairwise disjoint. -/
lemma gridPairs_pairMatching : PairMatching gridPairs := by
  unfold PairMatching gridPairs gridCubePairs
  exact of_decide_eq_true rfl

/-- The first gap flip preserves the original matching. -/
lemma cubePairs_gridBaseA : cubePairs gridEdges gridBaseA = gridCubePairs := by
  exact of_decide_eq_true rfl

/-- The second gap flip preserves the original matching. -/
lemma cubePairs_gridBaseB : cubePairs gridEdges gridBaseB = gridCubePairs := by
  exact of_decide_eq_true rfl

/-- The double gap flip preserves the original matching. -/
lemma cubePairs_gridBaseAB : cubePairs gridEdges gridBaseAB = gridCubePairs := by
  exact of_decide_eq_true rfl

/-- Every grid constituent has the original matching. -/
lemma gridCubes_matching :
    ∀ D ∈ gridCube (ZMod 2) 1 :: gridCubes (ZMod 2),
      cubePairs D.edges D.base = gridCubePairs := by
  intro D hD
  simp only [gridCubes, gridCube, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · exact cubePairs_gridEdges_identity
  · exact cubePairs_gridBaseB
  · exact cubePairs_gridBaseA
  · exact cubePairs_gridBaseAB

/-- Every coefficient in the grid expansion is nonzero. -/
lemma gridCubes_coeff :
    ∀ D ∈ gridCube (ZMod 2) 1 :: gridCubes (ZMod 2), D.coeff ≠ 0 := by
  intro D hD
  simp only [gridCubes, gridCube, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · exact one_ne_zero
  · exact one_ne_zero
  · exact one_ne_zero
  · exact one_ne_zero

/-- Commutation puts the double flip after the second base in either order. -/
lemma gridBaseAB_eq_B_mul_A : gridBaseAB = gridBaseB * edgePerm gridGapA := by
  unfold gridBaseAB gridBaseB
  exact edgePerm_mul_comm gridGapAB_disjoint

/-- If labels eight and nine are unretained, the grid block sum vanishes. -/
lemma partSum_gridSum_eq_zero_of_missing_A {U : Finset (Fin 12)}
    (h8 : (8 : Fin 12) ∉ U) (h9 : (9 : Fin 12) ∉ U)
    (σ : Equiv.Perm (Fin 12)) :
    partSum (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) U σ = 0 := by
  have h0A : partSum (cubeVec (F := ZMod 2) gridEdges gridBaseA) U σ =
      partSum (cubeVec (F := ZMod 2) gridEdges 1) U σ := by
    have h := partSum_cubeVec_base_mul_externalEdge (F := ZMod 2)
      gridEdges_disjoint gridGapA_external (1 : Equiv.Perm (Fin 12)) h8 h9 σ
    simpa only [one_mul, gridBaseA] using h
  have hB8 : gridBaseB gridGapA.pos ∉ U := by
    have heq : gridBaseB gridGapA.pos = 8 := of_decide_eq_true rfl
    rw [heq]
    exact h8
  have hB9 : gridBaseB gridGapA.succ ∉ U := by
    have heq : gridBaseB gridGapA.succ = 9 := of_decide_eq_true rfl
    rw [heq]
    exact h9
  have hBAB : partSum (cubeVec (F := ZMod 2) gridEdges gridBaseAB) U σ =
      partSum (cubeVec (F := ZMod 2) gridEdges gridBaseB) U σ := by
    have h := partSum_cubeVec_base_mul_externalEdge (F := ZMod 2)
      gridEdges_disjoint gridGapA_external gridBaseB hB8 hB9 σ
    rw [gridBaseAB_eq_B_mul_A]
    exact h
  simp only [gridCubes, evalList_cons, evalList_nil, add_zero, eval_gridCube,
    partSum_add]
  rw [h0A, hBAB]
  calc
    _ = (partSum (cubeVec (F := ZMod 2) gridEdges 1) U σ +
          partSum (cubeVec (F := ZMod 2) gridEdges 1) U σ) +
        (partSum (cubeVec (F := ZMod 2) gridEdges gridBaseB) U σ +
          partSum (cubeVec (F := ZMod 2) gridEdges gridBaseB) U σ) := by abel
    _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

/-- If labels ten and eleven are unretained, the grid block sum vanishes. -/
lemma partSum_gridSum_eq_zero_of_missing_B {U : Finset (Fin 12)}
    (h10 : (10 : Fin 12) ∉ U) (h11 : (11 : Fin 12) ∉ U)
    (σ : Equiv.Perm (Fin 12)) :
    partSum (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) U σ = 0 := by
  have h0B : partSum (cubeVec (F := ZMod 2) gridEdges gridBaseB) U σ =
      partSum (cubeVec (F := ZMod 2) gridEdges 1) U σ := by
    have h := partSum_cubeVec_base_mul_externalEdge (F := ZMod 2)
      gridEdges_disjoint gridGapB_external (1 : Equiv.Perm (Fin 12)) h10 h11 σ
    simpa only [one_mul, gridBaseB] using h
  have hA10 : gridBaseA gridGapB.pos ∉ U := by
    have heq : gridBaseA gridGapB.pos = 10 := of_decide_eq_true rfl
    rw [heq]
    exact h10
  have hA11 : gridBaseA gridGapB.succ ∉ U := by
    have heq : gridBaseA gridGapB.succ = 11 := of_decide_eq_true rfl
    rw [heq]
    exact h11
  have hAAB : partSum (cubeVec (F := ZMod 2) gridEdges gridBaseAB) U σ =
      partSum (cubeVec (F := ZMod 2) gridEdges gridBaseA) U σ := by
    have h := partSum_cubeVec_base_mul_externalEdge (F := ZMod 2)
      gridEdges_disjoint gridGapB_external gridBaseA hA10 hA11 σ
    exact h
  simp only [gridCubes, evalList_cons, evalList_nil, add_zero, eval_gridCube,
    partSum_add]
  rw [h0B, hAAB]
  calc
    _ = (partSum (cubeVec (F := ZMod 2) gridEdges 1) U σ +
          partSum (cubeVec (F := ZMod 2) gridEdges 1) U σ) +
        (partSum (cubeVec (F := ZMod 2) gridEdges gridBaseA) U σ +
          partSum (cubeVec (F := ZMod 2) gridEdges gridBaseA) U σ) := by abel
    _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

/-- An unpaired cube cannot realize a different identity-base position. -/
lemma one_base_not_mem_posImage_of_unpaired {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) (w : Equiv.Perm (Fin m)) (r : Fin m)
    (hfree : ∀ e ∈ l, r ≠ w e.pos ∧ r ≠ w e.succ)
    (hne : (1 : Equiv.Perm (Fin m)).symm r ≠ w.symm r) :
    ((1 : Equiv.Perm (Fin m)).symm r).val ∉ posImage (F := ZMod 2) l w r := by
  rw [posImage_eq_of_unpaired hl w hfree]
  simp only [Finset.mem_singleton]
  intro h
  exact hne (Fin.ext h)

/-- Terminal `A` labels are unpaired in the identity base. -/
lemma gridIdentity_free_A {r : Fin 12} (hr : r = 8 ∨ r = 9) :
    ∀ e ∈ gridEdges, r ≠ (1 : Equiv.Perm (Fin 12)) e.pos ∧
      r ≠ (1 : Equiv.Perm (Fin 12)) e.succ := by
  intro e he
  simp only [gridEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;>
    exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- Terminal `B` labels are unpaired in the identity base. -/
lemma gridIdentity_free_B {r : Fin 12} (hr : r = 10 ∨ r = 11) :
    ∀ e ∈ gridEdges, r ≠ (1 : Equiv.Perm (Fin 12)) e.pos ∧
      r ≠ (1 : Equiv.Perm (Fin 12)) e.succ := by
  intro e he
  simp only [gridEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;>
    exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- The first flipped base is incompatible on either `A` label. -/
lemma incompatible_gridBaseA {r : Fin 12} (hr : r = 8 ∨ r = 9) :
    ((1 : Equiv.Perm (Fin 12)).symm r).val ∉
      posImage (F := ZMod 2) gridEdges gridBaseA r := by
  apply one_base_not_mem_posImage_of_unpaired gridEdges_disjoint gridBaseA r
  · exact free_right_of_cubePairs_eq
      (cubePairs_gridEdges_identity.trans cubePairs_gridBaseA.symm) (gridIdentity_free_A hr)
  · rcases hr with rfl | rfl <;> exact of_decide_eq_true rfl

/-- The second flipped base is incompatible on either `B` label. -/
lemma incompatible_gridBaseB {r : Fin 12} (hr : r = 10 ∨ r = 11) :
    ((1 : Equiv.Perm (Fin 12)).symm r).val ∉
      posImage (F := ZMod 2) gridEdges gridBaseB r := by
  apply one_base_not_mem_posImage_of_unpaired gridEdges_disjoint gridBaseB r
  · exact free_right_of_cubePairs_eq
      (cubePairs_gridEdges_identity.trans cubePairs_gridBaseB.symm) (gridIdentity_free_B hr)
  · rcases hr with rfl | rfl <;> exact of_decide_eq_true rfl

/-- The doubly flipped base is incompatible on either `A` label. -/
lemma incompatible_gridBaseAB {r : Fin 12} (hr : r = 8 ∨ r = 9) :
    ((1 : Equiv.Perm (Fin 12)).symm r).val ∉
      posImage (F := ZMod 2) gridEdges gridBaseAB r := by
  apply one_base_not_mem_posImage_of_unpaired gridEdges_disjoint gridBaseAB r
  · exact free_right_of_cubePairs_eq
      (cubePairs_gridEdges_identity.trans cubePairs_gridBaseAB.symm) (gridIdentity_free_A hr)
  · rcases hr with rfl | rfl <;> exact of_decide_eq_true rfl

/-- Every cover of all five pairs detects the grid expansion. -/
lemma detected_gridSum_of_pairCover {U : Finset (Fin 12)}
    (hU : PairCover gridPairs U) :
    Detected (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) U := by
  have hUP : PairCover (cubePairs gridEdges (1 : Equiv.Perm (Fin 12))) U := by
    rw [cubePairs_gridEdges_identity]
    intro p hp
    exact hU p (Finset.mem_union_left _ hp)
  have hcover : EdgeCover gridEdges (1 : Equiv.Perm (Fin 12)) U :=
    Zpd.PaperM2.TwoCubeCancellation.edgeCover_of_pairCover_cubePairs hUP
  have hbase : cubeVec (F := ZMod 2) gridEdges (1 : Equiv.Perm (Fin 12)) 1 ≠ 0 := by
    rw [cubeVec_base gridEdges gridEdges_disjoint 1]
    exact one_ne_zero
  apply Zpd.PaperM2.JointPositionCancellation.detected_eval_add_evalList_of_jointPrivate
    (gridCube (ZMod 2) 1) (gridCubes (ZMod 2)) one_ne_zero hcover hbase
  apply jointPositionPrivate_of_posImage_incompatible U.toList
  · intro r hr
    exact Finset.mem_toList.mp hr
  · intro D hD
    simp only [gridCubes, gridCube, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl
    · obtain ⟨r, hr⟩ := hU ({10, 11} : Finset (Fin 12)) (by
        unfold gridPairs gridCubePairs
        exact of_decide_eq_true rfl)
      have hrdata := Finset.mem_inter.mp hr
      have hrpair : r = 10 ∨ r = 11 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
      exact ⟨r, Finset.mem_toList.mpr hrdata.2, incompatible_gridBaseB hrpair⟩
    · obtain ⟨r, hr⟩ := hU ({8, 9} : Finset (Fin 12)) (by
        unfold gridPairs gridCubePairs
        exact of_decide_eq_true rfl)
      have hrdata := Finset.mem_inter.mp hr
      have hrpair : r = 8 ∨ r = 9 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
      exact ⟨r, Finset.mem_toList.mpr hrdata.2, incompatible_gridBaseA hrpair⟩
    · obtain ⟨r, hr⟩ := hU ({8, 9} : Finset (Fin 12)) (by
        unfold gridPairs gridCubePairs
        exact of_decide_eq_true rfl)
      have hrdata := Finset.mem_inter.mp hr
      have hrpair : r = 8 ∨ r = 9 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hrdata.1
      exact ⟨r, Finset.mem_toList.mpr hrdata.2, incompatible_gridBaseAB hrpair⟩

/-- Detection forces a cover of all five pairs. -/
lemma pairCover_gridPairs_of_detected_gridSum {U : Finset (Fin 12)}
    (hdet : Detected (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) U) :
    PairCover gridPairs U := by
  have hP0 : PairCover gridCubePairs U := by
    apply Zpd.PaperM2.RepeatedMatching.pairCover_of_detected_evalList_of_common_matching
      (Cs := gridCube (ZMod 2) 1 :: gridCubes (ZMod 2))
      gridCubes_matching gridCubes_coeff
    rwa [evalList_cons]
  have hA : (({8, 9} : Finset (Fin 12)) ∩ U).Nonempty := by
    by_contra hno
    have h8 : (8 : Fin 12) ∉ U := by
      intro h8
      apply hno
      exact ⟨8, Finset.mem_inter.mpr ⟨by exact of_decide_eq_true rfl, h8⟩⟩
    have h9 : (9 : Fin 12) ∉ U := by
      intro h9
      apply hno
      exact ⟨9, Finset.mem_inter.mpr ⟨by exact of_decide_eq_true rfl, h9⟩⟩
    obtain ⟨σ, hσ⟩ := hdet
    exact hσ (partSum_gridSum_eq_zero_of_missing_A h8 h9 σ)
  have hB : (({10, 11} : Finset (Fin 12)) ∩ U).Nonempty := by
    by_contra hno
    have h10 : (10 : Fin 12) ∉ U := by
      intro h10
      apply hno
      exact ⟨10, Finset.mem_inter.mpr ⟨by exact of_decide_eq_true rfl, h10⟩⟩
    have h11 : (11 : Fin 12) ∉ U := by
      intro h11
      apply hno
      exact ⟨11, Finset.mem_inter.mpr ⟨by exact of_decide_eq_true rfl, h11⟩⟩
    obtain ⟨σ, hσ⟩ := hdet
    exact hσ (partSum_gridSum_eq_zero_of_missing_B h10 h11 σ)
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact hP0 p hp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hA
    · exact hB

/-- **Exact detection characterization of the four-cube grid.** -/
theorem detected_gridSum_iff (U : Finset (Fin 12)) :
    Detected (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) U ↔
      PairCover gridPairs U := by
  exact ⟨pairCover_gridPairs_of_detected_gridSum, detected_gridSum_of_pairCover⟩

/-- Detection is the one-family matching predicate for `gridPairs`. -/
lemma grid_matchingFamilyDetected :
    MatchingFamilyDetected
      (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) {gridPairs} := by
  intro U
  constructor
  · intro hdet
    exact ⟨gridPairs, Finset.mem_singleton_self _, (detected_gridSum_iff U).mp hdet⟩
  · rintro ⟨P, hP, hcover⟩
    rw [Finset.mem_singleton] at hP
    subst P
    exact (detected_gridSum_iff U).mpr hcover

/-- **Middle connectivity of a higher long-lower four-cube expansion.** -/
theorem middleConnected_gridFourCubes :
    MiddleConnected
      (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) 6 (6 + 1) := by
  apply Zpd.PaperM2.PartitionKernel.middleConnected_of_pairMatchingFamilyDetected
    (q := 6) (Ms := {gridPairs})
  · intro P hP
    rw [Finset.mem_singleton] at hP
    subst P
    exact gridPairs_pairMatching
  · exact grid_matchingFamilyDetected

/-- Every detected grid set has at least five labels. -/
lemma five_le_card_of_detected_gridSum {U : Finset (Fin 12)}
    (hdet : Detected (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) U) :
    5 ≤ U.card := by
  obtain ⟨T, hTU, hTcard, _hTcover⟩ :=
    Zpd.PaperM2.CubeSurvival.exists_pairCover_subset_card gridPairs_pairMatching
      ((detected_gridSum_iff U).mp hdet)
  have hPcard : gridPairs.card = 5 := by
    unfold gridPairs gridCubePairs
    exact of_decide_eq_true rfl
  calc
    5 = T.card := by rw [hTcard, hPcard]
    _ ≤ U.card := Finset.card_le_card hTU

/-- The grid expansion has no detected set of cardinality at most three. -/
lemma grid_higherDetected :
    ∀ U : Finset (Fin 12),
      Detected (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) U →
        3 < U.card := by
  intro U hdet
  have h5 := five_le_card_of_detected_gridSum hdet
  have h35 : 3 < 5 := of_decide_eq_true rfl
  exact Nat.lt_of_lt_of_le h35 h5

/-- The grid expansion satisfies the depth-three low-margin kernel premise. -/
lemma grid_lowMarginKernel :
    Zpd.PaperM2.CubeFiltrationKernel.LowMarginKernel
      (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) 3 := by
  intro U hUcard σ
  by_contra hne
  have hgt := grid_higherDetected U ⟨σ, hne⟩
  exact (Nat.lt_irrefl U.card (Nat.lt_trans hUcard hgt)).elim

/-- One explicit minimum transversal of all five grid pairs. -/
def gridMinimalWitness : Finset (Fin 12) := {0, 3, 6, 8, 10}

/-- The displayed transversal is an inclusion-minimal detected five-set. -/
lemma gridMinimalWitness_minimalDetected :
    MinimalDetected
      (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2)))
      gridMinimalWitness := by
  have hcover : PairCover gridPairs gridMinimalWitness := by
    unfold gridPairs gridCubePairs gridMinimalWitness PairCover
    exact of_decide_eq_true rfl
  constructor
  · exact detected_gridSum_of_pairCover hcover
  · intro A hAsub hAdet
    have h5 := five_le_card_of_detected_gridSum hAdet
    have hWcard : gridMinimalWitness.card = 5 := by
      unfold gridMinimalWitness
      exact of_decide_eq_true rfl
    have hAlt : A.card < 5 := by
      rw [← hWcard]
      exact Finset.card_lt_card hAsub
    exact (Nat.not_le_of_gt hAlt) h5

/-- The grid expansion has a lower minimal detected witness at `q = 6`. -/
lemma grid_hasLowerMinimalDetected :
    Zpd.PaperM2.DepthThreeLower.HasLowerMinimalDetected (q := 6)
      (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) := by
  refine ⟨gridMinimalWitness, gridMinimalWitness_minimalDetected, ?_⟩
  unfold gridMinimalWitness
  exact of_decide_eq_true rfl

/-! ## Support size and exclusion of a short expansion -/

/-- The zero coefficient vector has empty word support. -/
lemma wordSupport_zero {m : ℕ} :
    wordSupport (0 : Equiv.Perm (Fin m) → F) = ∅ := by
  apply Finset.ext
  intro σ
  constructor
  · intro hσ
    exact ((mem_wordSupport.mp hσ) rfl).elim
  · intro hσ
    exact (List.not_mem_nil hσ).elim

/-- Support is subadditive under addition. -/
lemma wordSupport_add_subset {m : ℕ} {α β : Equiv.Perm (Fin m) → F} :
    wordSupport (α + β) ⊆ wordSupport α ∪ wordSupport β := by
  intro τ hτ
  have hne := mem_wordSupport.mp hτ
  by_cases hα : α τ = 0
  · have hβ : β τ ≠ 0 := by
      intro hβ
      apply hne
      simp only [Pi.add_apply, hα, hβ, add_zero]
    exact Finset.mem_union_right _ (mem_wordSupport.mpr hβ)
  · exact Finset.mem_union_left _ (mem_wordSupport.mpr hα)

/-- With disjoint supports, addition has exactly the union support. -/
lemma wordSupport_add_eq_union_of_disjoint {m : ℕ} {α β : Equiv.Perm (Fin m) → F}
    (hdis : Disjoint (wordSupport α) (wordSupport β)) :
    wordSupport (α + β) = wordSupport α ∪ wordSupport β := by
  apply Finset.Subset.antisymm wordSupport_add_subset
  intro τ hτ
  rcases Finset.mem_union.mp hτ with hα | hβ
  · have hαne := mem_wordSupport.mp hα
    have hβzero : β τ = 0 := by
      by_contra hβne
      exact (Finset.disjoint_left.mp hdis hα) (mem_wordSupport.mpr hβne)
    apply mem_wordSupport.mpr
    simp only [Pi.add_apply, hβzero, add_zero]
    exact hαne
  · have hβne := mem_wordSupport.mp hβ
    have hαzero : α τ = 0 := by
      by_contra hαne
      exact (Finset.disjoint_left.mp hdis (mem_wordSupport.mpr hαne)) hβ
    apply mem_wordSupport.mpr
    simp only [Pi.add_apply, hαzero, zero_add]
    exact hβne

/-- Support can only shrink under scalar multiplication. -/
lemma wordSupport_smul_subset {m : ℕ} (c : F) (α : Equiv.Perm (Fin m) → F) :
    wordSupport (c • α) ⊆ wordSupport α := by
  intro τ hτ
  apply mem_wordSupport.mpr
  intro hzero
  have hne := mem_wordSupport.mp hτ
  apply hne
  simp only [Pi.smul_apply, smul_eq_mul, hzero, mul_zero]

/-- Support cardinality is subadditive under addition. -/
lemma card_wordSupport_add_le {m : ℕ} {α β : Equiv.Perm (Fin m) → F} :
    (wordSupport (α + β)).card ≤ (wordSupport α).card + (wordSupport β).card := by
  calc
    (wordSupport (α + β)).card ≤ (wordSupport α ∪ wordSupport β).card :=
      Finset.card_le_card wordSupport_add_subset
    _ ≤ (wordSupport α).card + (wordSupport β).card := Finset.card_union_le _ _

/-- A signed cube of depth `t` has at most `2^t` support words. -/
lemma card_wordSupport_eval_le {m t : ℕ} (C : CubeTerm F m t) :
    (wordSupport (eval C)).card ≤ 2 ^ t := by
  unfold eval
  calc
    (wordSupport (C.coeff • cubeVec (F := F) C.edges C.base)).card ≤
        (wordSupport (cubeVec (F := F) C.edges C.base)).card :=
      Finset.card_le_card (wordSupport_smul_subset C.coeff _)
    _ = 2 ^ t := by
      rw [Zpd.PaperM2.SupportEquality.card_wordSupport_cubeVec C.edges C.disjoint C.base,
        C.length_eq]

/-- An expansion of length `n` has at most `8*n` depth-three support words. -/
lemma card_wordSupport_evalList_le_eight_mul_length {m : ℕ}
    (Cs : List (CubeTerm F m 3)) :
    (wordSupport (evalList Cs)).card ≤ 8 * Cs.length := by
  induction Cs with
  | nil =>
      rw [evalList_nil, wordSupport_zero, Finset.card_empty]
      exact Nat.zero_le _
  | cons C Cs ih =>
      rw [evalList_cons, List.length_cons]
      calc
        (wordSupport (eval C + evalList Cs)).card ≤
            (wordSupport (eval C)).card + (wordSupport (evalList Cs)).card :=
          card_wordSupport_add_le
        _ ≤ 2 ^ 3 + 8 * Cs.length := Nat.add_le_add (card_wordSupport_eval_le C) ih
        _ = 8 + 8 * Cs.length := by rw [show 2 ^ 3 = 8 from rfl]
        _ = 8 * Cs.length + 8 := Nat.add_comm _ _
        _ = 8 * (Cs.length + 1) := by rw [Nat.mul_add, Nat.mul_one]

/-- Disjointness is inherited by a union on the left. -/
lemma disjoint_union_left_of_disjoint {m : ℕ}
    {A B C : Finset (Equiv.Perm (Fin m))}
    (hAC : Disjoint A C) (hBC : Disjoint B C) : Disjoint (A ∪ B) C := by
  apply Finset.disjoint_left.mpr
  intro x hx hxC
  rcases Finset.mem_union.mp hx with hxA | hxB
  · exact (Finset.disjoint_left.mp hAC hxA) hxC
  · exact (Finset.disjoint_left.mp hBC hxB) hxC

/-- Support words of a grid cube preserve its labels at positions eight and ten. -/
lemma grid_support_positions {base τ : Equiv.Perm (Fin 12)}
    (hτ : cubeVec (F := ZMod 2) gridEdges base τ ≠ 0) :
    τ 8 = base 8 ∧ τ 10 = base 10 := by
  have hA := cubeVec_support_externalEdge (F := ZMod 2)
    gridEdges_disjoint gridGapA_external base τ hτ
  have hB := cubeVec_support_externalEdge (F := ZMod 2)
    gridEdges_disjoint gridGapB_external base τ hτ
  constructor
  · exact hA.1
  · exact hB.1

/-- Different values at the two marker positions make grid supports disjoint. -/
lemma grid_support_disjoint_of_positions_ne {base₁ base₂ : Equiv.Perm (Fin 12)}
    (hne : (base₁ 8, base₁ 10) ≠ (base₂ 8, base₂ 10)) :
    Disjoint (wordSupport (cubeVec (F := ZMod 2) gridEdges base₁))
      (wordSupport (cubeVec (F := ZMod 2) gridEdges base₂)) := by
  apply Finset.disjoint_left.mpr
  intro τ h₁ h₂
  have v₁ := grid_support_positions (mem_wordSupport.mp h₁)
  have v₂ := grid_support_positions (mem_wordSupport.mp h₂)
  apply hne
  apply Prod.ext
  · exact v₁.1.symm.trans v₂.1
  · exact v₁.2.symm.trans v₂.2

/-- Identity and `B` supports are disjoint. -/
lemma gridDisjoint_0_B : Disjoint
    (wordSupport (cubeVec (F := ZMod 2) gridEdges 1))
    (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseB)) :=
  grid_support_disjoint_of_positions_ne (of_decide_eq_true rfl)

/-- Identity and `A` supports are disjoint. -/
lemma gridDisjoint_0_A : Disjoint
    (wordSupport (cubeVec (F := ZMod 2) gridEdges 1))
    (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseA)) :=
  grid_support_disjoint_of_positions_ne (of_decide_eq_true rfl)

/-- Identity and double-flip supports are disjoint. -/
lemma gridDisjoint_0_AB : Disjoint
    (wordSupport (cubeVec (F := ZMod 2) gridEdges 1))
    (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseAB)) :=
  grid_support_disjoint_of_positions_ne (of_decide_eq_true rfl)

/-- `B` and `A` supports are disjoint. -/
lemma gridDisjoint_B_A : Disjoint
    (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseB))
    (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseA)) :=
  grid_support_disjoint_of_positions_ne (of_decide_eq_true rfl)

/-- `B` and double-flip supports are disjoint. -/
lemma gridDisjoint_B_AB : Disjoint
    (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseB))
    (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseAB)) :=
  grid_support_disjoint_of_positions_ne (of_decide_eq_true rfl)

/-- `A` and double-flip supports are disjoint. -/
lemma gridDisjoint_A_AB : Disjoint
    (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseA))
    (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseAB)) :=
  grid_support_disjoint_of_positions_ne (of_decide_eq_true rfl)

/-- The first two supports are jointly disjoint from `A`. -/
lemma gridDisjoint_01_A : Disjoint
    (wordSupport (cubeVec (F := ZMod 2) gridEdges 1) ∪
      wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseB))
    (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseA)) :=
  disjoint_union_left_of_disjoint gridDisjoint_0_A gridDisjoint_B_A

/-- The first two supports are jointly disjoint from the double flip. -/
lemma gridDisjoint_01_AB : Disjoint
    (wordSupport (cubeVec (F := ZMod 2) gridEdges 1) ∪
      wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseB))
    (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseAB)) :=
  disjoint_union_left_of_disjoint gridDisjoint_0_AB gridDisjoint_B_AB

/-- The first three supports are jointly disjoint from the double flip. -/
lemma gridDisjoint_012_AB : Disjoint
    ((wordSupport (cubeVec (F := ZMod 2) gridEdges 1) ∪
      wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseB)) ∪
      wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseA))
    (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseAB)) :=
  disjoint_union_left_of_disjoint gridDisjoint_01_AB gridDisjoint_A_AB

/-- Reassociate the grid sum for its support decomposition. -/
lemma gridSum_eq_leftAssociated :
    eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2)) =
      ((cubeVec (F := ZMod 2) gridEdges 1 +
        cubeVec (F := ZMod 2) gridEdges gridBaseB) +
        cubeVec (F := ZMod 2) gridEdges gridBaseA) +
        cubeVec (F := ZMod 2) gridEdges gridBaseAB := by
  simp only [gridCubes, evalList_cons, evalList_nil, add_zero, eval_gridCube]
  abel

/-- The grid sum has exactly the union of its four eight-word supports. -/
lemma wordSupport_gridSum :
    wordSupport (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) =
      ((wordSupport (cubeVec (F := ZMod 2) gridEdges 1) ∪
        wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseB)) ∪
        wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseA)) ∪
        wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseAB) := by
  rw [gridSum_eq_leftAssociated]
  have h01 :
      wordSupport (cubeVec (F := ZMod 2) gridEdges 1 +
        cubeVec (F := ZMod 2) gridEdges gridBaseB) =
        wordSupport (cubeVec (F := ZMod 2) gridEdges 1) ∪
          wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseB) :=
    wordSupport_add_eq_union_of_disjoint gridDisjoint_0_B
  have hdis01 :
      Disjoint (wordSupport (cubeVec (F := ZMod 2) gridEdges 1 +
        cubeVec (F := ZMod 2) gridEdges gridBaseB))
        (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseA)) := by
    rw [h01]
    exact gridDisjoint_01_A
  have h012 :
      wordSupport ((cubeVec (F := ZMod 2) gridEdges 1 +
        cubeVec (F := ZMod 2) gridEdges gridBaseB) +
        cubeVec (F := ZMod 2) gridEdges gridBaseA) =
        (wordSupport (cubeVec (F := ZMod 2) gridEdges 1) ∪
          wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseB)) ∪
          wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseA) := by
    calc
      _ = wordSupport (cubeVec (F := ZMod 2) gridEdges 1 +
          cubeVec (F := ZMod 2) gridEdges gridBaseB) ∪
          wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseA) :=
        wordSupport_add_eq_union_of_disjoint hdis01
      _ = _ := by rw [h01]
  have hdis012 :
      Disjoint (wordSupport ((cubeVec (F := ZMod 2) gridEdges 1 +
        cubeVec (F := ZMod 2) gridEdges gridBaseB) +
        cubeVec (F := ZMod 2) gridEdges gridBaseA))
        (wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseAB)) := by
    rw [h012]
    exact gridDisjoint_012_AB
  calc
    _ = wordSupport ((cubeVec (F := ZMod 2) gridEdges 1 +
        cubeVec (F := ZMod 2) gridEdges gridBaseB) +
        cubeVec (F := ZMod 2) gridEdges gridBaseA) ∪
        wordSupport (cubeVec (F := ZMod 2) gridEdges gridBaseAB) :=
      wordSupport_add_eq_union_of_disjoint hdis012
    _ = _ := by rw [h012]

/-- The four-cube grid has exactly thirty-two support words. -/
theorem card_wordSupport_gridSum :
    (wordSupport (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2)))).card = 32 := by
  rw [wordSupport_gridSum]
  rw [Finset.card_union_of_disjoint gridDisjoint_012_AB]
  rw [Finset.card_union_of_disjoint gridDisjoint_01_A]
  rw [Finset.card_union_of_disjoint gridDisjoint_0_B]
  rw [Zpd.PaperM2.SupportEquality.card_wordSupport_cubeVec gridEdges gridEdges_disjoint]
  rw [Zpd.PaperM2.SupportEquality.card_wordSupport_cubeVec gridEdges gridEdges_disjoint]
  rw [Zpd.PaperM2.SupportEquality.card_wordSupport_cubeVec gridEdges gridEdges_disjoint]
  rw [Zpd.PaperM2.SupportEquality.card_wordSupport_cubeVec gridEdges gridEdges_disjoint]
  exact of_decide_eq_true rfl

/-- Consequently the grid has no expansion by at most two signed depth-three cubes. -/
theorem grid_not_shortDepthThreeExpansion :
    ¬ Zpd.PaperM2.DepthThreeLower.ShortDepthThreeExpansion (q := 6)
      (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) := by
  rintro ⟨Cs, hlen, hα⟩
  have hbound := card_wordSupport_evalList_le_eight_mul_length Cs
  have hmul : 8 * Cs.length ≤ 8 * 2 := Nat.mul_le_mul_left 8 hlen
  have hcard : (wordSupport (evalList Cs)).card ≤ 16 := by
    calc
      (wordSupport (evalList Cs)).card ≤ 8 * Cs.length := hbound
      _ ≤ 8 * 2 := hmul
      _ = 16 := rfl
  rw [← hα, card_wordSupport_gridSum] at hcard
  exact (Nat.not_le_of_gt (of_decide_eq_true rfl)) hcard

/-- Complete unconditional package for the explicit higher long-lower example. -/
theorem grid_higherLongLower_package :
    Zpd.PaperM2.CubeFiltrationKernel.LowMarginKernel
      (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) 3 ∧
    (∀ U : Finset (Fin 12),
      Detected (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) U →
        3 < U.card) ∧
    Zpd.PaperM2.DepthThreeLower.HasLowerMinimalDetected (q := 6)
      (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) ∧
    ¬ Zpd.PaperM2.DepthThreeLower.ShortDepthThreeExpansion (q := 6)
      (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) ∧
    MiddleConnected
      (eval (gridCube (ZMod 2) 1) + evalList (gridCubes (ZMod 2))) 6 (6 + 1) := by
  exact ⟨grid_lowMarginKernel, grid_higherDetected, grid_hasLowerMinimalDetected,
    grid_not_shortDepthThreeExpansion, middleConnected_gridFourCubes⟩

end Zpd.PaperM2.LongCubeRecursive
