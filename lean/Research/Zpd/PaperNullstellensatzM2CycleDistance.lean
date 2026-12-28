import Research.Zpd.PaperNullstellensatzM2LongJoin
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Exact transposition distance for the joining argument

The support-size estimate in `JoinDistance` is only an upper bound.  This file
uses the cycle type to define the absolute length of a permutation and builds
a factorization of exactly that length.
-/

open scoped BigOperators
open Equiv
open Classical

namespace Zpd.PaperM2.JoinDistance

/-- Number of transpositions in a reduced factorization: each cycle of
length `n` contributes `n - 1`. -/
def transpositionRank {α : Type*} [Fintype α] [DecidableEq α]
    (f : Perm α) : ℕ :=
  f.supportFinset.card - Multiset.card f.cycleType

/-- The rank is also the sum of the cycle lengths minus the number of
nonidentity cycles. -/
theorem transpositionRank_eq_cycleType {α : Type*} [Fintype α]
    [DecidableEq α] (f : Perm α) :
    transpositionRank f = f.cycleType.sum - Multiset.card f.cycleType := by
  unfold transpositionRank
  rw [Perm.sum_cycleType]

/-- The rank of a single cycle is one less than its support size. -/
theorem transpositionRank_of_isCycle {α : Type*} [Fintype α]
    [DecidableEq α] {f : Perm α} (hf : f.IsCycle) :
    transpositionRank f + 1 = f.supportFinset.card := by
  have hcard : Multiset.card f.cycleType = 1 :=
    Perm.card_cycleType_eq_one.mpr hf
  have hle : Multiset.card f.cycleType ≤ f.supportFinset.card := by
    rw [hcard]
    have htwo := hf.two_le_card_supportFinset
    exact by omega
  unfold transpositionRank
  have harith : f.supportFinset.card - Multiset.card f.cycleType + 1 =
      f.supportFinset.card := by
    exact by omega
  exact harith

/-- Every cycle has a transposition factorization with one fewer factor than
its support size.  Removing the first point of a cycle gives the recursive
step; a two-cycle is the base case. -/
theorem exists_swap_factorization_length_of_isCycle {α : Type*} [Fintype α]
    [DecidableEq α] {f : Perm α} (hf : f.IsCycle) :
    ∃ L : List (Perm α), L.prod = f ∧ (∀ g ∈ L, g.IsSwap) ∧
      L.length + 1 = f.supportFinset.card := by
  let x : α := Classical.choose hf
  have hx : f x ≠ x := (Classical.choose_spec hf).1
  by_cases hffx : f (f x) = x
  · have hfx : f = swap x (f x) := hf.eq_swap_of_apply_apply_eq_self hx hffx
    have hswap : (swap x (f x)).IsSwap := Perm.swap_isSwap_iff.mpr hx.symm
    have hcard : f.supportFinset.card = 2 := by
      rw [hfx]
      exact Perm.card_supportFinset_swap hx.symm
    refine ⟨[swap x (f x)], ?_, ?_, ?_⟩
    · rw [List.prod_singleton]
      exact hfx.symm
    · intro g hg
      rw [List.mem_singleton] at hg
      rw [hg]
      exact hswap
    · rw [List.length_singleton]
      exact by omega
  · let g : Perm α := swap x (f x) * f
    have hg : g.IsCycle := hf.swap_mul hx hffx
    have hcard : g.supportFinset.card + 1 = f.supportFinset.card := by
      dsimp [g]
      rw [← Finset.insert_erase (Perm.mem_supportFinset_iff.mpr hx),
        Perm.supportFinset_swap_mul_eq f x hffx,
        Finset.card_insert_of_notMem (Finset.notMem_erase x _),
        Finset.sdiff_singleton_eq_erase]
    have hlt : g.supportFinset.card < f.supportFinset.card := by
      dsimp [g]
      exact Perm.card_supportFinset_swap_mul hx
    obtain ⟨L, hprod, hswaps, hlength⟩ :=
      exists_swap_factorization_length_of_isCycle hg
    refine ⟨swap x (f x) :: L, ?_, ?_, ?_⟩
    · rw [List.prod_cons, hprod]
      dsimp [g]
      rw [← mul_assoc, Perm.mul_def (swap x (f x)), swap_swap, ← Perm.one_def,
        one_mul]
    · intro u hu
      rw [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact Perm.swap_isSwap_iff.mpr hx.symm
      · exact hswaps u hu
    · rw [List.length_cons]
      exact by omega
  termination_by f.supportFinset.card

/-- A multiset of integers at least two has at least as large a sum as its
number of entries. -/
theorem multiset_card_le_sum_of_two_le (s : Multiset ℕ)
    (hs : ∀ n ∈ s, 2 ≤ n) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact Nat.zero_le _
  | @cons a s ih =>
      have ha : 2 ≤ a := hs a (Multiset.mem_cons_self a s)
      have htail : ∀ n ∈ s, 2 ≤ n := by
        intro n hn
        exact hs n (Multiset.mem_cons_of_mem hn)
      have hih := ih htail
      have harith : (a ::ₘ s).card ≤ (a ::ₘ s).sum := by
        simp only [Multiset.card_cons, Multiset.sum_cons]
        exact by omega
      exact harith

/-- Disjoint cycles add their reduced transposition lengths. -/
theorem transpositionRank_mul_of_disjoint {α : Type*} [Fintype α]
    [DecidableEq α] {f g : Perm α} (h : Perm.Disjoint f g) :
    transpositionRank (f * g) = transpositionRank f + transpositionRank g := by
  have hfle : Multiset.card f.cycleType ≤ f.supportFinset.card := by
    rw [← Perm.sum_cycleType f]
    exact multiset_card_le_sum_of_two_le f.cycleType
      (fun n hn => Perm.two_le_of_mem_cycleType hn)
  have hgle : Multiset.card g.cycleType ≤ g.supportFinset.card := by
    rw [← Perm.sum_cycleType g]
    exact multiset_card_le_sum_of_two_le g.cycleType
      (fun n hn => Perm.two_le_of_mem_cycleType hn)
  have harith :
      (f.supportFinset.card + g.supportFinset.card) -
          (Multiset.card f.cycleType + Multiset.card g.cycleType) =
        (f.supportFinset.card - Multiset.card f.cycleType) +
          (g.supportFinset.card - Multiset.card g.cycleType) := by
    exact by omega
  unfold transpositionRank
  rw [h.card_supportFinset_mul, h.cycleType_mul, Multiset.card_add]
  exact harith

/-- **Exact upper bound.** Every permutation of a finite type has a
transposition factorization whose length is its cycle rank. -/
theorem exists_swap_factorization_transpositionRank {α : Type*} [Fintype α]
    [DecidableEq α] (f : Perm α) :
    ∃ L : List (Perm α), L.prod = f ∧ (∀ g ∈ L, g.IsSwap) ∧
      L.length = transpositionRank f := by
  induction f using Perm.cycle_induction_on with
  | base_one =>
      refine ⟨[], rfl, ?_, ?_⟩
      · intro g hg
        exact (List.not_mem_nil hg).elim
      · unfold transpositionRank
        simp only [List.length_nil, Perm.supportFinset_one, Finset.card_empty,
          Perm.cycleType_one, Multiset.card_zero, Nat.sub_zero]
  | base_cycles f hf =>
      obtain ⟨L, hprod, hswaps, hlength⟩ :=
        exists_swap_factorization_length_of_isCycle hf
      refine ⟨L, hprod, hswaps, ?_⟩
      have hrank := transpositionRank_of_isCycle hf
      exact by omega
  | induction_disjoint f g hdisjoint hfcycle hfind hgind =>
      obtain ⟨L, hLprod, hLswaps, hLlength⟩ := hfind
      obtain ⟨K, hKprod, hKswaps, hKlength⟩ := hgind
      refine ⟨L ++ K, ?_, ?_, ?_⟩
      · rw [List.prod_append, hLprod, hKprod]
      · intro u hu
        rw [List.mem_append] at hu
        rcases hu with hu | hu
        · exact hLswaps u hu
        · exact hKswaps u hu
      · rw [List.length_append, hLlength, hKlength,
          transpositionRank_mul_of_disjoint hdisjoint]

/-- A finite graph has at least as many edges, counted after also counting
one vertex per component, as it has vertices.  This is the spanning-forest
estimate; no acyclicity of the original graph is assumed. -/
theorem simpleGraph_card_le_edge_components {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    Nat.card V ≤ G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  classical
  obtain ⟨F, hle, hacyclic, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hcomponentEquiv : F.ConnectedComponent ≃ G.ConnectedComponent :=
    Quot.congrRight (fun a b => by rw [hreach])
  have hcomponents : Nat.card F.ConnectedComponent =
      Nat.card G.ConnectedComponent := Nat.card_congr hcomponentEquiv
  have hedges : F.edgeSet.ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hle)
  have hforest := hacyclic.ncard_edgeSet_add_card_connectedComponent
  have harith : Nat.card V ≤ G.edgeSet.ncard +
      Nat.card G.ConnectedComponent := by
    exact by omega
  exact harith

/-- The graph whose edges are the ordered transposition pairs in `L`, with
orientation forgotten. -/
def pairTranspositionGraph {α : Type*} [DecidableEq α]
    (L : List (α × α)) : SimpleGraph α where
  Adj x y := x ≠ y ∧ ((x, y) ∈ L ∨ (y, x) ∈ L)
  symm := ⟨by
    intro x y hxy
    refine ⟨hxy.1.symm, ?_⟩
    rcases hxy.2 with h | h
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨by
    intro x hx
    exact hx.1 rfl⟩

/-- Adding a pair can only enlarge the transposition graph. -/
theorem pairTranspositionGraph_mono_tail {α : Type*} [DecidableEq α]
    (p : α × α) (L : List (α × α)) :
    pairTranspositionGraph L ≤ pairTranspositionGraph (p :: L) := by
  intro x y hxy
  refine ⟨hxy.1, ?_⟩
  rcases hxy.2 with h | h
  · exact Or.inl (List.mem_cons_of_mem p h)
  · exact Or.inr (List.mem_cons_of_mem p h)

/-- One of the listed transpositions moves a point only along an edge of its
transposition graph. -/
theorem reachable_swap_of_mem {α : Type*} [DecidableEq α]
    {L : List (α × α)} {p : α × α} (hp : p ∈ L) (hpne : p.1 ≠ p.2)
    (z : α) :
    (pairTranspositionGraph L).Reachable z (swap p.1 p.2 z) := by
  by_cases hz : swap p.1 p.2 z = z
  · rw [hz]
  · apply SimpleGraph.Adj.reachable
    have hzmem : z = p.1 ∨ z = p.2 := by
      by_contra h
      push Not at h
      exact hz (swap_apply_of_ne_of_ne h.1 h.2)
    rcases hzmem with rfl | rfl
    · rw [swap_apply_left]
      exact ⟨hpne, Or.inl hp⟩
    · rw [swap_apply_right]
      exact ⟨hpne.symm, Or.inr hp⟩

/-- The product of the listed transpositions moves every point within its
connected component. -/
theorem reachable_listProd_swap {α : Type*} [DecidableEq α]
    (L : List (α × α)) (hne : ∀ p ∈ L, p.1 ≠ p.2) (z : α) :
    (pairTranspositionGraph L).Reachable z
      ((L.map fun p => swap p.1 p.2).prod z) := by
  induction L with
  | nil => exact SimpleGraph.Reachable.refl z
  | cons p K ih =>
      have hneK : ∀ q ∈ K, q.1 ≠ q.2 := by
        intro q hq
        exact hne q (List.mem_cons_of_mem p hq)
      have htailK := ih hneK
      have htail := htailK.mono (pairTranspositionGraph_mono_tail p K)
      have hpne : p.1 ≠ p.2 := hne p List.mem_cons_self
      have hhead := reachable_swap_of_mem (L := p :: K) (p := p)
        List.mem_cons_self hpne ((K.map fun q => swap q.1 q.2).prod z)
      have hproduct : (((p :: K).map fun q => swap q.1 q.2).prod) z =
          swap p.1 p.2 (((K.map fun q => swap q.1 q.2).prod) z) := by
        simp only [List.map_cons, List.prod_cons, Perm.mul_apply]
      rw [hproduct]
      exact htail.trans hhead

/-- Reachability is inherited by every natural power of a permutation when
one step is reachable. -/
theorem reachable_perm_pow {α : Type*} {G : SimpleGraph α} {f : Perm α}
    (hf : ∀ z, G.Reachable z (f z)) : ∀ n z, G.Reachable z ((f ^ n) z) := by
  intro n
  induction n with
  | zero =>
      intro z
      exact SimpleGraph.Reachable.refl z
  | succ n ih =>
      intro z
      have hstep := hf ((f ^ n) z)
      have hpower : (f ^ (n + 1)) z = f ((f ^ n) z) := by
        rw [pow_succ', Perm.mul_apply]
      rw [hpower]
      exact (ih z).trans hstep

/-- Points in one cycle of a product of the listed transpositions lie in one
graph component. -/
theorem sameCycle_reachable_of_pair_factorization {α : Type*} [Finite α]
    [DecidableEq α] {L : List (α × α)} {f : Perm α}
    (hne : ∀ p ∈ L, p.1 ≠ p.2)
    (hprod : (L.map fun p => swap p.1 p.2).prod = f)
    {x y : α} (hxy : f.SameCycle x y) :
    (pairTranspositionGraph L).Reachable x y := by
  have hfstep : ∀ z, (pairTranspositionGraph L).Reachable z (f z) := by
    intro z
    rw [← hprod]
    exact reachable_listProd_swap L hne z
  obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hxy
  rw [← hn]
  exact reachable_perm_pow hfstep n x

/-- The edge set of a transposition-pair graph has at most as many elements
as the list has entries; repeated and reversed pairs only make the graph
smaller than this bound. -/
theorem ncard_edgeSet_pairTranspositionGraph_le {α : Type*} [DecidableEq α]
    (L : List (α × α)) :
    (pairTranspositionGraph L).edgeSet.ncard ≤ L.length := by
  classical
  let E : List (Sym2 α) := L.map fun p => s(p.1, p.2)
  have hsub : (pairTranspositionGraph L).edgeSet ⊆
      (↑E.toFinset : Set (Sym2 α)) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
        change (pairTranspositionGraph L).Adj x y at he
        change s(x, y) ∈ E.toFinset
        simp only [E, List.mem_toFinset, List.mem_map]
        rcases he.2 with hxy | hyx
        · exact ⟨(x, y), hxy, rfl⟩
        · exact ⟨(y, x), hyx, Sym2.eq_swap⟩
  have hcard : (pairTranspositionGraph L).edgeSet.ncard ≤ E.toFinset.card := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub
  have hlist : E.toFinset.card ≤ L.length := by
    calc
      E.toFinset.card ≤ E.length := List.toFinset_card_le E
      _ = L.length := by
        dsimp [E]
        rw [List.length_map]
  exact hcard.trans hlist

/-- A representative of a nonidentity cycle factor is a point of its support;
a fixed point represents itself. -/
noncomputable def orbitRepresentative {α : Type*} [Fintype α] [DecidableEq α]
    (f : Perm α) : (f.cycleFactorsFinset ⊕ Function.fixedPoints f) → α
  | Sum.inl c => Classical.choose ((Perm.mem_cycleFactorsFinset_iff.mp c.property).1)
  | Sum.inr x => x.1

/-- The representative of a cycle factor lies in that factor's support. -/
theorem orbitRepresentative_inl_support {α : Type*} [Fintype α] [DecidableEq α]
    (f : Perm α) (c : f.cycleFactorsFinset) :
    orbitRepresentative f (Sum.inl c) ∈ (c : Perm α).supportFinset := by
  apply Perm.mem_supportFinset_iff.mpr
  exact (Classical.choose_spec
    ((Perm.mem_cycleFactorsFinset_iff.mp c.property).1)).1

/-- Send every cycle factor and fixed point to its graph component. -/
noncomputable def orbitComponent {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (f : Perm α) :
    (f.cycleFactorsFinset ⊕ Function.fixedPoints f) → G.ConnectedComponent :=
  fun i => G.connectedComponentMk (orbitRepresentative f i)

/-- If every permutation cycle is graph-connected, the cycle/fixed-point
indices surject onto graph components. -/
theorem orbitComponent_surjective {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (f : Perm α)
    (hsame : ∀ {x y}, f.SameCycle x y → G.Reachable x y) :
    Function.Surjective (orbitComponent G f) := by
  intro C
  revert C
  refine Quot.ind (fun x => ?_)
  by_cases hx : f x = x
  · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  · let c : f.cycleFactorsFinset := ⟨f.cycleOf x,
      Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
        (Perm.mem_supportFinset_iff.mpr hx)⟩
    refine ⟨Sum.inl c, ?_⟩
    change G.connectedComponentMk (orbitRepresentative f (Sum.inl c)) =
      G.connectedComponentMk x
    apply SimpleGraph.ConnectedComponent.sound
    have hmem := orbitRepresentative_inl_support f c
    change orbitRepresentative f (Sum.inl c) ∈ (f.cycleOf x).supportFinset at hmem
    have hs : f.SameCycle x (orbitRepresentative f (Sum.inl c)) :=
      (Perm.mem_supportFinset_cycleOf_iff' hx).mp hmem
    exact (hsame hs).symm

/-- The number of nonidentity cycles plus fixed points, in the form used by
the component estimate. -/
theorem natCard_cycleFactors_sum_fixedPoints {α : Type*} [Fintype α]
    [DecidableEq α] (f : Perm α) :
    Nat.card (f.cycleFactorsFinset ⊕ Function.fixedPoints f) =
      Multiset.card f.cycleType + (Fintype.card α - f.supportFinset.card) := by
  have hcycle : Nat.card f.cycleFactorsFinset = Multiset.card f.cycleType := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [Perm.cycleType, Multiset.card_map]
    exact Finset.card_def f.cycleFactorsFinset
  have hfixed : Nat.card (Function.fixedPoints f) =
      Fintype.card α - f.supportFinset.card := by
    rw [Nat.card_eq_fintype_card]
    calc
      Fintype.card (Function.fixedPoints f) =
          Fintype.card α - f.cycleType.sum := Perm.card_fixedPoints f
      _ = Fintype.card α - f.supportFinset.card := by rw [Perm.sum_cycleType]
  rw [Nat.card_sum, hcycle, hfixed]

/-- **Lower bound.** Any factorization into transpositions has at least the
cycle-rank number of factors. -/
theorem transpositionRank_le_length_of_pair_factorization {α : Type*}
    [Fintype α] [DecidableEq α] {f : Perm α} {L : List (α × α)}
    (hne : ∀ p ∈ L, p.1 ≠ p.2)
    (hprod : (L.map fun p => swap p.1 p.2).prod = f) :
    transpositionRank f ≤ L.length := by
  let G : SimpleGraph α := pairTranspositionGraph L
  have hsame : ∀ {x y}, f.SameCycle x y → G.Reachable x y := by
    intro x y hxy
    exact sameCycle_reachable_of_pair_factorization hne hprod hxy
  have hsurj : Function.Surjective (orbitComponent G f) :=
    orbitComponent_surjective G f hsame
  have hcomponents : Nat.card G.ConnectedComponent ≤
      Nat.card (f.cycleFactorsFinset ⊕ Function.fixedPoints f) :=
    Nat.card_le_card_of_surjective _ hsurj
  have hindex := natCard_cycleFactors_sum_fixedPoints f
  have hgraph := simpleGraph_card_le_edge_components G
  have hvertices : Nat.card α = Fintype.card α := Nat.card_eq_fintype_card
  rw [hvertices] at hgraph
  have hedges : G.edgeSet.ncard ≤ L.length := by
    exact ncard_edgeSet_pairTranspositionGraph_le L
  have hsupport : f.supportFinset.card ≤ Fintype.card α :=
    Finset.card_le_univ f.supportFinset
  have harith : f.supportFinset.card - Multiset.card f.cycleType ≤ L.length := by
    exact by omega
  exact harith

/-- Convert an abstract list of transpositions to explicit endpoint pairs,
preserving length and product. -/
theorem exists_pair_factorization_of_isSwap_list {α : Type*} [DecidableEq α]
    (L : List (Perm α)) (hswaps : ∀ g ∈ L, g.IsSwap) :
    ∃ P : List (α × α), P.length = L.length ∧
      (P.map fun p => swap p.1 p.2).prod = L.prod ∧
      ∀ p ∈ P, p.1 ≠ p.2 := by
  induction L with
  | nil =>
      refine ⟨[], rfl, rfl, ?_⟩
      intro p hp
      exact (List.not_mem_nil hp).elim
  | cons g K ih =>
      have hg : g.IsSwap := hswaps g List.mem_cons_self
      have hK : ∀ u ∈ K, u.IsSwap := by
        intro u hu
        exact hswaps u (List.mem_cons_of_mem g hu)
      obtain ⟨P, hlength, hprod, hne⟩ := ih hK
      obtain ⟨x, y, hxy, rfl⟩ := hg
      refine ⟨(x, y) :: P, ?_, ?_, ?_⟩
      · rw [List.length_cons, List.length_cons, hlength]
      · change swap x y * (P.map fun p => swap p.1 p.2).prod = swap x y * K.prod
        rw [hprod]
      · intro p hp
        rw [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hxy
        · exact hne p hp

/-- Lower bound in the same `IsSwap` form as the canonical Mathlib
factorizations. -/
theorem transpositionRank_le_length_of_isSwap_factorization {α : Type*}
    [Fintype α] [DecidableEq α] {f : Perm α} {L : List (Perm α)}
    (hprod : L.prod = f) (hswaps : ∀ g ∈ L, g.IsSwap) :
    transpositionRank f ≤ L.length := by
  obtain ⟨P, hlength, hpairprod, hne⟩ :=
    exists_pair_factorization_of_isSwap_list L hswaps
  have hle := transpositionRank_le_length_of_pair_factorization hne
    (hpairprod.trans hprod)
  rw [hlength] at hle
  exact hle

/-- A minimum-length explicit-pair factorization of exactly the cycle rank. -/
theorem exists_minimal_pair_factorization_transpositionRank {α : Type*}
    [Fintype α] [DecidableEq α] (f : Perm α) :
    ∃ P : List (α × α),
      (P.map fun p => swap p.1 p.2).prod = f ∧
      (∀ p ∈ P, p.1 ≠ p.2) ∧ P.length = transpositionRank f ∧
      ∀ Q : List (α × α), (∀ q ∈ Q, q.1 ≠ q.2) →
        (Q.map fun q => swap q.1 q.2).prod = f →
        P.length ≤ Q.length := by
  obtain ⟨L, hprod, hswaps, hlength⟩ :=
    exists_swap_factorization_transpositionRank f
  obtain ⟨P, hPlength, hPprod, hPne⟩ :=
    exists_pair_factorization_of_isSwap_list L hswaps
  refine ⟨P, hPprod.trans hprod, hPne, hPlength.trans hlength, ?_⟩
  intro Q hQne hQprod
  have hle := transpositionRank_le_length_of_pair_factorization hQne hQprod
  rw [hPlength, hlength]
  exact hle

/-- The exact relative transposition distance needed by the source-paper
joining induction, with both an attaining factorization and minimality. -/
theorem exists_minimal_relative_pair_factorization {α : Type*}
    [Fintype α] [DecidableEq α] (σ τ : Perm α) :
    ∃ P : List (α × α),
      (P.map fun p => swap p.1 p.2).prod = τ * σ⁻¹ ∧
      (∀ p ∈ P, p.1 ≠ p.2) ∧
      P.length = transpositionRank (τ * σ⁻¹) ∧
      ∀ Q : List (α × α), (∀ q ∈ Q, q.1 ≠ q.2) →
        (Q.map fun q => swap q.1 q.2).prod = τ * σ⁻¹ →
        P.length ≤ Q.length := by
  exact exists_minimal_pair_factorization_transpositionRank (τ * σ⁻¹)

/-- Cycle rank is unchanged by inversion. -/
theorem transpositionRank_inv {α : Type*} [Fintype α] [DecidableEq α]
    (f : Perm α) : transpositionRank f⁻¹ = transpositionRank f := by
  unfold transpositionRank
  rw [Perm.cycleType_inv, Perm.supportFinset_inv]

/-- Cycle rank is a conjugacy invariant. -/
theorem transpositionRank_conj {α : Type*} [Fintype α] [DecidableEq α]
    (f ψ : Perm α) : transpositionRank (ψ * f * ψ⁻¹) = transpositionRank f := by
  unfold transpositionRank
  rw [Perm.cycleType_conj, Perm.card_supportFinset_conj]

/-- Exactly the identity has cycle rank zero. -/
theorem transpositionRank_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α]
    (f : Perm α) : transpositionRank f = 0 ↔ f = 1 := by
  constructor
  · intro hrank
    obtain ⟨L, hprod, _hswaps, hlength⟩ :=
      exists_swap_factorization_transpositionRank f
    have hzero : L.length = 0 := hlength.trans hrank
    have hnil : L = [] := List.length_eq_zero_iff.mp hzero
    rw [hnil, List.prod_nil] at hprod
    exact hprod.symm
  · rintro rfl
    unfold transpositionRank
    simp only [Perm.supportFinset_one, Finset.card_empty, Perm.cycleType_one,
      Multiset.card_zero, Nat.sub_zero]

/-- Cycle rank is subadditive under multiplication.  This follows from
concatenating two minimum factorizations and applying the lower bound. -/
theorem transpositionRank_mul_le {α : Type*} [Fintype α] [DecidableEq α]
    (f g : Perm α) :
    transpositionRank (f * g) ≤ transpositionRank f + transpositionRank g := by
  obtain ⟨L, hLprod, hLswaps, hLlength⟩ :=
    exists_swap_factorization_transpositionRank f
  obtain ⟨K, hKprod, hKswaps, hKlength⟩ :=
    exists_swap_factorization_transpositionRank g
  have hprod : (L ++ K).prod = f * g := by
    rw [List.prod_append, hLprod, hKprod]
  have hswaps : ∀ u ∈ L ++ K, u.IsSwap := by
    intro u hu
    rw [List.mem_append] at hu
    rcases hu with hu | hu
    · exact hLswaps u hu
    · exact hKswaps u hu
  have hle := transpositionRank_le_length_of_isSwap_factorization hprod hswaps
  rw [List.length_append, hLlength, hKlength] at hle
  exact hle

/-- For a list of pairwise disjoint cycles, rank is exactly the sum of cycle
lengths minus the number of cycles.  The displayed addition avoids natural
truncated subtraction and is the formal form of `ℓ = s_h - h` in the source. -/
theorem transpositionRank_listProd_add_length {α : Type*} [Fintype α]
    [DecidableEq α] (L : List (Perm α)) (hcycle : ∀ f ∈ L, f.IsCycle)
    (hdisjoint : L.Pairwise Perm.Disjoint) :
    transpositionRank L.prod + L.length =
      (L.map fun f => f.supportFinset.card).sum := by
  induction L with
  | nil =>
      have hrank : transpositionRank (1 : Perm α) = 0 :=
        transpositionRank_eq_zero_iff 1 |>.mpr rfl
      simp only [List.prod_nil, List.length_nil, List.map_nil, List.sum_nil,
        hrank, Nat.zero_add]
  | cons f K ih =>
      have hf : f.IsCycle := hcycle f List.mem_cons_self
      have hKcycle : ∀ g ∈ K, g.IsCycle := by
        intro g hg
        exact hcycle g (List.mem_cons_of_mem f hg)
      have hpair := List.pairwise_cons.mp hdisjoint
      have hdprod : Perm.Disjoint f K.prod := Perm.disjoint_prod_right K hpair.1
      have hih := ih hKcycle hpair.2
      have hfRank := transpositionRank_of_isCycle hf
      have hmul := transpositionRank_mul_of_disjoint hdprod
      rw [List.prod_cons, List.length_cons, List.map_cons, List.sum_cons, hmul]
      have harith : transpositionRank f + transpositionRank K.prod +
          (K.length + 1) = f.supportFinset.card +
            (K.map fun g => g.supportFinset.card).sum := by
        exact by omega
      exact harith

/-- Relative transposition distance in the convention of Theorem 4.5. -/
def transpositionDistance {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ : Perm α) : ℕ := transpositionRank (τ * σ⁻¹)

/-- The relative distance from a permutation to itself is zero. -/
theorem transpositionDistance_self {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) : transpositionDistance σ σ = 0 := by
  unfold transpositionDistance
  have hone : σ * σ⁻¹ = 1 := mul_inv_cancel σ
  rw [hone]
  exact transpositionRank_eq_zero_iff 1 |>.mpr rfl

/-- Relative transposition distance is symmetric. -/
theorem transpositionDistance_comm {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ : Perm α) :
    transpositionDistance σ τ = transpositionDistance τ σ := by
  unfold transpositionDistance
  have hinv : σ * τ⁻¹ = (τ * σ⁻¹)⁻¹ := by group
  rw [hinv, transpositionRank_inv]

/-- Distinct permutations have positive relative transposition distance. -/
theorem transpositionDistance_eq_zero_iff {α : Type*} [Fintype α]
    [DecidableEq α] (σ τ : Perm α) :
    transpositionDistance σ τ = 0 ↔ σ = τ := by
  unfold transpositionDistance
  rw [transpositionRank_eq_zero_iff]
  constructor
  · intro h
    exact (mul_inv_eq_one.mp h).symm
  · intro h
    exact mul_inv_eq_one.mpr h.symm

/-- The triangle inequality for relative transposition distance. -/
theorem transpositionDistance_triangle {α : Type*} [Fintype α] [DecidableEq α]
    (σ υ τ : Perm α) :
    transpositionDistance σ τ ≤
      transpositionDistance σ υ + transpositionDistance υ τ := by
  unfold transpositionDistance
  have hprod : (τ * υ⁻¹) * (υ * σ⁻¹) = τ * σ⁻¹ := by group
  have hle := transpositionRank_mul_le (τ * υ⁻¹) (υ * σ⁻¹)
  rw [hprod] at hle
  rw [add_comm]
  exact hle

/-- Reindexing by a common conjugation preserves relative distance. -/
theorem transpositionDistance_conj {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ ψ : Perm α) :
    transpositionDistance (ψ * σ * ψ⁻¹) (ψ * τ * ψ⁻¹) =
      transpositionDistance σ τ := by
  unfold transpositionDistance
  have hrelative : (ψ * τ * ψ⁻¹) * (ψ * σ * ψ⁻¹)⁻¹ =
      ψ * (τ * σ⁻¹) * ψ⁻¹ := by group
  rw [hrelative]
  exact transpositionRank_conj (τ * σ⁻¹) ψ

/-- The relative factorization really has the required target order: its
product sends `σ` to `τ`. -/
theorem relative_pair_factorization_apply {α : Type*} [DecidableEq α]
    {σ τ : Perm α} {P : List (α × α)}
    (hprod : (P.map fun p => swap p.1 p.2).prod = τ * σ⁻¹) :
    (P.map fun p => swap p.1 p.2).prod * σ = τ := by
  rw [hprod]
  group

end Zpd.PaperM2.JoinDistance
