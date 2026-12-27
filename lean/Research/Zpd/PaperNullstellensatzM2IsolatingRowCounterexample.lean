import Research.Zpd.PaperNullstellensatzM2GapCoverCounterexample

/-!
# A cube counterexample to isolating-row vanishing

At the source-range parameters `(d,m) = (8,12)`, the signed four-cube
based at `witnessWord` lies in the isolating block kernel of the identity
word.  Indeed, an isolating retained set must cover every adjacent pair of
labels.  The finite certificate below shows that every such set of size
`< 8` misses one of the four cube edges, so the canonical cancellation lemma
makes every block sum vanish.  The cube nevertheless has coefficient `1` at
its base word.

This refutes the stronger isolating-row route to `PartitionLemma`; it does
not refute `PartitionLemma` or the source theorem.
-/

namespace Zpd.PaperM2.IsolatingRowCounterexample

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.IsolatingSpan
open Zpd.PaperM2.GapCoverCounterexample

/-- The adjacent-position edge indexed by `i : Fin 11`. -/
def edgeTwelve (i : Fin 11) : Edge 12 :=
  ⟨i.castSucc, Nat.succ_lt_succ i.isLt⟩

/-- Base word of the obstructing cube.  Its four adjacent descents are the
label pairs `(0,2)`, `(3,5)`, `(6,8)`, and `(9,11)`. -/
def witnessWord : Equiv.Perm (Fin 12) where
  toFun := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9]
  invFun := ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- The four disjoint adjacent-position edges of the obstructing cube. -/
def cubeEdges : List (Edge 12) :=
  [edgeTwelve ⟨1, by omega⟩, edgeTwelve ⟨4, by omega⟩,
   edgeTwelve ⟨7, by omega⟩, edgeTwelve ⟨10, by omega⟩]

/-- The four cube edges are pairwise disjoint. -/
lemma disjointEdges_cubeEdges : DisjointEdges cubeEdges := by
  apply disjointEdges_of_nodup_pairwise
  · exact of_decide_eq_true rfl
  · intro e he f hf hne
    simp only [cubeEdges, List.mem_cons, List.not_mem_nil, or_false] at he hf
    rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
      first | exact (hne rfl).elim |
        (simp only [EdgeDisjoint, edgeTwelve, Fin.val_castSucc]; omega)

/-- Finite hitting certificate.  Every retained set of size `< 8` covering
all eleven edges of the label path misses both labels of some cube edge. -/
def CubeMissCertificate : Prop :=
  ∀ U : Finset (Fin 12), U.card < 8 →
    (∀ i : Fin 11, (i.castSucc : Fin 12) ∈ U ∨ i.succ ∈ U) →
    ∃ e ∈ cubeEdges, witnessWord e.pos ∉ U ∧ witnessWord e.succ ∉ U

set_option maxRecDepth 100000 in
/-- Kernel checking evaluates only the `2^12` retained sets, the eleven path
edges, and the four cube edges; no symmetric-group enumeration is used. -/
lemma cubeMissCertificate : CubeMissCertificate := by
  unfold CubeMissCertificate
  exact of_decide_eq_true rfl

/-- A set isolating the identity word covers every adjacent label pair. -/
lemma mem_or_mem_of_isolates_one {U : Finset (Fin 12)}
    (hisol : Isolates U (1 : Equiv.Perm (Fin 12))) (i : Fin 11) :
    (i.castSucc : Fin 12) ∈ U ∨ i.succ ∈ U := by
  by_contra hcover
  push Not at hcover
  have hpos : (1 : Equiv.Perm (Fin 12)) (edgeTwelve i).pos ∉ U := hcover.1
  have hsucc : (1 : Equiv.Perm (Fin 12)) (edgeTwelve i).succ ∉ U := hcover.2
  exact (not_isolates_of_outside_edge (edgeTwelve i) hpos hsucc) hisol

/-- The signed four-cube belongs to the identity's isolating block kernel. -/
lemma isobstructingKernel {F : Type*} [Field F] :
    IsolatingBlockKernel 8 (1 : Equiv.Perm (Fin 12))
      (cubeVec (F := F) cubeEdges witnessWord) := by
  intro U hU hisol τ
  have hpath : ∀ i : Fin 11, (i.castSucc : Fin 12) ∈ U ∨ i.succ ∈ U := by
    intro i
    exact mem_or_mem_of_isolates_one hisol i
  obtain ⟨e, he, hmiss⟩ := cubeMissCertificate U hU hpath
  exact partSum_cubeVec_eq_zero_of_missing cubeEdges disjointEdges_cubeEdges
    witnessWord U e he hmiss τ

/-- The base coefficient certifies that the obstructing cube is nonzero. -/
lemma cubeVec_witnessWord_ne_zero (F : Type*) [Field F] :
    cubeVec (F := F) cubeEdges witnessWord ≠ 0 := by
  intro hzero
  have hbase := congrFun hzero witnessWord
  rw [cubeVec_base cubeEdges disjointEdges_cubeEdges witnessWord] at hbase
  exact one_ne_zero hbase

/-- **The canonical isolating-row vanishing predicate is false at `(8,12)`**
over every field, although `12 < 2*8 - 3` lies in the source range. -/
theorem not_isolatingRowVanishing_eight_twelve (F : Type*) [Field F] :
    ¬ IsolatingRowVanishing F 8 12 := by
  intro hvanish
  have hzero := hvanish (1 : Equiv.Perm (Fin 12))
    (cubeVec (F := F) cubeEdges witnessWord) isobstructingKernel
  exact cubeVec_witnessWord_ne_zero F hzero


end Zpd.PaperM2.IsolatingRowCounterexample
