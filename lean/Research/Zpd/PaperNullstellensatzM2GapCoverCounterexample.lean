import Research.Zpd.PaperNullstellensatzM2IsolatingSpan

/-!
# A finite counterexample to the two-word gap-isolating cover

The words below give a source-range pair `(d,m) = (7,10)` for which no
retained set of cardinality `< 7` simultaneously isolates the first word and
is gap-increasing for the second.  The finite certificate is computational:
it quantifies only over label subsets and the nine adjacent-position edges,
not over all `10!` permutations.
-/

namespace Zpd.PaperM2.GapCoverCounterexample

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.IsolatingSpan

/-- The first witness word, with its inverse table included so that the
permutation remains computational. -/
def sigmaPerm : Equiv.Perm (Fin 10) where
  toFun := ![5, 9, 7, 1, 2, 0, 6, 8, 3, 4]
  invFun := ![5, 3, 4, 8, 9, 0, 6, 2, 7, 1]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- The second witness word, again with an explicit computational inverse. -/
def tauPerm : Equiv.Perm (Fin 10) where
  toFun := ![7, 5, 3, 9, 6, 2, 8, 4, 1, 0]
  invFun := ![9, 8, 5, 2, 7, 1, 4, 0, 6, 3]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- The adjacent-position edge indexed by `i : Fin 9`. -/
def edgeTen (i : Fin 9) : Edge 10 :=
  ⟨i.castSucc, Nat.succ_lt_succ i.isLt⟩

/-- The finite hitting certificate.  If `U` has fewer than seven labels and
satisfies all nine gap conditions for `tauPerm`, then some adjacent pair of
`sigmaPerm` lies outside `U`. -/
def CoverCertificate : Prop :=
  ∀ U : Finset (Fin 10), U.card < 7 →
    (∀ i : Fin 9, tauPerm (edgeTen i).pos ∉ U →
      tauPerm (edgeTen i).succ ∉ U →
      tauPerm (edgeTen i).pos < tauPerm (edgeTen i).succ) →
    ∃ i : Fin 9, sigmaPerm (edgeTen i).pos ∉ U ∧
      sigmaPerm (edgeTen i).succ ∉ U

set_option maxRecDepth 100000 in
/-- Kernel check of the finite certificate.  This evaluates only 1,024 label
subsets and nine edges per subset; it does not enumerate permutations. -/
lemma coverCertificate : CoverCertificate := by
  unfold CoverCertificate
  exact of_decide_eq_true rfl

/-- An adjacent outside pair can be swapped without changing its staircase
block, so such a pair prevents a partition from isolating its reference word. -/
lemma not_isolates_of_outside_edge {m : ℕ} {U : Finset (Fin m)}
    {w : Equiv.Perm (Fin m)} (e : Edge m)
    (hpos : w e.pos ∉ U) (hsucc : w e.succ ∉ U) : ¬ Isolates U w := by
  intro hisol
  have hsame : SameBlock U w (w * edgePerm e) :=
    sameBlock_mul_edgePerm_of_outside e hpos hsucc
  have heq : w * edgePerm e = w := hisol (w * edgePerm e) hsame
  have happ := congrArg (fun p : Equiv.Perm (Fin m) => p e.pos) heq
  rw [Equiv.Perm.mul_apply, edgePerm_apply_pos] at happ
  have hposeq : e.succ = e.pos := w.injective happ
  exact Edge.pos_ne_succ e hposeq.symm

/-- The canonical two-word `GapIsolatingCover` is false in the first open
source case `(d,m) = (7,10)`.  This refutes that sufficient cover route; it
does not refute `PartitionLemma` or the source theorem itself. -/
theorem not_gapIsolatingCover_seven_ten : ¬ GapIsolatingCover 7 10 := by
  intro hcover
  obtain ⟨U, hU, hisol, hgap⟩ := hcover sigmaPerm tauPerm
  have htau : ∀ i : Fin 9, tauPerm (edgeTen i).pos ∉ U →
      tauPerm (edgeTen i).succ ∉ U →
      tauPerm (edgeTen i).pos < tauPerm (edgeTen i).succ := by
    intro i hpos hsucc
    exact hgap (edgeTen i) hpos hsucc
  obtain ⟨i, hpos, hsucc⟩ := coverCertificate U hU htau
  exact (not_isolates_of_outside_edge (edgeTen i) hpos hsucc) hisol

end Zpd.PaperM2.GapCoverCounterexample
