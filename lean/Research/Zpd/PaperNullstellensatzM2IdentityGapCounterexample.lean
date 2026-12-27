import Research.Zpd.PaperNullstellensatzM2GapCoverCounterexample

/-!
# Identity-reference gap cover fails at the source boundary `(8, 12)`

The canonical two-word `GapIsolatingCover` was already refuted at `(7, 10)`.
This module gives a different, reference-specific obstruction: even when the
reference word is fixed to be the identity, the source-range cover statement
fails at `(d,m) = (8,12)`.  The computational certificate quantifies only over
the 4,096 label subsets and eleven adjacent-position edges; it does not
enumerate the `12!` permutations.  It does not refute `IsolatingRowVanishing`,
`PartitionLemma`, or the source theorem itself.
-/

namespace Zpd.PaperM2.IdentityGapCounterexample

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.IsolatingSpan

/-- The identity-reference cover restricted to the identity word. -/
def IdentityGapCover (d m : ℕ) : Prop :=
  ∀ τ : Equiv.Perm (Fin m), ∃ U : Finset (Fin m),
    U.card < d ∧ Isolates U (1 : Equiv.Perm (Fin m)) ∧ GapIncreasing τ U

/-- The target word, with its inverse table included for kernel computation. -/
def tauPerm : Equiv.Perm (Fin 12) where
  toFun := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9]
  invFun := ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- The adjacent-position edge indexed by `i : Fin 11`. -/
def edgeTwelve (i : Fin 11) : Edge 12 :=
  ⟨i.castSucc, Nat.succ_lt_succ i.isLt⟩

/-- Finite hitting certificate.  If `U` has fewer than eight labels and
satisfies all eleven gap conditions for `tauPerm`, then some adjacent pair of
the identity word lies outside `U`. -/
def CoverCertificate : Prop :=
  ∀ U : Finset (Fin 12), U.card < 8 →
    (∀ i : Fin 11, tauPerm (edgeTwelve i).pos ∉ U →
      tauPerm (edgeTwelve i).succ ∉ U →
      tauPerm (edgeTwelve i).pos < tauPerm (edgeTwelve i).succ) →
    ∃ i : Fin 11, (1 : Equiv.Perm (Fin 12)) (edgeTwelve i).pos ∉ U ∧
      (1 : Equiv.Perm (Fin 12)) (edgeTwelve i).succ ∉ U

set_option maxRecDepth 100000 in
/-- Kernel check of the finite certificate: 4,096 label subsets and eleven
edges per subset, with no enumeration of permutations. -/
lemma coverCertificate : CoverCertificate := by
  unfold CoverCertificate
  exact of_decide_eq_true rfl

/-- The identity-reference gap cover is false at the source boundary
`(d,m) = (8,12)`.  This refutes only that sufficient cover restriction. -/
theorem not_identityGapCover_eight_twelve : ¬ IdentityGapCover 8 12 := by
  intro hcover
  obtain ⟨U, hU, hisol, hgap⟩ := hcover tauPerm
  have htau : ∀ i : Fin 11, tauPerm (edgeTwelve i).pos ∉ U →
      tauPerm (edgeTwelve i).succ ∉ U →
      tauPerm (edgeTwelve i).pos < tauPerm (edgeTwelve i).succ := by
    intro i hpos hsucc
    exact hgap (edgeTwelve i) hpos hsucc
  obtain ⟨i, hpos, hsucc⟩ := coverCertificate U hU htau
  exact (Zpd.PaperM2.GapCoverCounterexample.not_isolates_of_outside_edge
    (edgeTwelve i) hpos hsucc) hisol

/-- The canonical two-word `GapIsolatingCover` is false at `(d,m) = (8,12)`.
This is a new source-boundary counterexample; it does not refute
`IsolatingRowVanishing`, `PartitionLemma`, or the source theorem itself. -/
theorem not_gapIsolatingCover_eight_twelve : ¬ GapIsolatingCover 8 12 := by
  intro hcover
  apply not_identityGapCover_eight_twelve
  intro τ
  exact hcover (1 : Equiv.Perm (Fin 12)) τ

end Zpd.PaperM2.IdentityGapCounterexample
