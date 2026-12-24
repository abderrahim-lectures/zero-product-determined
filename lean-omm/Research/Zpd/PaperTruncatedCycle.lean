import Research.Zpd.TruncatedCycle

/-!
# Paper wrapper: `zpd-truncated-cycle.tex`

Paper-facing declarations for "The Truncated Oriented Cycle Algebra is Zero
Product Determined and Not Two-Sided Zero Product Determined".

`TruncatedCycle` (from the swarm sidecar) contains the explicit model `B_q`,
the proof that `B_q` is associative/unital of dimension `q(q+1)`, its ideal
filtration, idempotent generation and the zpd theorem.  The remaining
statements involving `Phi_q`, `T_A`, the witness `t_q` and the exact ranks are
not yet proved in Lean; see `results/formalization-status.md`.
-/

namespace Zpd
namespace PaperTruncatedCycle

/-- Proposition `prop:recall-zpd-tensor`: the tensor criterion for zpd. -/
theorem paper_prop_recall_zpd_tensor {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A] :
    IsZPDAlgebra (K := K) (A := A) ↔
      LinearMap.ker (mulMap (K := K) (A := A)) =
        Z2Algebra (K := K) (A := A) :=
  TruncatedCycle.prop_recall_zpd_tensor

/-- Lemma `lem:tensor-criterion`: the tensor criterion for 2-zpd. -/
theorem paper_lem_tensor_criterion {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    IsTwoSidedZPDAlgebra (K := K) (A := A) ↔
      Z2TwoSided (K := K) (A := A) =
        LinearMap.ker (twoSidedMulMap (K := K) (A := A)) :=
  TruncatedCycle.lem_tensor_criterion

/-- Theorem `thm:recall-idempotent-zpd` (Brešar). -/
theorem paper_thm_recall_idempotent_zpd {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (h : GeneratedByIdempotents (K := K) (A := A)) :
    IsZPDAlgebra (K := K) (A := A) :=
  TruncatedCycle.thm_recall_idempotent_zpd h

/-- Lemma `lem:bq-structure`. -/
theorem paper_lem_bq_structure {F : Type*} [Field F] {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (∀ x y z : TruncatedCycle.Bq F q, (x * y) * z = x * (y * z)) ∧
    (∀ x : TruncatedCycle.Bq F q, 1 * x = x ∧ x * 1 = x) ∧
    Module.finrank F (TruncatedCycle.Bq F q) = q * (q + 1) := by
  obtain ⟨hassoc, hunit, hdim, _⟩ := TruncatedCycle.lem_bq_structure (F := F) (q := q) hq
  exact ⟨hassoc, hunit, hdim⟩

/-- Lemma `lem:bq-idempotent-generated`. -/
theorem paper_lem_bq_idempotent_generated {F : Type*} [Field F] {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) :
    GeneratedByIdempotents (K := F) (A := TruncatedCycle.Bq F q) :=
  TruncatedCycle.lem_bq_idempotent_generated (F := F) (q := q) hq

/-- Theorem `thm:bq-zpd`: `B_q` is zpd for every `q ≥ 2` and every field. -/
theorem paper_thm_bq_zpd {F : Type*} [Field F] {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    IsZPDAlgebra (K := F) (A := TruncatedCycle.Bq F q) :=
  TruncatedCycle.thm_bq_zpd (F := F) (q := q) hq

end PaperTruncatedCycle
end Zpd
