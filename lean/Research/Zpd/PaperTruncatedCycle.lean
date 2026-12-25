import Research.Zpd.TruncatedCycle
import Research.Zpd.TruncatedCyclePhi
import Research.Zpd.TruncatedCycleExact

/-!
# Paper wrapper: `zpd-truncated-cycle.tex`

Paper-facing declarations for "The Truncated Oriented Cycle Algebra is Zero
Product Determined and Not Two-Sided Zero Product Determined".

`TruncatedCycle` contains the explicit model `B_q`, the proof that `B_q` is
associative/unital of dimension `q(q+1)`, its ideal filtration, idempotent
generation and the zpd theorem.  `TruncatedCyclePhi` and
`TruncatedCycleExact` prove the remaining statements involving `Phi_q`,
`T_A`, the witness `t_q`, the rank formulas and the exact ranks over every
field for `q = 2,3,4,5,6`.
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

/-- Theorem `thm:phi-vanishes`: `Phi_q(x,y) = 0` for every two-sided zero pair. -/
theorem paper_thm_phi_vanishes {F : Type*} [Field F] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (x y : TruncatedCycle.Bq F q) (hxy : x * y = 0) (hyx : y * x = 0) :
    TruncatedCycle.Bq.phiBilin (F := F) (q := q) x y = 0 :=
  TruncatedCycle.Bq.thm_phi_vanishes (F := F) (q := q) hq x y hxy hyx

/-- Proposition `prop:witness`: `T_{B_q}(t_q)=0` and `Phi_q(t_q)=1`. -/
theorem paper_prop_witness {F : Type*} [Field F] {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    Zpd.twoSidedMulMap (K := F) (A := TruncatedCycle.Bq F q)
        (TruncatedCycle.Bq.tq (F := F) (q := q)) = 0 ∧
      TruncatedCycle.Bq.phiLin (F := F) (q := q)
        (TruncatedCycle.Bq.tq (F := F) (q := q)) = 1 :=
  TruncatedCycle.Bq.prop_witness (F := F) (q := q) hq

/-- Corollary `cor:bq-not-2zpd`: `B_q` is zpd and not two-sided zpd. -/
theorem paper_cor_bq_not_2zpd {F : Type*} [Field F] {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    IsZPDAlgebra (K := F) (A := TruncatedCycle.Bq F q) ∧
      ¬ IsTwoSidedZPDAlgebra (K := F) (A := TruncatedCycle.Bq F q) :=
  TruncatedCycle.Bq.cor_bq_not_twoSidedZPD (F := F) (q := q) hq

/-- Proposition `prop:multiplication`: surjectivity and kernel dimension of
multiplication. -/
theorem paper_prop_multiplication {F : Type*} [Field F] {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    LinearMap.range (Zpd.mulMap (K := F) (A := TruncatedCycle.Bq F q)) = ⊤ ∧
      Module.finrank F (LinearMap.ker
          (Zpd.mulMap (K := F) (A := TruncatedCycle.Bq F q))) =
        (q * (q + 1)) ^ 2 - q * (q + 1) ∧
      Module.finrank F (Zpd.Z2Algebra (K := F) (A := TruncatedCycle.Bq F q)) =
        (q * (q + 1)) ^ 2 - q * (q + 1) :=
  TruncatedCycle.Bq.prop_multiplication (F := F) (q := q) hq

/-- Proposition `prop:rank-t`: rank and kernel dimension of `T_{B_q}`. -/
theorem paper_prop_rank_t {F : Type*} [Field F] {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    Module.finrank F (LinearMap.range
        (Zpd.twoSidedMulMap (K := F) (A := TruncatedCycle.Bq F q))) =
      (q + 1) * (2 * q - 1) ∧
    Module.finrank F (LinearMap.ker
        (Zpd.twoSidedMulMap (K := F) (A := TruncatedCycle.Bq F q))) =
      (q * (q + 1)) ^ 2 - (q + 1) * (2 * q - 1) :=
  TruncatedCycle.Bq.prop_rank_t (F := F) (q := q) hq

/-- Proposition `prop:w0-bound`: the universal upper bound `dim W_0 ≤ dim ker T - 1`. -/
theorem paper_prop_w0_bound {F : Type*} [Field F] {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    Module.finrank F (Zpd.Z2TwoSided (K := F) (A := TruncatedCycle.Bq F q)) ≤
      Module.finrank F (LinearMap.ker
        (Zpd.twoSidedMulMap (K := F) (A := TruncatedCycle.Bq F q))) - 1 :=
  TruncatedCycle.Bq.prop_w0_bound (F := F) (q := q) hq

/-- Theorem `thm:exact-ranks`: for `q = 2,3,4,5,6` the defect is one.  The
Lean statement holds over every field (hence over `F_2`, `F_3` and `Q`). -/
theorem paper_thm_exact_ranks {F : Type*} [Field F] {q : ℕ} [NeZero q]
    (hq : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6) :
    Module.finrank F (Zpd.Z2TwoSided (K := F) (A := TruncatedCycle.Bq F q)) =
      Module.finrank F (LinearMap.ker
        (Zpd.twoSidedMulMap (K := F) (A := TruncatedCycle.Bq F q))) - 1 :=
  TruncatedCycle.Bq.thm_exact_ranks (F := F) (q := q) hq

/-- The `dim W_0` column of the exact rank table in `thm:exact-ranks`. -/
theorem paper_thm_exact_ranks_values {F : Type*} [Field F] :
    Module.finrank F (Zpd.Z2TwoSided (K := F) (A := TruncatedCycle.Bq F 2)) = 26 ∧
    Module.finrank F (Zpd.Z2TwoSided (K := F) (A := TruncatedCycle.Bq F 3)) = 123 ∧
    Module.finrank F (Zpd.Z2TwoSided (K := F) (A := TruncatedCycle.Bq F 4)) = 364 ∧
    Module.finrank F (Zpd.Z2TwoSided (K := F) (A := TruncatedCycle.Bq F 5)) = 845 ∧
    Module.finrank F (Zpd.Z2TwoSided (K := F) (A := TruncatedCycle.Bq F 6)) = 1686 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := TruncatedCycle.Bq.thm_exact_ranks (F := F) (q := 2) (Or.inl rfl)
    rw [h, (TruncatedCycle.Bq.prop_rank_t (F := F) (q := 2) (by norm_num)).2]
    norm_num
  · have h := TruncatedCycle.Bq.thm_exact_ranks (F := F) (q := 3) (Or.inr (Or.inl rfl))
    rw [h, (TruncatedCycle.Bq.prop_rank_t (F := F) (q := 3) (by norm_num)).2]
    norm_num
  · have h := TruncatedCycle.Bq.thm_exact_ranks (F := F) (q := 4)
      (Or.inr (Or.inr (Or.inl rfl)))
    rw [h, (TruncatedCycle.Bq.prop_rank_t (F := F) (q := 4) (by norm_num)).2]
    norm_num
  · have h := TruncatedCycle.Bq.thm_exact_ranks (F := F) (q := 5)
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rw [h, (TruncatedCycle.Bq.prop_rank_t (F := F) (q := 5) (by norm_num)).2]
    norm_num
  · have h := TruncatedCycle.Bq.thm_exact_ranks (F := F) (q := 6)
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rw [h, (TruncatedCycle.Bq.prop_rank_t (F := F) (q := 6) (by norm_num)).2]
    norm_num

end PaperTruncatedCycle
end Zpd
