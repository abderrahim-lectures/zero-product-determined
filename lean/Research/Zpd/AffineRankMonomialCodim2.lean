import Research.Zpd.AffineRankMonomialRankOne

/-!
# The codimension-two criterion and the covering statement

This module introduces the slice `S_σ`, the completion set `Z_σ` and the
difference span `D_1(σ)` of Lemma `lem:codim2` of
`papers/zpd-affine-rank-monomial.tex`, and records the codimension-two criterion
and the eleven-subspace covering statement in Lean form.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-- The affine slice `S_σ = {C ∈ K_S : σ(C) = 1, rank C ≤ 2}`. -/
def Ssigma (σ : Module.Dual K (KSpace K)) : Set (KSpace K) :=
  {C | σ C = 1 ∧ C.1.rank ≤ 2}

/-- The set `Z_σ` of rank-at-most-two completions in `V_K` whose top-left block
is the unit slice of `σ`. -/
def Zsigma (σ : Module.Dual K (KSpace K)) : Set (Vmon K) :=
  {z | z.1.rank ≤ 2 ∧
    σ ⟨topLeftLin K z.1, (mem_Vmon_iff z.1).mp z.2⟩ = 1}

/-- The span `D_1(σ)` of differences of elements of `Z_σ`. -/
noncomputable def D1 (σ : Module.Dual K (KSpace K)) : Submodule K (Vmon K) :=
  Submodule.span K
    {v : Vmon K | ∃ z ∈ Zsigma σ, ∃ z' ∈ Zsigma σ, v = z - z'}

/-- `σ` vanishes on the rank-one span `K^{(1)}`. -/
def KillsKOne (σ : Module.Dual K (KSpace K)) : Prop :=
  ∀ C : KSpace K, C ∈ KOne K → σ C = 0

/-- The existence of an affine subspace of `V_K` of dimension at least `42`
avoiding rank at most two. -/
def HasAvoidingDim42 (K : Type*) [Field K] : Prop :=
  ∃ S : AffineSubspace K (Mat7 K),
    (↑S : Set (Mat7 K)) ⊆ (↑(Vmon K) : Set (Mat7 K)) ∧
    (↑S : Set (Mat7 K)).Nonempty ∧
    42 ≤ Module.finrank K S.direction ∧
    AvoidsRankLe2 S

/-- The existence of a functional `σ ≠ 0` killing `K^{(1)}` with
`dim D_1(σ) ≤ 42`. -/
def ExistsGoodSigma (K : Type*) [Field K] : Prop :=
  ∃ σ : Module.Dual K (KSpace K),
    σ ≠ 0 ∧ KillsKOne σ ∧ Module.finrank K (D1 σ) ≤ 42

/-- The covering assertion of Lemma `lem:cover11`. -/
def Cover11Statement (K : Type*) [Field K] : Prop :=
  ∀ σ : Module.Dual K (KSpace K),
    σ ≠ 0 → KillsKOne σ →
      Submodule.span K (Ssigma σ) = ⊤ ∧
        Module.finrank K (D1 σ) = 43

end Monomial
end ZpdAffineRank
