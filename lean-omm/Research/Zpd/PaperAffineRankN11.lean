import Research.Zpd.AffineRankN11

/-!
# Paper wrapper: `zpd-affine-rank-n11.tex`

Partial formalization of "Affine Rank Avoidance for the Nilpotent `(1,1)`
Algebra `N_{11}`".  `AffineRankN11` proves the kernel normal-form description
(`lem:kernel`), the 40-dimensional lower bound with constant minor `-1`
(`lem:lower`), the affine-fibre criterion and the `s=3` case (`lem:s3`).
The upper-bound computational lemmas (`prop:no-cover`, `cor:no-s0`,
`prop:no-s1`, `prop:no-s2`) and `thm:n11-main` remain open in Lean and are
recorded in `results/formalization-status.md`.
-/

namespace Zpd
namespace PaperAffineRankN11

/-- Lemma `lem:lower`: explicit 40-dimensional affine subspace of `V_{K_nf}`
with constant `3×3` minor `-1` and rank ≥ 3. -/
theorem paper_lem_lower (K : Type*) [Field K] :
    (ZpdAffineRank.N11.lowerFlat K : Set (ZpdAffineRank.N11.Mat7 K)) ⊆
        (ZpdAffineRank.N11.VNF K : Set (ZpdAffineRank.N11.Mat7 K)) ∧
      Module.finrank K (ZpdAffineRank.N11.lowerFlat K).direction = 40 ∧
      ZpdAffineRank.AvoidsRankLe2 (ZpdAffineRank.N11.lowerFlat K) ∧
      (∀ M ∈ ZpdAffineRank.N11.lowerFlat K,
        (M.submatrix ZpdAffineRank.N11.lowerRow
          ZpdAffineRank.N11.lowerCol).det = -1) :=
  ZpdAffineRank.N11.lem_lower

/-- Lemma `lem:affine-fibre` in the N11 setting. -/
theorem paper_lem_affine_fibre {K : Type*} [Field K] {c : ℕ}
    (V : Submodule K (ZpdAffineRank.N11.Mat7 K))
    (π : V →ₗ[K] (Fin c → K)) (hπ : Function.Surjective π)
    (b : Fin c → K) :
    ({v : V | π v = b} ∩ {v : V | v.1.rank ≤ 2} = ∅) ↔
      b ≠ 0 ∧ ¬ ∃ x : V, x.1.rank ≤ 2 ∧ π x = b :=
  ZpdAffineRank.N11.lem_affine_fibre V π hπ b

/-- Lemma `lem:s3`: the `s=3` slice case contains a point of rank ≤ 2. -/
theorem paper_lem_s3 {K : Type*} [Field K]
    (π : ZpdAffineRank.N11.VNF K →ₗ[K] (Fin 3 → K)) (b : Fin 3 → K)
    (hs : Module.finrank K
      (LinearMap.range (π.comp (ZpdAffineRank.N11.borderUtoVNF K))) = 3) :
    ∃ M : ZpdAffineRank.N11.VNF K, π M = b ∧ M.1.rank ≤ 2 :=
  ZpdAffineRank.N11.lem_s3 π b hs

end PaperAffineRankN11
end Zpd
