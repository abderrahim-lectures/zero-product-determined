import Research.Zpd.AffineRankN11
import Research.Zpd.AffineRankN11Corners
import Research.Zpd.AffineRankN11NoS1
import Research.Zpd.AffineRankN11Assembly

/-!
# Paper wrapper: `zpd-affine-rank-n11.tex`

Partial formalization of "Affine Rank Avoidance for the Nilpotent `(1,1)`
Algebra `N_{11}`".  `AffineRankN11` proves the kernel normal-form description
(`lem:kernel`), the 40-dimensional lower bound with constant minor `-1`
(`lem:lower`), the affine-fibre criterion and the `s=3` case (`lem:s3`).
The upper-bound chain is formalized as unconditional reductions between
explicitly named statements:

* `paper_prop_no_cover_implies_cor_no_s0` (`prop:no-cover → cor:no-s0`);
* `paper_prop_no_s1_of_inputs` (`cor:no-s0` + the finite `s = 1` inputs
  `lem:s1-rank-one`, `S1CodimBound`, `S1RankTwoAvoid` → `prop:no-s1`);
* `paper_thm_n11_main_of_upper` (`cor:no-s0`, `prop:no-s1`, `prop:no-s2`
  → `thm:n11-main`);
* `paper_thm_n11_main_of_inputs`, combining the three implications.

The finite computational statements (`prop:no-cover`, `lem:s1-rank-one`,
`S1CodimBound`, `S1RankTwoAvoid`, `prop:no-s2`) are not proved here; no
`sorry` or new axiom is used.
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


/-- `prop:no-cover` implies `cor:no-s0` (unconditional Lean proof). -/
theorem paper_prop_no_cover_implies_cor_no_s0 :
    ZpdAffineRank.N11.prop_no_cover → ZpdAffineRank.N11.cor_no_s0 :=
  ZpdAffineRank.N11.prop_no_cover_implies_cor_no_s0

/-- `cor:no-s0` plus the three explicit `s = 1` inputs implies
`prop:no-s1`. -/
theorem paper_prop_no_s1_of_inputs
    (h0 : ZpdAffineRank.N11.cor_no_s0)
    (hro : ZpdAffineRank.N11.lem_s1_rank_one)
    (hcod : ZpdAffineRank.N11.S1CodimBound)
    (hrt : ZpdAffineRank.N11.S1RankTwoAvoid) :
    ZpdAffineRank.N11.prop_no_s1 :=
  ZpdAffineRank.N11.prop_no_s1_of_inputs h0 hro hcod hrt

/-- `cor:no-s0`, `prop:no-s1` and `prop:no-s2` imply `thm:n11-main`. -/
theorem paper_thm_n11_main_of_upper
    (h0 : ZpdAffineRank.N11.cor_no_s0)
    (h1 : ZpdAffineRank.N11.prop_no_s1)
    (h2 : ZpdAffineRank.N11.prop_no_s2) :
    ZpdAffineRank.N11.thm_n11_main :=
  ZpdAffineRank.N11.thm_n11_main_of_upper h0 h1 h2

/-- Combined conditional form of the paper's main theorem from the explicit
finite statements. -/
theorem paper_thm_n11_main_of_inputs
    (hcover : ZpdAffineRank.N11.prop_no_cover)
    (hro : ZpdAffineRank.N11.lem_s1_rank_one)
    (hcod : ZpdAffineRank.N11.S1CodimBound)
    (hrt : ZpdAffineRank.N11.S1RankTwoAvoid)
    (hs2 : ZpdAffineRank.N11.prop_no_s2) :
    ZpdAffineRank.N11.thm_n11_main :=
  ZpdAffineRank.N11.thm_n11_main_of_upper
    (ZpdAffineRank.N11.prop_no_cover_implies_cor_no_s0 hcover)
    (ZpdAffineRank.N11.prop_no_s1_of_inputs
      (ZpdAffineRank.N11.prop_no_cover_implies_cor_no_s0 hcover) hro hcod hrt)
    hs2

end PaperAffineRankN11
end Zpd

