import Research.Zpd.AffineRankN11
import Research.Zpd.AffineRankN11Corners
import Research.Zpd.AffineRankN11NoS1
import Research.Zpd.AffineRankN11Assembly
import Research.Zpd.AffineRankN11S2RankOne
import Research.Zpd.AffineRankN11RankTwoBorder
import Research.Zpd.AffineRankN11S1RankOne
import Research.Zpd.AffineRankN11S1Counterexample
import Research.Zpd.AffineRankN11S1RankTwo
import Research.Zpd.AffineRankN11S1Codim
import Research.Zpd.AffineRankN11KernelBridge
import Research.Zpd.AffineRankN11NoS2Unconditional
import Research.Zpd.AffineRankN11CoverProof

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
`prop:no-s1`.  This is the original conditional form using the false
unamended `S1RankTwoAvoid` (kept for compatibility); see
`paper_prop_no_s1_of_cor_no_s0` for the unconditional reduction. -/
theorem paper_prop_no_s1_of_inputs
    (h0 : ZpdAffineRank.N11.cor_no_s0)
    (hro : ZpdAffineRank.N11.lem_s1_rank_one)
    (hcod : ZpdAffineRank.N11.S1CodimBound)
    (hrt : ZpdAffineRank.N11.S1RankTwoAvoid) :
    ZpdAffineRank.N11.prop_no_s1 :=
  ZpdAffineRank.N11.prop_no_s1_of_inputs h0 hro hcod hrt

/-- Lemma `lem:s2-rank-one`: border rank ≤ 2 for a rank-one matrix is
equivalent to `b ∈ span u` or `c ∈ span v`. -/
theorem paper_lem_s2_rank_one : ZpdAffineRank.N11.lem_s2_rank_one :=
  ZpdAffineRank.N11.lem_s2_rank_one_proved

/-- Rank-two border cone characterization used in the `s = 1` and `s = 2`
reductions. -/
theorem paper_borderCompletion_rank_two_iff
    (A : ZpdAffineRank.N11.Mat6 ZpdAffineRank.N11.F2)
    (hA : A.rank = 2) (b c : Fin 6 → ZpdAffineRank.N11.F2)
    (d : ZpdAffineRank.N11.F2) :
    (ZpdAffineRank.N11.borderCompletion A b c d).rank ≤ 2 ↔
      ∃ x y : Fin 6 → ZpdAffineRank.N11.F2,
        A.mulVec x = b ∧ Matrix.vecMul y A = c ∧ d = dotProduct y b :=
  ZpdAffineRank.N11.borderCompletion_rank_two_iff A hA b c d

/-- Lemma `lem:s1-rank-one` of the paper, proved unconditionally. -/
theorem paper_lem_s1_rank_one : ZpdAffineRank.N11.lem_s1_rank_one :=
  ZpdAffineRank.N11.lem_s1_rank_one_proved

/-- The structural dimension bound `S1CodimBound` (`dim M_λ ≤ 26`). -/
theorem paper_s1_codim_bound : ZpdAffineRank.N11.S1CodimBound :=
  ZpdAffineRank.N11.s1_codim_bound

/-- The original `S1RankTwoAvoid` is false as formalized: it omitted both the
border quotient relation and `FiberAvoids π b`. -/
theorem paper_not_s1_rank_two_avoid :
    ¬ ZpdAffineRank.N11.S1RankTwoAvoid :=
  ZpdAffineRank.N11.not_S1RankTwoAvoid

/-- The corrected `s = 1` rank-two avoidance statement. -/
theorem paper_s1_rank_two_avoid_corrected :
    ZpdAffineRank.N11.S1RankTwoAvoidCorrected :=
  ZpdAffineRank.N11.S1RankTwoAvoidCorrected_proved

/-- `cor:no-s0` implies `prop:no-s1` unconditionally: all three `s = 1`
inputs are now proved in Lean. -/
theorem paper_prop_no_s1_of_cor_no_s0
    (h0 : ZpdAffineRank.N11.cor_no_s0) :
    ZpdAffineRank.N11.prop_no_s1 :=
  ZpdAffineRank.N11.prop_no_s1_of_inputs_corrected h0
    ZpdAffineRank.N11.lem_s1_rank_one_proved
    ZpdAffineRank.N11.s1_codim_bound
    ZpdAffineRank.N11.S1RankTwoAvoidCorrected_proved

/-- `prop:no-cover` implies `prop:no-s1` unconditionally. -/
theorem paper_prop_no_s1_of_cover
    (hcover : ZpdAffineRank.N11.prop_no_cover) :
    ZpdAffineRank.N11.prop_no_s1 :=
  paper_prop_no_s1_of_cor_no_s0
    (ZpdAffineRank.N11.prop_no_cover_implies_cor_no_s0 hcover)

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

/-- Lemma `lem:exceptions`, proved unconditionally from the finite F₂
exception certificate bridge. -/
theorem paper_lem_exceptions : ZpdAffineRank.N11.lem_exceptions :=
  ZpdAffineRank.N11.lem_exceptions_proved


/-- Proposition `prop:no-cover`, proved unconditionally from the kernel-checked
compact RUP certificate. -/
theorem paper_prop_no_cover : ZpdAffineRank.N11.prop_no_cover :=
  ZpdAffineRank.N11.prop_no_cover_proved

/-- Corollary `cor:no-s0`, now unconditional. -/
theorem paper_cor_no_s0 : ZpdAffineRank.N11.cor_no_s0 :=
  ZpdAffineRank.N11.prop_no_cover_implies_cor_no_s0 paper_prop_no_cover

/-- Proposition `prop:no-s1`, now unconditional. -/
theorem paper_prop_no_s1 : ZpdAffineRank.N11.prop_no_s1 :=
  paper_prop_no_s1_of_cover paper_prop_no_cover

/-- Proposition `prop:no-s2`, proved unconditionally. -/
theorem paper_prop_no_s2 : ZpdAffineRank.N11.prop_no_s2 :=
  ZpdAffineRank.N11.prop_no_s2_proved

/-- Main theorem `thm:n11-main`, now proved unconditionally. -/
theorem paper_thm_n11_main : ZpdAffineRank.N11.thm_n11_main :=
  ZpdAffineRank.N11.thm_n11_main_of_upper paper_cor_no_s0 paper_prop_no_s1 paper_prop_no_s2


/-- The main theorem `thm:n11-main` now depends only on `prop:no-cover`;
every other input (including `prop:no-s2`) is proved unconditionally. -/
theorem paper_thm_n11_main_of_cover
    (hcover : ZpdAffineRank.N11.prop_no_cover) :
    ZpdAffineRank.N11.thm_n11_main :=
  ZpdAffineRank.N11.thm_n11_main_of_upper
    (ZpdAffineRank.N11.prop_no_cover_implies_cor_no_s0 hcover)
    (paper_prop_no_s1_of_cover hcover)
    paper_prop_no_s2

/-- Combined conditional form of the paper's main theorem from the two
remaining explicit finite statements `prop:no-cover` and `prop:no-s2`; all
`lem:s1-rank-one`, `lem:s2-rank-one`, `S1CodimBound` and corrected
`S1RankTwoAvoid` inputs have been proved. -/
theorem paper_thm_n11_main_of_cover_and_s2
    (hcover : ZpdAffineRank.N11.prop_no_cover)
    (hs2 : ZpdAffineRank.N11.prop_no_s2) :
    ZpdAffineRank.N11.thm_n11_main :=
  ZpdAffineRank.N11.thm_n11_main_of_upper
    (ZpdAffineRank.N11.prop_no_cover_implies_cor_no_s0 hcover)
    (paper_prop_no_s1_of_cover hcover)
    hs2

/-- The corrected `N_11` table `p₃² = p₅` (the printed paper table has the
typo `p₃ p₄ = p₅`, which is nonassociative) has multiplication kernel equal
to `KOrig` up to the last row/column, and its `mValue` equals the normal-form
quantity `mF2N11`. -/
theorem paper_mValue_kernelFixed_eq_mF2N11 :
    ZpdAffineRank.mValue
        ((ZpdAffineRank.N11.n11StructFixed ZpdAffineRank.N11.F2).kerMuMat) =
      ZpdAffineRank.N11.mF2N11 :=
  ZpdAffineRank.N11.mValue_kernelFixed_eq_mF2N11

end PaperAffineRankN11
end Zpd

