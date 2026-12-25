import Research.Zpd.AffineRankA4Lower
import Research.Zpd.AffineRankA4
import Research.Zpd.AffineRankA3
import Research.Zpd.AffineRankA4Fibre
import Research.Zpd.AffineRankA4TwoSpace
import Research.Zpd.AffineRankK3Data
import Research.Zpd.Dim7Paper
import Research.Zpd.AffineRankA4Defs
import Research.Zpd.AffineRankA4Statements
import Research.Zpd.AffineRankA4Reductions
import Research.Zpd.AffineRankA4Determinants
import Research.Zpd.AffineRankA4Integrate
import Research.Zpd.AffineRankA4NoS2
import Research.Zpd.AffineRankA4Bound
import Research.Zpd.AffineRankA4Slice
import Research.Zpd.AffineRankA4NoS1
import Research.Zpd.AffineRankA4Main

/-!
# Paper wrapper: `zpd-affine-rank-a4.tex`

Partial formalization of "Affine Rank Avoidance for the Model Algebras `A_3`
and `A_4`".  Proved unconditionally over arbitrary fields: the 40-dimensional
lower flats (`lem:lower`), the rank-one bases of `K_3` and `K_4` including the
coordinate determinants `-1` and `1` (`lem:rank-one-bases`), the outside-line
bounds (`lem:outside-line`), the general rank-one fibre lemma
(`lem:rank-one-fibre`), the rank-one two-space lemma
(`lem:rank-one-two-space`), the affine-fibre criterion (`lem:affine-fibre`),
and the `A_3` kernel dimension 23.  The faithful statement ledger and the
proved conditional reductions live in `AffineRankA4Statements.lean`,
`AffineRankA4Reductions.lean` and `AffineRankA4Integrate.lean`.

Proposition `prop:no-s2` is proved in `AffineRankA4NoS2.lean` and exposed as
`paper_prop_no_s2`.  The remaining upper-bound/obstruction chain
(`thm:affine-rank-bound`, `thm:pair-dichotomy`, `lem:slice-reduction`,
`thm:no-s1`, `thm:a4-s0`, `lem:upper-41`, `cor:upper-41`, `thm:main-a4`)
still has open Lean gaps, recorded in `results/formalization-status.md`.
-/

namespace Zpd
namespace PaperAffineRankA4

/-- Lemma `lem:affine-fibre`: general affine-fibre criterion for a fibre of
a surjective linear map avoiding a set `X` containing zero. -/
theorem paper_lem_affine_fibre {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (X : Set V) (h0 : (0 : V) ∈ X) (π : V →ₗ[K] W) (b : W) :
    ({v : V | π v = b} ∩ X = ∅) ↔ b ≠ 0 ∧ b ∉ π '' X :=
  ZpdPaper.affine_fibre_criterion X h0 π b

/-- Lemma `lem:rank-one-bases` for `K_3` (spanning part). -/
theorem paper_lem_rank_one_bases_K3 {K : Type*} [Field K] :
    (∀ k : Fin 23, ZpdAffineA3.K3Data.K3Basis (K := K) k ∈
        ZpdAffineA3.kerK3 ∧
      Matrix.rank (ZpdAffineA3.K3Data.K3Basis (K := K) k) = 1) ∧
    Submodule.span K (Set.range (ZpdAffineA3.K3Data.K3Basis (K := K))) =
      ZpdAffineA3.kerK3 :=
  ZpdAffineA3.K3Data.rank_one_bases_K3

/-- Lemma `lem:outside-line` for `K_3`. -/
theorem paper_lem_outside_line_K3 {K : Type*} [Field K]
    (v0 : Fin 4 → K) (hv0 : v0 ≠ 0) :
    22 ≤ Module.finrank K
      (ZpdAffineA3.K3Data.outsideSpanK3 (K := K) v0) :=
  ZpdAffineA3.K3Data.outside_line_K3 v0 hv0

/-- Lemma `lem:rank-one-two-space`: a two-dimensional space
`U ≤ M_{4×2}(K)` meeting every line space `P_u` is a common left factor. -/
theorem paper_lem_rank_one_two_space {K : Type*} [Field K]
    (U : Submodule K (Zpd.A4Paper.Mat42 K))
    (hdim : Module.finrank K U = 2)
    (hhit : ∀ u : Fin 2 → K, u ≠ 0 →
      ∃ a : Fin 4 → K, a ≠ 0 ∧
        ZpdAffineRankA4.outer a u ∈ U) :
    ∃ a0 : Fin 4 → K, a0 ≠ 0 ∧ ∀ M : Zpd.A4Paper.Mat42 K,
      M ∈ U ↔ ∃ u : Fin 2 → K, M = ZpdAffineRankA4.outer a0 u :=
  Zpd.A4Paper.rank_one_two_space U hdim hhit

/-- Lemma `lem:rank-one-fibre`: the two independent linear forms map the
rank-one matrices of `M_{7×m}(K)` onto `K²`. -/
theorem paper_lem_rank_one_fibre {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (l1 l2 : Matrix (Fin 7) (Fin m) K →ₗ[K] K)
    (hind : ∀ a b : K, a • l1 + b • l2 = 0 → a = 0 ∧ b = 0)
    (c1 c2 : K) :
    ∃ B : Matrix (Fin 7) (Fin m) K,
      Matrix.rank B = 1 ∧ l1 B = c1 ∧ l2 B = c2 :=
  Zpd.A4Paper.rank_one_fibre hm l1 l2 hind c1 c2

/-- Lemma `lem:lower` (combined `K_3` and `K_4` forms). -/
theorem paper_lem_lower (K : Type*) [Field K] :
    Zpd.A4Lower.HasAvoidingFlat K (Zpd.A4Lower.VK3 K) 40 ∧
      Zpd.A4Lower.HasAvoidingFlat K (Zpd.A4Lower.VK4 (K := K)) 40 :=
  Zpd.A4Lower.lem_lower K

/-- Lemma `lem:lower` for `K_4`. -/
theorem paper_lem_lower_K4 (K : Type*) [Field K] :
    Zpd.A4Lower.HasAvoidingFlat K (Zpd.A4Lower.VK4 (K := K)) 40 :=
  Zpd.A4Lower.lem_lower_K4 K

/-- Lemma `lem:lower` for `K_3`. -/
theorem paper_lem_lower_K3 (K : Type*) [Field K] :
    Zpd.A4Lower.HasAvoidingFlat K (Zpd.A4Lower.VK3 K) 40 :=
  Zpd.A4Lower.lem_lower_K3 K

/-- Lower bounds `40 ≤ m(K_4)` and `40 ≤ m(K_3)`. -/
theorem paper_m_ge_40_K4 (K : Type*) [Field K] :
    Zpd.A4Lower.MGE K (Zpd.A4Lower.VK4 (K := K)) 40 :=
  Zpd.A4Lower.m_ge_40_K4 K

theorem paper_m_ge_40_K3 (K : Type*) [Field K] :
    Zpd.A4Lower.MGE K (Zpd.A4Lower.VK3 K) 40 :=
  Zpd.A4Lower.m_ge_40_K3 K

/-- Lemma `lem:rank-one-bases` for `K_4`. -/
theorem paper_lem_rank_one_bases_K4 {K : Type*} [Field K] :
    (∀ k : Fin 16, ZpdAffineRankA4.K4Basis (K := K) k ∈
        ZpdAffineRankA4.K4 ∧
      Matrix.rank (ZpdAffineRankA4.K4Basis (K := K) k) = 1) ∧
    Submodule.span K (Set.range (ZpdAffineRankA4.K4Basis (K := K))) =
      ZpdAffineRankA4.K4 :=
  ZpdAffineRankA4.rank_one_bases_K4

/-- Lemma `lem:outside-line` for `K_4`. -/
theorem paper_lem_outside_line_K4 {K : Type*} [Field K]
    (v0 : Fin 3 → K) (hv0 : v0 ≠ 0) :
    15 ≤ Module.finrank K
      (ZpdAffineRankA4.outsideSpanK4 (K := K) v0) :=
  ZpdAffineRankA4.outside_line_K4 v0 hv0

/-- The `A_3` lower bound and kernel dimension from `AffineRankA3`. -/
theorem paper_lem_lower_a3 {K : Type*} [Field K] :
    40 ≤ ZpdAffineA3.mValue (K := K) (ZpdAffineA3.kerA3 (K := K)) :=
  ZpdAffineA3.lem_lower_a3

theorem paper_finrank_kerK3 (K : Type*) [Field K] :
    Module.finrank K (ZpdAffineA3.kerK3 (K := K)) = 23 :=
  ZpdAffineA3.finrank_kerK3

/-- Lemma `lem:rank-one-bases`, full statement (both bases and the
coordinate determinants `-1` and `1`). -/
theorem paper_lem_rank_one_bases_full {K : Type*} [Field K] :
    _root_.ZpdPaperAudit.Statement_lem_rank_one_bases (K := K) :=
  _root_.ZpdPaperAudit.paper_lem_rank_one_bases

/-- Lemma `lem:rank-one-fibre` in the faithful statement ledger. -/
theorem paper_lem_rank_one_fibre_full {K : Type*} [Field K] :
    _root_.ZpdPaperAudit.Statement_lem_rank_one_fibre (K := K) :=
  _root_.ZpdPaperAudit.paper_lem_rank_one_fibre

/-- Lemma `lem:rank-one-two-space` in the faithful statement ledger. -/
theorem paper_lem_rank_one_two_space_full {K : Type*} [Field K] :
    _root_.ZpdPaperAudit.Statement_lem_rank_one_two_space (K := K) :=
  _root_.ZpdPaperAudit.paper_lem_rank_one_two_space

/-- Lemma `lem:outside-line` for both `K_3` and `K_4`. -/
theorem paper_lem_outside_line_full {K : Type*} [Field K] :
    _root_.ZpdPaperAudit.Statement_lem_outside_line (K := K) :=
  _root_.ZpdPaperAudit.paper_lem_outside_line

/-- Lemma `lem:affine-fibre` in the faithful statement ledger. -/
theorem paper_lem_affine_fibre_full {K : Type*} [Field K] :
    _root_.ZpdPaperAudit.Statement_lem_affine_fibre (K := K) :=
  _root_.ZpdPaperAudit.paper_lem_affine_fibre

/-- Corollary `cor:upper-41` conditional on Lemma `lem:upper-41`. -/
theorem paper_cor_upper_41_of_lem_upper_41_full {K : Type*} [Field K]
    (h : _root_.ZpdPaperAudit.Statement_lem_upper_41 (K := K)) :
    _root_.ZpdPaperAudit.Statement_cor_upper_41 (K := K) :=
  _root_.ZpdPaperAudit.paper_cor_upper_41_of_lem_upper_41 h

/-- Proposition `prop:no-s2`: no codimension-three affine subspace of
`V_{K_i}` avoiding rank at most two has border image of dimension `s = 2`. -/
theorem paper_prop_no_s2 {K : Type*} [Field K] :
    _root_.ZpdPaperAudit.Statement_prop_no_s2 (K := K) :=
  Zpd.A4Paper.paper_prop_no_s2

 /-- Theorem `thm:affine-rank-bound` in the faithful statement ledger. -/
theorem paper_thm_affine_rank_bound_full {K : Type*} [Field K] :
    _root_.ZpdPaperAudit.Statement_thm_affine_rank_bound (K := K) :=
  _root_.ZpdPaperAudit.paper_thm_affine_rank_bound

/-- Lemma `lem:slice-reduction` in the faithful statement ledger. -/
theorem paper_lem_slice_reduction_full {K : Type*} [Field K] :
    _root_.ZpdPaperAudit.Statement_lem_slice_reduction (K := K) :=
  _root_.ZpdPaperAudit.paper_lem_slice_reduction

/-- Theorem `thm:no-s1` conditional on `thm:pair-dichotomy`. -/
theorem paper_thm_no_s1_of_pair_dichotomy_full {K : Type*} [Field K]
    (hpair : _root_.ZpdPaperAudit.Statement_pair_dichotomy (K := K)) :
    _root_.ZpdPaperAudit.Statement_thm_no_s1 (K := K) :=
  _root_.ZpdPaperAudit.paper_thm_no_s1_of_pair_dichotomy hpair

/-- `thm:main-a4` conditional on `thm:no-s1`, `thm:a4-s0`, `cor:upper-41`. -/
theorem paper_thm_main_a4_of {K : Type*} [Field K]
    (hno_s1 : _root_.ZpdPaperAudit.Statement_thm_no_s1 (K := K))
    (hs0 : _root_.ZpdPaperAudit.Statement_thm_a4_s0 (K := K))
    (hcor : _root_.ZpdPaperAudit.Statement_cor_upper_41 (K := K)) :
    _root_.ZpdPaperAudit.Statement_thm_main_a4 (K := K) :=
  _root_.ZpdPaperAudit.paper_thm_main_a4_of hno_s1 hs0 hcor

/-- The `𝔽₂` part of `thm:main-a4` conditional on `thm:no-s1` and the
`K_3` codimension-three statement over `𝔽₂`. -/
theorem paper_thm_main_a3_F2_of
    (hno_s1 : _root_.ZpdPaperAudit.Statement_thm_no_s1 (K := ZMod 2))
    (hs0 : _root_.ZpdPaperAudit.A3F2S0) :
    _root_.ZpdPaperAudit.Statement_thm_main_a3_F2 :=
  _root_.ZpdPaperAudit.paper_thm_main_a3_F2_of hno_s1 hs0

end PaperAffineRankA4
end Zpd
