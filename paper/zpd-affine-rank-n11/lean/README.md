# Lean formalization of zpd-affine-rank-n11

The paper is formalized in part in the Lean library under `lean/Research/Zpd/`: 34 `AffineRankN11*` modules and the wrapper `PaperAffineRankN11.lean` cover the base layer, the proved items and the partial items of v1. The current OMM status is 1 of the 5 theorem, proposition and corollary items proved, 3 partial and 1 missing.

Proved item:

- `prop:no-s2`: `ZpdAffineRank.N11.prop_no_s2_proved : prop_no_s2` (`AffineRankN11NoS2Unconditional.lean`), wrapper `Zpd.PaperAffineRankN11.paper_prop_no_s2`. Its finite input `lem_exceptions` is proved unconditionally as `lem_exceptions_proved` (`AffineRankN11ExceptionsBridge.lean`), using pure-Init certificates for the 385 rank-one rows, the 19 exceptional pairs and the 28/31-dimensional spans, plus seven slice certificates for the pair-space cover.

Partial and missing items:

- `cor:no-s0` and `prop:no-s1` are partial: both follow from `prop:no-cover` (`prop_no_cover_implies_cor_no_s0`, `paper_prop_no_s1_of_cover`).
- `thm:n11-main` is partial: `paper_thm_n11_main_of_cover : prop_no_cover → thm_n11_main` is conditional only on `prop:no-cover`.
- `prop:no-cover` is the sole missing item; structural parts `twoPlaneSet_ncard_eq_651`, `kill_count_sum_ge_651_of_cover_unconditional` and `exists_kappa_ge_163_of_cover_unconditional` are proved in `AffineRankN11CoverCombinatorics.lean`.

The OMM reproduction `bash results/scripts/n11_repro.sh` exits 0: the token scan is clean on 34 modules, the targeted `lake build` completes 72 jobs, and `results/scripts/n11_axioms.out` audits 1001 declarations (880 with axioms, 121 without), with every axiom set inside `{propext, Classical.choice, Quot.sound}` and no `sorryAx`. The public mirror copies the 34 data modules and the wrapper from the OMM project; `AffineRankN11FinCoverA.lean`, `AffineRankN11FinCoverB.lean`, `AffineRankN11FinData.lean`, `AffineRankN11FinExcCheck.lean`, `AffineRankN11FinExtraCheck.lean`, `AffineRankN11FinGoodOne.lean` and `AffineRankN11FinGoodTwo.lean` carry an added module docstring. The statement audit records the corrected `AffinePlaneCorners`, the `s=1` quotient map `F_2^3 → F_2^2`, the structure table `p_3^2 = p_5` and the internal `S1RankTwoAvoid` lemma. The full declaration map is in `ledger/projects/zpd-affine-rank-n11/formalization-debt.md`.
