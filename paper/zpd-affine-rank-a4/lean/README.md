# Lean formalization of zpd-affine-rank-a4

The paper is fully formalized in the Lean library under `lean/Research/Zpd/`: 27 modules, including `AffineRankA3.lean`, `AffineRankA4*.lean`, `AffineRankK3Data.lean` and the wrapper `PaperAffineRankA4.lean`, prove all 7 theorem, proposition and corollary items of v3 over every field.

Proved items:

- `thm:affine-rank-bound`: `ZpdPaperAudit.paper_thm_affine_rank_bound`, wrapper `paper_thm_affine_rank_bound_full`.
- `prop:no-s2`: `Zpd.A4Paper.paper_prop_no_s2`, wrapper `paper_prop_no_s2` (`AffineRankA4NoS2.lean`).
- `lem:slice-reduction`: `ZpdPaperAudit.paper_lem_slice_reduction`, wrapper `paper_lem_slice_reduction_full`.
- `thm:no-s1`: `ZpdPaperAudit.paper_thm_no_s1_of_pair_dichotomy`, wrapper `paper_thm_no_s1` (`AffineRankA4NoS1.lean`).
- `thm:a4-s0`: `ZpdA4S0.statement_thm_a4_s0_of_card` (`AffineRankA4K4S0.lean`), `ZpdPaperAudit.F2A4.statement_thm_a4_s0_F2` (`AffineRankA4A4F2.lean`), assembly `ZpdPaperAudit.paper_thm_a4_s0` (`AffineRankA4A4S0.lean`).
- `lem:upper-41` and `cor:upper-41`: `Upper41.Statement_lem_upper_41_proved` (`AffineRankA4Upper41.lean`) and `ZpdPaperAudit.paper_cor_upper_41_of_lem_upper_41`.
- `thm:main-a4` and the `F_2` clause `m(A_3)=40`: `paper_thm_main_a4`, `paper_thm_main_a3_F2`; the finite `K_3` certificate `A3F2S0` is kernel-checked by the streaming LRAT refutation `A3F2Cert.cert_refute` of `a3f2pruned.cnf`/`a3f2pruned.lrat` (`AffineRankA4A3F2Cert.lean`, `AffineRankA4A3F2.lean`).
- Supporting lemmas `lem:rank-one-plane`, `thm:pair-dichotomy` (both `K_3` and `K_4` halves), `lem:affine-fibre`, `lem:lower`, `lem:rank-one-fibre`, `lem:rank-one-bases`, `lem:outside-line` and `lem:rank-one-two-space` are proved.

The OMM reproduction `bash results/scripts/a4_repro.sh` exits 0: the token scan is clean on 15 modules, the targeted `lake build` completes 78 jobs, and `a4_axioms.out` audits 1087 declarations (1027 with axioms, 60 without), with every axiom set inside `{propext, Classical.choice, Quot.sound}` and no `sorryAx`; `A3F2Cert.cert_refute` depends only on `[propext]`. The public mirror copies the modules and the certificate files `a3f2pruned.cnf`/`a3f2pruned.lrat` from the OMM project; `AffineRankA4RankOnePlane.lean`, `AffineRankA4Upper41.lean` and `AffineRankA4A3F2Cert.lean` carry an added module docstring. The statement audit found no mismatch with the paper; a proof-wording issue in `prop:no-s2` (the paper says one-dimensional image where `s=2`) is recorded in `ledger/projects/zpd-affine-rank-a4/formalization-debt.md`, and the paper v3 stays unchanged.
