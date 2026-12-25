# Lean formalization of zpd-fzpd-m2

The paper is formalized in part in the Lean library under `lean/Research/Zpd/`: 23 modules cover the statement ledger, the proved items and supporting lemmas of v3. The current OMM status is 5 of the 36 numbered theorem, proposition and corollary items proved, 31 are statement only, and 0 are partial.

Proved items:

- `thm:char2-family`: `Zpd.PaperFzpdM2.paper_thm_char2_family`, proved in `FzpdM2Char2.lean` as `Zpd.FZPDM2.char2_family_not_fzpd`.
- `thm:lie-plane`: `Zpd.FZPDM2.LiePlane.paper_thm_lie_plane` in `FzpdM2LiePlane.lean`. The three boundary points are certified by the triangular 61-zero bit certificates `triCheck10_true`, `triCheck01_true` and `triCheck11_true` in `FzpdM2LieBoundary.lean`, and the negative family uses `FzpdM2SwarmWitness.lean`.
- `cor:lie-count`: `Zpd.FZPDM2.LiePlane.paper_cor_lie_count` in `FzpdM2LiePlane.lean`, through `lieParamsEquiv` and `card_params` (the number of negative projective points is `q - 2`).
- `cor:deg4-rf4`: `Zpd.PaperFzpdM2.paper_cor_deg4_rf4` in `PaperFzpdM2.lean`.
- `thm:deg4-squarefree`: `Zpd.FzpdM2.Squarefree4.paper_thm_deg4_squarefree` in `FzpdM2Deg4Squarefree.lean`.

Supporting lemmas proved: `lem:rank-criterion` as `paper_lem_rank_criterion` and `paper_lem_rank_criterion_dual` in `PaperFzpdM2.lean`; `lem:image-rank` as `Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank` in `FzpdM2Deg3.lean`; `lem:monotonicity` as `paper_lem_monotonicity` in `PaperFzpdM2.lean`; the base-change and descent layer in `FzpdBaseChange.lean`; the trace-zero rank helper in `FzpdM2LiePlane.lean`; and the P89 batch: `lem:symmetry` (corrected) as `Zpd.FzpdM2.paper_lem_symmetry : Statement_symmetry_fixed` (`FzpdM2Support.lean`), `lem:deg4-trace-equiv` (`paper_lem_deg4_trace_equiv`), `lem:deg4-scalar` (`paper_lem_deg4_scalar`), the general `Statement_deg4_rf4` wrapper (`paper_lem_deg4_rf4`), `lem:v0-criterion` (`statement_v0_criterion_proof` with the `w4decode`/`w4Equiv`/`evalMap_coeffP4` bridge), `lem:trace-identity` (`Zpd.FZPDM2.M8.paper_lem_trace_identity` in `FzpdM2TraceIdentity.lean`), `lem:orth-triple` (`Zpd.FZPDM2.M8.paper_lem_orth_triple` with the 416-orthogonal-triple certificate relations in `FzpdM2OrthSetup.lean`, `FzpdM2OrthTriple.lean`, `FzpdM2OrthRel.lean`, `FzpdM2OrthMain.lean`), the `G_3`-orbit invariance lemmas in `FzpdM2G3Invariance.lean` and the degree-four Boolean certificate framework in `FzpdM2Cert4.lean`.

Statement ledger:

- `FzpdM2Statements.lean` defines the statement ledger for 35 numbered items and is kept byte-identical to its original bytes so the cached dependents stay valid. `FzpdM2StatementsFixes.lean` adds the missing `cor:char2-invariant` statement and corrects the Lean encoding of the orbit actions (`G_3 = S_3 × C_2`, `G_4 = S_4 × C_2`), the projective orbit counts (excluding the zero class, with the paper's numbers 129 and 691 unchanged), the symmetry action and the diagonal-slice word order: the literal `Statement_diagonal_slices` fails for 56 of 63 nonzero forms over `F₂` because the ledger paired `S i` with `Zpd.w i` while `alpha` and `Kspace` use the paper lexicographic order; `Statement_diagonal_slices_fixed` uses `Zpd.w (lexInv3 i)` and passes all 63. The paper's statements and numbers are unchanged; the defects were in the Lean statement ledger.
- `FzpdM2SwarmBridge.lean`, `FzpdM2SwarmSymmetry.lean`, `FzpdM2SwarmLedgerBugs.lean`, `FzpdM2Cert.lean`, `FzpdM2Computation.lean` and `FzpdBaseChange.lean` hold the supporting layers: the bit certificate interface, the computational tooling, the permutation and symmetry actions, and the base-change model.

The OMM reproduction command is `bash results/scripts/fzpd_m2_repro.sh`. It exits 0: the token scan is clean on 13 modules, the scoped `lake build` exits 0 (50 jobs), and `results/scripts/fzpd_m2_axioms.out` prints 186 audited declarations (184 with axioms, 2 without) with every axiom set inside `{propext, Classical.choice, Quot.sound}` and no `sorryAx`.

The public mirror copies the 23 modules byte-for-byte from the OMM project. The OMM build uses Lean `leanprover/lean4:v4.37.0` and Mathlib v4.37.0. The remaining 31 numbered items and the supporting lemmas not listed above are recorded in `ledger/projects/zpd-fzpd-m2/formalization-debt.md`. The finite certificates of the paper stay published under `checks/zpd-fzpd-m2/` in the mirror repository.
