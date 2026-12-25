# Lean formalization of zpd-char2-nonunital

The paper is formalized in full in the OMM public Lean library in namespace `Zpd`: `lean/Research/Zpd/Foundation.lean` (supporting characteristic-two declarations; the research repository holds an earlier namespace `Research.Zpd` copy), `lean/Research/Zpd/PaperChar2.lean` (paper wrappers with namespaces `Zpd.PaperChar2`, `Zpd.PaperChar2.UnitizationModel` and `Zpd.ItemE`), and `lean/Research/Zpd/JiaXiaoDivisionTrace.lean` (unconditional Jia–Xiao Lemma 2.4, Theorem 1.2 and Corollary `cor:finite-dim`). All 14 theorem, proposition and corollary items are proved with no `sorry` and no new axiom.

The modules build with Lean 4.37.0, Mathlib v4.37.0 and TauCeti v4.37.0. The one-command reproduction in the OMM project is `bash results/scripts/p49_repro.sh`; it audits 477 declarations (456 with axioms and 21 without), and every axiom set lies inside `{propext, Classical.choice, Quot.sound}` with no `sorryAx`.

The declarations mapped to the paper items are:
- Lemma `lem:char2-jordan-lie`: `PaperChar2.paper_lem_char2_jordan_lie`;
- Theorem `thm:comm-char2`: `PaperChar2.paper_thm_comm_char2`;
- Corollary `cor:dual-char2`: `PaperChar2.paper_cor_dual_char2`;
- Theorem `thm:matrix-char2`: `PaperChar2.paper_thm_matrix_char2`;
- Theorem `thm:nonunital-2d`: `PaperChar2.paper_thm_nonunital_2d`;
- Proposition `prop:upper-row-idempotent`: `PaperChar2.paper_prop_upper_row_idempotent`;
- Proposition `prop:unitization`: `PaperChar2.paper_prop_unitization`;
- Theorem `thm:315`: `PaperChar2.paper_thm_315`;
- Theorem `thm:215`: `PaperChar2.paper_thm_215`;
- Theorem `thm:reduction`: `PaperChar2.paper_thm_reduction`;
- Corollary `cor:counterexample-reduction`: `PaperChar2.paper_cor_counterexample_reduction_i`–`_iv`;
- Theorem `thm:227`: `PaperChar2.paper_thm_227`;
- Theorem `thm:jx`: `PaperChar2.paper_thm_jx`, `JiaXiao.jiaXiao_unconditional`;
- Corollary `cor:finite-dim`: `PaperChar2.paper_cor_finite_dim`.

The full status is recorded in `ledger/projects/zpd-char2-nonunital/formalization-debt.md`. The public mirror copies the modules under `lean/Research/Zpd/`.
