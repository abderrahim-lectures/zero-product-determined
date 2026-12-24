# Lean formalization of zpd-nonunital-matrix

Every numbered result of the paper is formalized in the research repository in these modules:

- `lean/Research/Zpd/NonunitalBase.lean`, `NonunitalPart2.lean` through `NonunitalPart7.lean` and `NonunitalPapers.lean` (namespace `ZpdPapers`): the $R_n$ filtration, the matrix-tensor equivalences, the rank criterion, the failure certificate, the counterexample algebra, the dimension and tensor-rank corollaries, and the ideal-closure statements.
- `lean/Research/Zpd/PaperNonunitalMatrix.lean` (namespace `Zpd.PaperNonunitalMatrix`): the paper wrapper with one declaration for each numbered theorem, proposition, corollary and lemma, including `paper_prop_tensor`, `paper_cor_217_a`, `paper_cor_217_b`, `paper_thm_gt38`, `paper_thm_rank_criterion`, `paper_cor_failure_certificate`, `paper_lem_rank`, `paper_thm_counterexample`, `paper_cor_dimension`, `paper_cor_tensor_rank`, `paper_cor_balanced_not_zpd` and `paper_cor_ideal_closure`.

The modules import `Research.Zpd.Foundation` and build with Lean 4.37.0 and Mathlib v4.37.0 (`lake build Research.Zpd.NonunitalPapers Research.Zpd.PaperNonunitalMatrix`, exit 0). There is no `sorry`, no new axiom, no `unsafe` and no `native_decide`. All 236 explicit declarations are audited with `#print axioms`; every axiom set lies inside `{propext, Classical.choice, Quot.sound}` and `sorryAx` does not occur.

The local copy opens `Research.Zpd` in place of the OMM project's `Zpd`, because the research library's `Foundation.lean` declares namespace `Research.Zpd`. The declaration names are unchanged.

The detailed declaration map is in `ledger/projects/zpd-nonunital-matrix/formalization-debt.md`.

The exact standalone checker `checks/zpd-nonunital-matrix/Check.lean` in the public mirror is an archive outside this Lean library. It checks the finite counterexample at $n = 2$ over $\mathbb F_2$ with Lean 4.36.0.
