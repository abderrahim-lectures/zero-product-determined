# Lean formalization of zpd-dim8-nonsplit

The paper is formalized in part in the Lean library under `lean/Research/Zpd/`: 22 modules cover the base layer, the proved items, the partial classification and the counting results of v2. The current OMM status is 9 of the 15 theorem, proposition and corollary items proved, 6 partial and 0 missing.

Proved items:

- `thm:idempotent-zpd`, `thm:finite-idempotent`, `thm:quotient-zpd`, `thm:product-2zpd`, `thm:wedderburn-artin` and `thm:radical-nilpotent` as `PaperDim8.paper_thm_*` in `PaperDim8NonSplit.lean`.
- `prop:simple` as `PaperDim8.paper_prop_simple`, with `paper_prop_simple_pure_inseparable_not_twoSided` and `paper_prop_simple_pure_inseparable_defect_two`: for a quadratic extension `L/F`, `M₂(L)` is zpd and 2-zpd iff `L/F` is separable, and the purely inseparable case has exact defect two (`dim W₀ = 48`, `δ = 2`).
- `thm:d8` as `PaperDim8.paper_thm_d8` and `Dim8Defects.thm_d8_data`: exact `rank T = 14`, `dim ker T = 50`, `dim W₀ = 49`, `δ = 1` for `D₈` over every field.
- `thm:qd` as `PaperDim8.paper_thm_qd` and `Dim8QD.thm_qd_data`: exact `rank T = 14`, `dim ker T = 50`, `dim W₀ = 48`, `δ = 2` for `Q_D` over a purely inseparable quadratic extension in characteristic two.

Partial items: `thm:simple-separable` (`Zpd.SplitSimple.matrix_isTwoSidedZPDAlgebra_iff_isSeparable`, split `M_n(K)` case), `thm:wedderburn-malcev` (`Zpd.Dim8Blocks.exists_section_of_algHom`, split quotient lifting), `prop:blocks` (loop and mixed-pair lemmas, split semisimple 2-zpd, split lifting and `D₈` data), `thm:main-census` (simple branch forward and exceptional-family criteria), `cor:counts` (`N_F` = number of lines in `F/F²` and zero/positive criteria) and `cor:examples` (values for finite and algebraically closed fields, `ℚ`, `ℝ`, `F₂(t)`, `F₂((u))` and `F₂((u,v))`; the count for `F₂(u,v)` remains open).

The fifteen new modules in this sync are `Dim8Transport.lean`, `Dim8DerivObstruction.lean`, `Dim8Local.lean`, `Dim8Loop.lean`, `Dim8Matrix2.lean`, `Dim8Duality.lean`, `Dim8SimpleSeparable.lean`, `Dim8SplitSimple.lean`, `Dim8Mixed.lean`, `Dim8SplitLift.lean`, `Dim8Hochschild.lean`, `Dim8CensusExistence.lean`, `Dim8SimpleCase.lean`, `Dim8Counting.lean` and `Dim8CountingLaurent.lean`.

The OMM reproduction command is `bash results/scripts/lean_dim8_repro.sh`. It exits 0: the token scan is clean on 19 modules, the targeted `lake build` completes 80 jobs, and the axiom audit covers 860 declarations (857 with axioms, 3 without), all axiom sets inside `{propext, Classical.choice, Quot.sound}` and no `sorryAx`. The public mirror copies the 22 modules from the OMM project. The full declaration map is in `ledger/projects/zpd-dim8-nonsplit/formalization-debt.md`. The exact checkers are published under `checks/zpd-dim8-nonsplit/`.
