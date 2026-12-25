# Lean formalization of zpd-affine-rank-dim7

The paper is fully formalized in the Lean library under `lean/Research/Zpd/`: 99 modules (`Dim7*`, `Nil*`, `R4*` and the wrapper `PaperAffineRankDim7.lean`) prove all 8 numbered theorem, proposition and corollary items of v2 over every field. No numbered item is left without a declaration.

Proved items:

- `thm:nonnilpotent`: coordinate `ZpdDim7CorrectedAssembly.thm_nonnilpotent_disjunction`, `nonNilpotent_classification` (`Dim7NonnilR6Unconditional.lean`) and generic `ZpdGenNonnilR6Corrected.nonNilpotent_classification_gen`, `nonNilpotent_classification_ofBasis_unconditional` (`Dim7GenNonnilR6Unconditional.lean`); wrapper `PaperAffineRankDim7.paper_thm_nonnilpotent`. The raw arbitrary-idempotent `dim C = 6 → IsIso A R6` statement is refuted by `Dim7R6Counterexample.lean`; the delivered route uses the radical-lift nilpotent-corner branch.
- `thm:nilpotent`: `ZpdDim7Classification.thm_nilpotent` (`Dim7Classification.lean`), `ZpdNilFromA.exists_isNilModel_of_nilpotent` (`Dim7NilFromA.lean`), `ZpdDim7NilPure.pure_tensor_of_ann_dims` (`Dim7NilPure.lean`), `ZpdNilForm.isIso_disjunction_of_isNilModel_pure` (`Dim7NilFormTransport.lean`); generic `ZpdDim7ClassificationGen.thm_nilpotent` (`Dim7NilGen.lean`) and `Dim7NilGenOfBasis.thm_nilpotent_ofBasis`; wrapper `paper_thm_nilpotent`.
- `thm:kernels`: coordinate `PaperAffineRankDim7.paper_thm_kernels`, `ZpdDim7CorrectedAssembly.thm_kernels`, `ZpdDim7KernelNF.thm_kernels_table_of_iso`; generic `ZpdGenNonnilR6Corrected.thm_kernelsGen_unconditional`, `thm_kernels_intrinsic_unconditional`, `thm_main_kernels_intrinsic_unconditional`.
- `thm:typeA`: `ZpdDim7Exact.thm_typeA`; wrapper `paper_thm_typeA`.
- `thm:typeB`: `ZpdDim7Exact.thm_typeB`; wrapper `paper_thm_typeB`.
- `thm:typeC`: `ZpdDim7Exact.thm_typeC`; wrapper `paper_thm_typeC`.
- `thm:main`: coordinate `ZpdDim7ModelMain.mAlg_models`, `ZpdDim7CorrectedAssembly.thm_main`; generic `ZpdGenNonnilR6Corrected.thm_mainGen_unconditional`, `thm_mainGen_ofBasis_unconditional`, `thm_main_intrinsic_unconditional`; wrapper `paper_thm_main`.
- `prop:independence`: `ZpdDim7Independence.prop_independence`; wrapper `paper_prop_independence`.

The formalization uses the natural-table `Zpd.Dim7.Alg7 K` encoding and the `K`-valued `Zpd.Dim7.Alg7Gen K` layer with `Dim7OfBasis.ofBasis` for arbitrary based seven-dimensional nonunital associative algebras. `Dim7Exact.lean` keeps the corrected invariant `AvoidsV` and `mA`; the legacy `ZpdPaper.m` omitted the condition that the base point lies in `V_𝒦`.

The OMM reproduction `bash results/scripts/dim7_repro.sh` exits 0: the token scan is clean on 99 modules, the targeted build exits 0 (210 jobs), and `results/scripts/dim7_axioms.out` reports `AXIOM AUDIT OK: 3497 declarations audited (3488 with axioms, 9 without); all axiom sets within [propext, Classical.choice, Quot.sound]; no sorryAx`. The public mirror copies the 99 modules from the OMM project; `Dim7ModelInvariantsR.lean`, `Dim7NilBridge.lean`, `Dim7NilFormTransport.lean`, `Dim7NilGen.lean`, `NilBridgeGen.lean` and `NilFormGen.lean` carry an added module docstring. The full declaration map is in `ledger/projects/zpd-affine-rank-dim7/formalization-debt.md`.
