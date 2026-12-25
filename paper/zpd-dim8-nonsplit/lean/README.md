# Lean formalization of zpd-dim8-nonsplit

The paper is formalized in full in the Lean library under `lean/Research/Zpd/`: 48 modules cover the base layer, all 15 theorem, proposition and corollary items and the supporting lemmas of v2. The current OMM status is 15 of the 15 theorem, proposition and corollary items proved, 0 partial and 0 missing.

Proved items:

- `thm:idempotent-zpd`, `thm:finite-idempotent`, `thm:quotient-zpd`, `thm:product-2zpd`, `thm:wedderburn-artin` and `thm:radical-nilpotent` as `PaperDim8.paper_thm_*` in `PaperDim8NonSplit.lean`.
- `thm:simple-separable`: `Zpd.CentralSimpleZPD.matrix_isTwoSidedZPDAlgebra_iff_center_isSeparable` for `M_n(D)` with a noncommutative division algebra and `Zpd.SplitSimple.matrix_isTwoSidedZPDAlgebra_iff_isSeparable` for split `M_n(K)`.
- `thm:wedderburn-malcev`: `Zpd.Dim8Blocks.exists_section_of_algHom` and the related lifting lemmas in `Dim8SplitLift.lean` and `Dim8WedderburnMalcev.lean`.
- `prop:simple` as `PaperDim8.paper_prop_simple`, with `paper_prop_simple_pure_inseparable_not_twoSided` and `paper_prop_simple_pure_inseparable_defect_two`: for a quadratic extension `L/F`, `M_2(L)` is zpd and 2-zpd iff `L/F` is separable, and the purely inseparable case has exact defect two.
- `prop:blocks`: `Zpd.PaperDim8.paper_prop_blocks` in `PaperDim8NonSplit.lean`, from `Zpd.Dim8BlocksClassification.prop_blocks_forward` in `Dim8BlocksClass.lean`, `block_models_seven_twoSided` and `block_models_d8_defect`; the eight Table 3.1 classes are covered by `Dim8BlocksEven.lean`, `Dim8SplitExtension.lean`, `Dim8BlockRelabel.lean`, `Dim8T1Zpd.lean`, `Dim8BlockModelsExtra.lean`, `Dim8LoopSupport.lean`, `Dim8BlocksSemisimple.lean`, `Dim8T3Class.lean`, `Dim8TriMixed.lean`, `Dim8TriMixedOp.lean`, `Dim8T2FieldField.lean` and `Dim8T2Wrappers.lean`, together with the earlier block modules `Dim8BlocksForward.lean`, `Dim8BlocksMain.lean`, `Dim8BlockInvariants.lean`, `Dim8BlocksHigh.lean` and `Dim8MainProof.lean`.
- `thm:main-census`: `Zpd.PaperDim8.paper_thm_main_census` in `PaperDim8NonSplit.lean` (via `Zpd.Dim8MainProof.mainCensusForward_proof`), including the `M_2(F) x F^t` block branch.
- `cor:counts`: `Zpd.PaperDim8.paper_cor_counts` (`#FailureClass F = 1 + lift NFAll F`, via `Zpd.Dim8MainProof.counts_proof`) and the line-space count.
- `cor:examples`: the finite, algebraically closed, `Q`, `R`, `F_2(t)`, `F_2((u))` and `F_2((u,v))` values, including `NFAll (RatFunc (RatFunc (ZMod 2))) = aleph_0`.
- `thm:d8` as `PaperDim8.paper_thm_d8` and `Dim8Defects.thm_d8_data`: exact `rank T = 14`, `dim ker T = 50`, `dim W_0 = 49`, `delta = 1` for `D_8` over every field.
- `thm:qd` as `PaperDim8.paper_thm_qd` and `Dim8QD.thm_qd_data`: exact `rank T = 14`, `dim ker T = 50`, `dim W_0 = 48`, `delta = 2` for `Q_D` over a purely inseparable quadratic extension in characteristic two.

Notes: the fifth table row is formalized through the explicit row-vector model `TriM2OpExt F` supported by `Dim8TriMixedOp.lean` and `Dim8T2Wrappers.lean` (the formal transpose `AlgEquiv` to `TriM2Op F` is not formalized); pairwise non-isomorphism of the eight concrete models (a proof-text sentence) is not formalized; the Lean hypothesis `hfactor` in `paper_prop_blocks` is the Section-3 reduced form of "`S` contains a factor `M_2(F)`". The paper's statements and numbers are unchanged.

The OMM reproduction command is `bash results/scripts/lean_dim8_repro.sh`. It exits 0: the token scan is clean on 45 modules, the targeted `lake build` completes 217 jobs, and the axiom audit covers 1514 declarations (1500 with axioms, 14 without), all axiom sets inside `{propext, Classical.choice, Quot.sound}` and no `sorryAx`. The public mirror copies the 48 modules from the OMM project; `Dim8MainProof.lean` carries an added module docstring. The full declaration map is in `ledger/projects/zpd-dim8-nonsplit/formalization-debt.md`. The exact checkers are published under `checks/zpd-dim8-nonsplit/`.
