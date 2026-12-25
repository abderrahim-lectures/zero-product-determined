# Lean formalization of zpd-dim8-nonsplit

The paper is formalized in part in the Lean library under `lean/Research/Zpd/`: 32 modules cover the base layer, the proved items, the partial block classification and the counting results of v2. The current OMM status is 14 of the 15 theorem, proposition and corollary items proved, 1 partial (`prop:blocks`) and 0 missing.

Proved items:

- `thm:idempotent-zpd`, `thm:finite-idempotent`, `thm:quotient-zpd`, `thm:product-2zpd`, `thm:wedderburn-artin` and `thm:radical-nilpotent` as `PaperDim8.paper_thm_*` in `PaperDim8NonSplit.lean`.
- `thm:simple-separable`: `Zpd.CentralSimpleZPD.matrix_isTwoSidedZPDAlgebra_iff_center_isSeparable` for `M_n(D)` with a noncommutative division algebra and `Zpd.SplitSimple.matrix_isTwoSidedZPDAlgebra_iff_isSeparable` for split `M_n(K)`.
- `thm:wedderburn-malcev`: `Zpd.Dim8Blocks.exists_section_of_algHom` and the related lifting lemmas in `Dim8SplitLift.lean` and `Dim8WedderburnMalcev.lean`.
- `prop:simple` as `PaperDim8.paper_prop_simple`, with `paper_prop_simple_pure_inseparable_not_twoSided` and `paper_prop_simple_pure_inseparable_defect_two`: for a quadratic extension `L/F`, `M_2(L)` is zpd and 2-zpd iff `L/F` is separable, and the purely inseparable case has exact defect two.
- `thm:main-census`: `Zpd.PaperDim8.paper_thm_main_census` in `PaperDim8NonSplit.lean` (via `Zpd.Dim8MainProof.mainCensusForward_proof`), including the `M_2(F) x F^t` block branch.
- `cor:counts`: `Zpd.PaperDim8.paper_cor_counts` (`#FailureClass F = 1 + lift NFAll F`, via `Zpd.Dim8MainProof.counts_proof`) and the line-space count.
- `cor:examples`: the finite, algebraically closed, `Q`, `R`, `F_2(t)`, `F_2((u))` and `F_2((u,v))` values, including `NFAll (RatFunc (RatFunc (ZMod 2))) = aleph_0`.
- `thm:d8` as `PaperDim8.paper_thm_d8` and `Dim8Defects.thm_d8_data`: exact `rank T = 14`, `dim ker T = 50`, `dim W_0 = 49`, `delta = 1` for `D_8` over every field.
- `thm:qd` as `PaperDim8.paper_thm_qd` and `Dim8QD.thm_qd_data`: exact `rank T = 14`, `dim ker T = 50`, `dim W_0 = 48`, `delta = 2` for `Q_D` over a purely inseparable quadratic extension in characteristic two.

Partial item:

- `prop:blocks`: the explicit table rows for the seven non-`D_8` models, the `t=0` uniqueness `A = D_8`, the Peirce support and corner bounds are proved; the full forward eight-class classification and exact model isomorphisms for all `t` cases are not yet assembled.

The final sync adds `Dim8BlocksForward.lean`, `Dim8BlocksMain.lean`, `Dim8BlockInvariants.lean`, `Dim8BlocksHigh.lean`, `Dim8MainProof.lean`, `Dim8AzumayaSeparable.lean`, `Dim8CensusCounting.lean`, `Dim8CentralSimpleZPD.lean`, `Dim8DerivationExtension.lean`, `Dim8FactorReduction.lean`, `Dim8SeparabilityIdempotent.lean`, `Dim8SeparableTower.lean` and `Dim8WedderburnMalcev.lean`, and updates `Dim8CountingLaurent.lean` and `PaperDim8NonSplit.lean`.

The OMM reproduction command is `bash results/scripts/lean_dim8_repro.sh`. It exits 0: the token scan is clean on 32 modules, the targeted `lake build` completes 191 jobs, and the axiom audit covers 1175 declarations (1161 with axioms, 14 without), all axiom sets inside `{propext, Classical.choice, Quot.sound}` and no `sorryAx`. The public mirror copies the 32 modules from the OMM project; `Dim8MainProof.lean` carries an added module docstring. The full declaration map is in `ledger/projects/zpd-dim8-nonsplit/formalization-debt.md`. The exact checkers are published under `checks/zpd-dim8-nonsplit/`.
