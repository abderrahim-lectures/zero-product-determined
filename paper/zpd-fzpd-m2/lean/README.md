# Lean formalization of zpd-fzpd-m2

The public library has 229 modules for paper v3. They prove 21 of the 36 numbered theorem, proposition and corollary items. Two items have conditional reductions. One item is partial, and 12 remain statement only.

Proved items:

- `thm:char2-family`: `Zpd.PaperFzpdM2.paper_thm_char2_family`.
- `cor:deg4-rf4`: `Zpd.PaperFzpdM2.paper_cor_deg4_rf4`.
- `thm:lie-plane`: `Zpd.FZPDM2.LiePlane.paper_thm_lie_plane`.
- `cor:lie-count`: `Zpd.FZPDM2.LiePlane.paper_cor_lie_count`.
- `thm:deg4-squarefree`: `Zpd.FzpdM2.Squarefree4.paper_thm_deg4_squarefree`.
- `prop:f2-extend`, corrected form: `Zpd.FZPDM2.ExtensionCert.paper_prop_f2_extend`.
- `thm:squarefree`: `Zpd.FzpdM2.paper_thm_squarefree`.
- `prop:core-not-enough`: `Zpd.FzpdM2.paper_prop_core_not_enough`.
- `prop:orbit-deg3`, corrected form: `Zpd.FzpdM2.paper_prop_orbit_deg3`.
- `thm:f2-deg3`, corrected form: `Zpd.FZPDM2.F2CensusM10.paper_f2_deg3_fixed`.
- `prop:s4plus`: `Zpd.FzpdM2.S4plusM4.paper_prop_s4plus`.
- `thm:zero-trace-pair`: `Zpd.FzpdM2.ZeroTrace.paper_thm_zero_trace_pair`.
- `prop:orbit-deg4`, corrected form: `Zpd.FzpdM2.paper_prop_orbit_deg4`.
- `thm:theoremB`: `Zpd.FzpdM2.TheoremB.paper_theoremB`.
- `cor:theoremB-consequence`: `Zpd.FzpdM2.TheoremB.paper_theoremB_consequence`.
- `prop:trace-zero-odd`: `Zpd.FZPDM2.TraceZeroOdd.paper_prop_trace_zero_odd`.
- `cor:positive-odd`: `Zpd.FzpdM2.PositiveOdd.paper_cor_positive_odd`.
- `thm:deg4-regular-zero`: `Zpd.FzpdM2.RegularZero.paper_deg4_regular_zero`.
- `prop:examples-f4`: `Zpd.FzpdM2.ExamplesF4.paper_prop_examples_f4`.
- `cor:char2-invariant` (P112): `Zpd.FzpdM2.Char2Invariant.paper_char2_invariant` (21 `FzpdM2Char2Inv*` modules, 194 audited declarations).
- `prop:char2-all` (P112): `Zpd.FzpdM2.Char2All.paper_prop_char2_all` (2 `FzpdM2Char2All*` modules, 78 audited declarations).

The corrected `prop:orbit-deg4` gives 981225500 projective classes over `F_3` and 488696076899 over `F_4`. The word-space supporting lemma is `Zpd.FzpdM2.WordSpace.paper_word_space`. It supports Theorem B and its consequence.

`thm:f4-lift` has its injectivity conjunct proved as `Zpd.FzpdM2.F4Lift.paper_thm_f4_lift_distinct`. The exact count 432 remains open. `thm:f2-deg4` has its total orbit count 178216 proved, while the negative count 467 remains open. `thm:v0-f3` has total count 129 proved, while the negative count 13 remains open. `prop:examples-f3` has its `fC` clause proved as `Zpd.FzpdM2.ExamplesF3.FC.example_fC`, while `fs3`, `fs6` and `fdense` remain open. The conditional items are `thm:core-reduction` and `cor:f2-trace-extension`.

`FzpdM2StatementsFixes.lean` corrects the orbit actions, zero-class handling, symmetry action and diagonal-slice word order. The literal old `Statement_f2_deg3` is disproved in `FzpdM2Deg3F2Counterexample.lean`. The paper's statements, numbers and version are unchanged.

The OMM reproduction command is `bash results/scripts/fzpd_m2_repro.sh`. It exits 0. It scans 212 modules and builds 464 jobs. Its audit covers 4621 lines and 4581 declarations. Every axiom set lies inside `{propext, Classical.choice, Quot.sound}`, with no `sorryAx`.

The loop downloaded all 158 modules added after P97. A local source scan found no forbidden proof placeholders. The downloaded audit parsed to 4309 declarations with the same axiom bound. Forty-eight new files are byte-identical to OMM. One hundred eight new files have only an added module docstring. Two new modules also replace four bare terminal `simp` lines with `simp only`. Including the earlier `FzpdM2CoreWitness.lean`, 109 public files have comment-only additions.

The finite certificates of the paper are under `checks/zpd-fzpd-m2/`. The remaining declaration gaps are recorded in `ledger/projects/zpd-fzpd-m2/formalization-debt.md`.
