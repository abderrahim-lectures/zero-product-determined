# Lean formalization of zpd-fzpd-m2

The public library has 570 files for paper v3: the 299 modules covered through P120 and the 271 files added by P124 (the wrapper `FzpdM2ExamplesF3Complete.lean`, the support-count module `FzpdM2SupportF3Counts.lean`, and the `FzpdM2ExamplesF3Stack/` directory of 242 active modules plus 27 superseded data tables). They prove 28 of the 36 numbered theorem, proposition and corollary items. One item has a conditional reduction, 5 are partial, and 2 remain statement only.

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
- `prop:trace-zero-char2` (P120): `Zpd.FzpdM2.TraceZeroChar2.paper_prop_trace_zero_char2` (four `TraceZeroChar2*` modules, 57 declarations).
- `prop:char3-all` (P120): `Zpd.FzpdM2.Char3Cert.paper_prop_char3_all` (63 characteristic-three modules); re-exported as `Zpd.FzpdM2.Final.paper_prop_char3_all`.
- `thm:uniform-deg3`, corrected form (P120): `Zpd.FzpdM2.Final.paper_thm_uniform_deg3`.
- `thm:core-reduction` (P120): `Zpd.FzpdM2.Final.paper_thm_core_reduction`.
- `cor:deg4-regular-zero-positive` (P120): `Zpd.FzpdM2.Final.paper_cor_deg4_regular_zero_positive`.
- `thm:small-fields-deg3` (P120): `Zpd.FzpdM2.Final.paper_thm_small_fields_deg3`.
- `prop:examples-f3` (P124): `Zpd.FzpdM2.ExamplesF3.paper_prop_examples_f3_canonical`.

The corrected `prop:orbit-deg4` gives 981225500 projective classes over `F_3` and 488696076899 over `F_4`. The word-space supporting lemma is `Zpd.FzpdM2.WordSpace.paper_word_space`. It supports Theorem B and its consequence.

`thm:f4-lift` has its injectivity conjunct proved as `Zpd.FzpdM2.F4Lift.paper_thm_f4_lift_distinct`. The exact count 432 remains open. `thm:f2-deg4` has its total orbit count 178216 proved, while the negative count 467 remains open. `thm:v0-f3` has total count 129 proved, while the negative count 13 remains open. `thm:support3-f3` has total count 8672 proved (negative count 24 open) and `thm:support4-f3` has total count 85008 proved (negative count 6 open), both in `FzpdM2SupportF3Counts.lean`. `prop:examples-f3` is proved as `Zpd.FzpdM2.ExamplesF3.paper_prop_examples_f3_canonical`. The conditional item is `cor:f2-trace-extension`. The statement-only items are `thm:v0-f4` and `thm:f2-trace-zero`.

`FzpdM2StatementsFixes.lean` corrects the orbit actions, zero-class handling, symmetry action and diagonal-slice word order. The literal old `Statement_f2_deg3` is disproved in `FzpdM2Deg3F2Counterexample.lean`. The paper's statements, numbers and version are unchanged.

The OMM reproduction command is `bash results/scripts/fzpd_m2_repro.sh`. It exits 0. The P120 final audit has 5479 `#print axioms` commands and 5541 lines (5348 with axioms, 131 without). Every axiom set lies inside `{propext, Classical.choice, Quot.sound}`, with no `sorryAx`.

The loop downloaded all 158 modules added after P97. A local source scan found no forbidden proof placeholders. The downloaded audit parsed to 4309 declarations with the same axiom bound. Forty-eight new files are byte-identical to OMM. One hundred eight new files have only an added module docstring. Two new modules also replace four bare terminal `simp` lines with `simp only`. Including the earlier `FzpdM2CoreWitness.lean`, 109 public files have comment-only additions.

The finite certificates of the paper are under `checks/zpd-fzpd-m2/`. The remaining declaration gaps are recorded in `ledger/projects/zpd-fzpd-m2/formalization-debt.md`.

P120 `chat-67ebc49f46` adds 70 canonical modules (`TraceZeroChar2Certificates.lean`, `TraceZeroChar2Reduction.lean`, `TraceZeroChar2Assembly.lean`, `TraceZeroChar2SliceFinal.lean`, `FzpdM2SmallFieldsReduction.lean`, `FzpdM2FinalAssembly.lean`, `FzpdM2RemainingFinal.lean` and 63 characteristic-three modules `FzpdM2Char3*` and `FzpdM2F3*`): 894 declarations (898 new audit entries with four anonymous `CPoly` instances: 719 with axiom set exactly `{propext, Classical.choice, Quot.sound}`, 157 with `{propext}`, 6 with `{propext, Classical.choice}`, 16 axiom-free; no `sorryAx`), token scan clean on 282 modules and strict P120 scan clean on 70, scoped canonical builds exit 0, and final audit 5479 `#print axioms` commands and 5541 lines (5348 with axioms, 131 without). `Zpd.FzpdM2.TraceZeroChar2.paper_prop_trace_zero_char2` proves `prop:trace-zero-char2`; `Zpd.FzpdM2.Char3Cert.paper_prop_char3_all` and `Zpd.FzpdM2.Final.paper_prop_char3_all` prove `prop:char3-all`; `Zpd.FzpdM2.Final.paper_thm_uniform_deg3`, `paper_thm_core_reduction`, `paper_cor_deg4_regular_zero_positive` and `paper_thm_small_fields_deg3` close the degree-three assemblies. At that point the paper stood at 27 of 36 items with 1 conditional, 4 partial and 4 statement-only items (P124 raises it to the count in the header). Five bare closing `norm_num` lines in three modules were replaced locally by explicit steps (`rfl`, `ring` and a `Nat.succ_ne_succ` term); the public modules carry those fixes.

P124 `chat-d8d2a76c6e` adds 271 files for `zpd-fzpd-m2` v3: the wrapper `FzpdM2ExamplesF3Complete.lean` (3599 stack declarations plus the wrapper declaration `paper_prop_examples_f3_canonical`), the support-count module `FzpdM2SupportF3Counts.lean` (31 declarations), and the `FzpdM2ExamplesF3Stack/` directory (242 active modules plus 27 superseded `M11FS*Factor?Tables*.lean` data tables that are not imported or built). Every axiom set lies inside `{propext, Classical.choice, Quot.sound}` and no `sorryAx` occurs; the final audit has 9110 `#print axioms` commands and 9180 lines (8905 with axioms, 205 without; 8010 exact standard, 820 `{propext}`, 59 `{propext, Classical.choice}`, 16 `{propext, Quot.sound}`), and the 3600 P124 entries split into 3088 exact standard, 434 `{propext}`, 4 `{propext, Quot.sound}` and 74 axiom-free. The strict token scan is clean on 275 modules, scoped canonical builds exit 0, and `bash results/scripts/fzpd_m2_repro.sh` exits 0. Four P120 modules received the bare-`norm_num` repairs. `prop:examples-f3` is proved; `thm:support3-f3` and `thm:support4-f3` prove their total counts `8672` and `85008` while the negative counts 24 and 6 remain open. The paper's statements, numbers and version are unchanged.
