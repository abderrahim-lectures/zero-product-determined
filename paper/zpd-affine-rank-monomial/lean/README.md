# Lean formalization of zpd-affine-rank-monomial

The paper is formalized in the Lean library under `lean/Research/Zpd/`: 78 `AffineRankMonomial*.lean` modules and the paper wrapper `PaperAffineRankMonomial.lean` (namespace `ZpdAffineRank.Monomial`). All 18 labelled items have Lean proofs over the fields used by the paper: the lower flats, the upper bound 41, the three strata exclusions over `F₂`, and the exact value `m_K(A)` over every characteristic-two field. The border lemma is corrected: `AffineRankMonomialBorder.lean` proves the true first clause and the counterexample to the v1 affine-intersection clause, and `AffineRankMonomialNoBorder7.lean` proves the corrected `no_border_hit_F2`. `AffineRankMonomialGeneralField.lean` proves `exists_rank_le_two_hit`, `sliceConstOnZ_of_char2` and the characteristic-two form of `lem:codim2`.

The four certificate files `s0min.cnf`, `s0min.lrat`, `z_W_1.cnf` and `z_W_1.cnf.lrat` in `lean/Research/Zpd/` are used by `include_str` in the two LRAT modules and stay beside them.

The OMM reproduction `bash results/scripts/p65_repro.sh` reports `TOKEN SCAN OK: 79 modules; no forbidden tokens or bare closing tactics` and `AXIOM AUDIT OK: 2290 declarations audited (2125 with axioms, 165 without); all axiom sets within [propext, Classical.choice, Quot.sound]`. The two kernel-reduction modules `AffineRankMonomialS0BridgeExplicit.lean` and `AffineRankMonomialS0MaskLink.lean` need about 13 GB and 10 GB peak RAM; the script builds them one at a time.

Declaration map:
- `lem:kernel-model`: `paper_lem_kernel_model`;
- `lem:free-coords`: `paper_lem_free_coords`;
- `lem:lower-40`: `paper_lem_lower_40`;
- `lem:lower-41`: `paper_lem_lower_41`;
- `lem:rankone`: `paper_lem_rankone`;
- `lem:rankone-V`: `paper_lem_rankone_V`;
- `lem:codim2`: `paper_codim2_char2`, `sliceConstOnZ_of_char2`;
- `lem:cover11`: `paper_lem_cover11`;
- `thm:upper41`: `paper_upper41_char2_proved`;
- `lem:border` (corrected): `paper_lem_border_first_clause`, `no_border_hit_F2`;
- `lem:no-border-hit`: `paper_lem_no_border_hit`;
- `lem:s0-reduction`: `paper_lem_s0_reduction`;
- `prop:monomial-s0`: `paper_prop_s0`;
- `prop:monomial-s1`: `paper_prop_s1`;
- `lem:compression`: `paper_lem_compression`;
- `prop:monomial-s2`: `paper_prop_s2`;
- `thm:f2-upper`: `paper_f2_upper_proved`;
- `thm:monomial-main`: `paper_monomial_main_proved`, `paper_monomial_main_iso_proved`.

The full status is recorded in `ledger/projects/zpd-affine-rank-monomial/formalization-debt.md`. The public mirror copies the modules under `lean/Research/Zpd/`.
