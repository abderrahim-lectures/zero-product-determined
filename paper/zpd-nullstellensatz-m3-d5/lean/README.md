# Lean formalization of zpd-nullstellensatz-m3-d5

<!-- Search skipped: elicit (no Elicit MCP tool is connected in this session) -->
Every result of this paper is formalized in `lean/Research/Zpd/MultilinearNullstellensatzDeg5.lean` (namespace `Research.Zpd`, 42 declarations) in the research repository. The file imports only elementary Mathlib matrix and permutation modules, builds with Lean 4.36.0 and Mathlib v4.36.0 (`lake build Research.Zpd.MultilinearNullstellensatzDeg5`, exit 0, no `sorry`), and its axiom audit lies inside `{propext, Classical.choice, Quot.sound}`.

Its main declarations are `T5`, `T5_chain_iff`, `evalP5_T5`, `evalP5_relabel_T5`, `support_inclusion_P5`, `support_inclusion_ZP5`, `PI35_eq_bot`, `support_zero_rigidity` and `support_one_rigidity`.

The formalization debt of this paper is recorded in `ledger/projects/zpd-nullstellensatz-m3-d5/formalization-debt.md`. The exact checker is published in the mirror repository under `checks/zpd-nullstellensatz-m3-d5/`; it uses Python 3 with the standard library only.
