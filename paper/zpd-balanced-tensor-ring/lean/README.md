# Lean formalization of zpd-balanced-tensor-ring

Every result of the paper is formalized in the Lean library under `lean/Research/Zpd/`:

- `BalancedTensorRing.lean` (namespace `Zpd.BalancedTensorRing`, items (1)–(13)) and `BalancedTensorRingCensus.lean` (namespace `Zpd.BalancedTensorRing.FiniteCensus`, item (14)) formalize v1 and contain 601 explicit declarations.
- The twelve v3 modules `BalancedTensorAbstract.lean`, `BalancedTensorAux.lean`, `BalancedTensorDecomp.lean`, `BalancedTensorPrimary.lean`, `BalancedTensorReduced.lean`, `BalancedTensorCriterion.lean`, `BalancedTensorCounterexamples.lean`, `BalancedTensorTpqr.lean`, `BalancedTensorGpk.lean`, `BalancedTensorInstantiate.lean`, `BalancedTensorTsrc.lean` and `BalancedTensorCommutator.lean` prove the 17 v3 items (10 theorem, proposition and corollary items plus 7 supporting lemmas) and contain 530 explicit declarations.

All 22 theorem, proposition and corollary items of the paper are proved. The modules build with Lean 4.37.0 and Mathlib v4.37.0 with no `sorry`, and every axiom set lies inside `{propext, Classical.choice, Quot.sound}` with no `sorryAx`. The v3 reproduction command in the OMM project is `bash results/scripts/p64_repro.sh`; the local build of the twelve v3 modules exits 0. The detailed declaration map is in `ledger/projects/zpd-balanced-tensor-ring/formalization-debt.md`. The independent Python 3 standard-library checkers for the finite census, the tensor-commutator statements and the reduced $p$-primary torsion families are published under `checks/zpd-balanced-tensor-ring/`.
