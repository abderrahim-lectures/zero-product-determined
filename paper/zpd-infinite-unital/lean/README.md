# Lean formalization of zpd-infinite-unital

The paper is formalized in `lean/Research/Zpd/PaperInfiniteUnital.lean` (paper wrapper, namespace `Zpd.PaperInfiniteUnital`) and the core module `lean/Research/Zpd/InfiniteUnital.lean` (namespace `Zpd.InfiniteUnital`, with subnamespace `ZpdRF` for `R_F`). The modules build with `lake build Research.Zpd.PaperInfiniteUnital` at Lean 4.37.0 and Mathlib v4.37.0 (exit 0, no `sorry`).

The OMM report `p55-lean-infinite-unital` audits 193 explicit declarations with `#print axioms`; every axiom set lies inside `[propext, Classical.choice, Quot.sound]`, and `sorryAx` does not occur. The token scan is clean on the two modules. The single reproduction command in the OMM project is `bash results/scripts/p55_repro.sh`.

All seven theorem, lemma and corollary items are proved in full: `lem:a01-cutoff`, `lem:a01-annihilator`, `lem:a01-unitization`, `lem:a01-idempotents`, `thm:a01-main`, `cor:a01-not-generated` and `cor:a01-infinite-dim`. The paper wrapper names one declaration for each item in `Zpd.PaperInfiniteUnital`. The formalization works over any field with `[RCLike F]`, which includes `ℝ` and `ℂ`. The exact status is recorded in `ledger/projects/zpd-infinite-unital/formalization-debt.md`.

The local copy uses `open Research.Zpd` in place of the OMM project's `open Zpd`, because the research library's `Foundation.lean` declares namespace `Research.Zpd`. The declaration names are unchanged.

The exact certificates and the standalone checker are published in the mirror repository under `checks/zpd-infinite-unital/`. The checker uses Python 3 with the standard library only; it is an archive outside the Lean library.
