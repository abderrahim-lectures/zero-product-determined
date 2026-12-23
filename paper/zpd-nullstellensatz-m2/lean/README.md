# Lean formalization of zpd-nullstellensatz-m2

The degree-three theorem and the vanishing of PI_{2,3} are formalized in `lean/Research/Zpd/MultilinearNullstellensatz.lean` (namespace `Research.Zpd`) in the research repository. The file builds with Lean 4.36.0 and Mathlib v4.36.0 (`lake build Research.Zpd.MultilinearNullstellensatz`, exit 0, no `sorry`, standard axioms).

The main declarations are `P3_nullstellensatz`, `P3_nullstellensatz_ZP3` and `PI23_eq_bot`; the degree-four witness is `f4_zero_iff_g4_zero`. The remaining results and their gaps are recorded in `ledger/projects/zpd-nullstellensatz-m2/formalization-debt.md`.

The exact certificates and the standalone checker are published in the mirror repository under `checks/zpd-nullstellensatz-m2/`. The checker uses Python 3 and SymPy; it is an archive outside the Lean library.
