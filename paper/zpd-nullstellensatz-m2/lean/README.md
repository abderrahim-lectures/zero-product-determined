# Lean formalization of zpd-nullstellensatz-m2

No per-paper Lean declaration exists yet. The programme foundation is `lean/Research/Zpd/Foundation.lean` in the research repository; it defines the multilinear setup, `IsZPD` and the tensor criterion used by the programme.

The formalization debt of this paper is recorded in `ledger/projects/zpd-nullstellensatz-m2/formalization-debt.md`.

The exact certificates and the standalone checker are published in the mirror repository under `checks/zpd-nullstellensatz-m2/`. The checker uses Python 3 and SymPy; it is an archive outside the Lean library.
