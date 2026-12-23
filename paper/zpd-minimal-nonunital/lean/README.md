# Lean formalization of zpd-minimal-nonunital

No per-paper Lean declaration exists yet. The programme foundation is `lean/Research/Zpd/Foundation.lean` in the research repository; it defines `IsZPD` and the tensor criterion used by the programme.

The formalization debt of this paper is recorded in `ledger/projects/zpd-minimal-nonunital/formalization-debt.md`.

The exact certificates and the standalone checker are published in the mirror repository under `checks/zpd-minimal-nonunital/`. The checker uses Python 3 and gcc; it is an archive outside the Lean library.
