# Lean formalization

This folder will hold the Lean 4 formalization of the programme results over Mathlib and TauCeti. The launch state is described on the site and in the research ledger at `ledger/projects/zero-product-determined/lean-coverage.md`.

The research repository already contains zpd foundation files under `lean/Research/Zpd/`:

- `Basic.lean`: `ZeroProductDetermined`, the zero-product tensor span, and `zeroProductDetermined_iff_injective`.
- `GeneratedByIdempotents.lean`: `IsGeneratedByIdempotents` and the one-dimensional base case.
- `CentralIdempotentDecomp.lean`, `AllCentralIdempotents.lean`: central-idempotent decomposition.
- `MatrixIdempotentGenerated.lean`: `matrix_isGeneratedByIdempotents`.
- `NonZeroProductDetermined.lean`: direct products and algebra-equivalence invariance.
- `DualNumbers.lean`: the dual numbers are not zpd.

These files have not yet been copied into this public repository or re-typechecked for the programme build.
