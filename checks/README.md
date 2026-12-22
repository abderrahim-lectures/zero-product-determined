# Checks

This folder holds the exact certificates and standalone verifiers for the programme papers. Each checker lives in `checks/<slug>/` with a `README.md` that lists its dependencies and one reproduction command.

- `zpd-char2-nonunital/` — multiplication tables, zero-product tensor spans, kernel ranks and idempotent identities for the paper *Zero Jordan Product Determined Algebras in Characteristic Two and Outside the Unital Class* (v1). Dependencies: Lean 4.36.0 only. Reproduction from the directory: `lean Check.lean`.
- `zpd-lie-h2/` — bracket table, cocycle and coboundary data for the paper *Zero Product Determined Lie Algebras and Vanishing Second Cohomology* (v1). Dependencies: Lean 4.36.0 only. Reproduction from the directory: `lean Check.lean`.
