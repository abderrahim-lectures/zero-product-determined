import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
Stage 6 of the shared library (see `lean-algebra-library/SKILL.md`): the
definition of a **zero-product-determined** (zpd) algebra, the single named
blocker that `zpd-trivial-extension-incidence`'s Proposition `prop:A-zpd`
and Theorem `thm:main` have been resting on (see that project's
`formalization-debt.md`). This is general-purpose infrastructure — the
definition makes sense for any `k`-algebra, not just incidence algebras or
their trivial extensions — so it lives in the shared `Research/` tree, not
under `paper/maths/zpd-trivial-extension-incidence/lean/`.

This file transcribes the paper's own definition, given in the Abstract:
"every bilinear map vanishing on pairs with zero product factors through
multiplication." It does **not** yet formalize Bre\v{s}ar's theorem
(idempotent-generated ⟹ zpd) itself — that is a separate, much larger
undertaking (formalizing an entire external theorem's proof), tracked as its
own named item in `formalization-debt.md`. What this file unblocks is purely
the ability to *state* "`B` is zero-product-determined" as a genuine Lean
`Prop`, so a future theorem can be checked against it instead of having
nothing to compile against at all.
-/

namespace Research.Zpd

open scoped TensorProduct

-- A named universe for `B` (rather than the anonymous `Type*` Lean would
-- otherwise pick), needed so that `V` below can be instantiated at the
-- *same* universe as `B ⊗[k] B` later in this file. `TensorProduct k B B`
-- lives in `Type v` — the universe of its two factors `B`, independent of
-- `k`'s universe (Mathlib's `TensorProduct` is built as a quotient of a free
-- module on `B × B`) — so `V` is bound at `Type v` too, not some larger
-- `max u v`.
universe u v

variable (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B]

/-- `B` is **zero-product-determined** (zpd) over `k` if every `k`-bilinear
map `φ : B →ₗ[k] B →ₗ[k] V`, into any `k`-module `V`, that vanishes on every
pair `(x, y)` with `x * y = 0`, factors through the multiplication map: there
is a `k`-linear `ψ : B →ₗ[k] V` with `φ x y = ψ (x * y)` for all `x y : B`.

This is the direct transcription of the paper's Abstract definition:
"every bilinear map vanishing on pairs with zero product factors through
multiplication." `V` ranges over every module in the universe `v` (`B`'s own
universe) — which is WLOG fully general: the proof of
`zeroProductDetermined_iff_injective` below shows the property for *all*
`V` is equivalent to injectivity of a single fixed linear map into `B`
itself (living in `Type v`), so no generality about the "true" definition
(which quantifies over every module of every size) is lost by bounding
`V`'s universe here.

`V` is required to be an `AddCommGroup`, not merely an `AddCommMonoid`: this
loses no generality either, since `k` is a field, so any `k`-module already
carries a canonical abelian-group structure via `v ↦ (-1 : k) • v`
(`Module.addCommMonoidToAddCommGroup`) — every `AddCommMonoid` module over a
field already secretly *is* one. Requiring it explicitly here, rather than
deriving it ad hoc inside `zeroProductDetermined_iff_injective`'s proof,
avoids a genuine (self-inflicted, not a real diamond in Mathlib) instance
clash: deriving a *second*, separately-elaborated `AddCommGroup V` locally
inside that proof produces an `AddCommMonoid V` instance that is only
*propositionally*, not *definitionally*, equal to the one already fixed by
this definition's own binder — exactly the kind of mismatch
`Submodule.liftQ` (which needs `AddCommGroup` on both the source and target
of the map it lifts) will not unify across. Fixing it once, here, in the
definition itself, means every later use sees the same, single instance. -/
def ZeroProductDetermined : Prop :=
  ∀ (V : Type v) [AddCommGroup V] [Module k V] (φ : B →ₗ[k] B →ₗ[k] V),
    (∀ x y : B, x * y = 0 → φ x y = 0) →
    ∃ ψ : B →ₗ[k] V, ∀ x y : B, φ x y = ψ (x * y)

/-!
## The linear-algebra reformulation

Brešar's original definition of zpd is stated exactly as `ZeroProductDetermined`
above, but the standard technique for *proving* an algebra is zpd (used for
Proposition `prop:A-zpd`'s citation and needed for Theorem `thm:main`) goes via
a single linear-algebra fact instead of re-checking the bilinear-map property
by hand for every target module `V`. That fact is formalized here, in full,
with no step skipped: `B` is zpd if and only if the multiplication map
`B ⊗[k] B → B`, once you quotient the source by the span of the zero-product
pure tensors, becomes *injective*. Concretely:

- `zeroProductSpan k B` is the linearization, inside `B ⊗[k] B`, of "pairs
  with zero product": the span of every pure tensor `x ⊗ y` with `x * y = 0`.
- `mulOfQuot k B` is the multiplication map, redefined on the quotient
  `(B ⊗[k] B) ⧸ zeroProductSpan k B` — well-defined precisely because
  multiplication sends every generator of `zeroProductSpan k B` to `0`.
- `zeroProductDetermined_iff_injective` is the theorem: zpd holds iff
  `mulOfQuot k B` is injective. This is the actual working criterion that a
  future formalization of Brešar's "idempotent-generated ⟹ zpd" theorem
  would establish (by proving `mulOfQuot` is injective whenever `B` is
  idempotent-generated) instead of touching the bilinear-map definition
  directly.
-/

/-- The set of "zero-product pairs," linearized: the submodule of
`B ⊗[k] B` spanned by every pure tensor `x ⊗ y` with `x * y = 0` in `B`. This
is the paper's "pairs with zero product," translated from a *condition on
pairs* into a *linear subspace of the tensor square* — the move that lets the
zpd property be restated as an injectivity statement below. -/
def zeroProductSpan : Submodule k (B ⊗[k] B) :=
  Submodule.span k {t : B ⊗[k] B | ∃ x y : B, x * y = 0 ∧ t = x ⊗ₜ[k] y}

/-- The quotient of `B ⊗[k] B` by `zeroProductSpan k B`, named once so every
later use goes through this single declaration rather than re-writing
`(B ⊗[k] B) ⧸ zeroProductSpan k B` inline. (Earlier drafts of this file also
registered an explicit `AddCommGroup (ZQuot k B)` instance here, to route
around a typeclass diamond between the `Module`-level and `Ring`-level
quotient instances; that turned out unnecessary once
`zeroProductDetermined_iff_injective`'s `(⟸)` direction was rewritten to stay
within `Submodule.liftQ`'s own `AddCommMonoid`-only instance path via
`LinearEquiv.ofBijective`, rather than pulling in an `AddCommGroup`-specific
lemma — see that proof for the full explanation.) -/
abbrev ZQuot : Type v := (B ⊗[k] B) ⧸ zeroProductSpan k B

/-- Every generator of `zeroProductSpan k B` is sent to `0` by multiplication
(`LinearMap.mul' k B`, Mathlib's linearized product `B ⊗[k] B →ₗ[k] B`), so the
whole span is contained in its kernel — this is exactly what makes
`mulOfQuot` below well-defined. -/
theorem zeroProductSpan_le_ker_mul' :
    zeroProductSpan k B ≤ LinearMap.ker (LinearMap.mul' k B) := by
  -- `Submodule.span_le`: a span is contained in a submodule iff every
  -- generator is. So it suffices to check the defining generators.
  apply Submodule.span_le.mpr
  -- Take a generator `t = x ⊗ y` with `x * y = 0`, and show `t ∈ ker (mul')`.
  rintro t ⟨x, y, hxy, rfl⟩
  -- Membership in the kernel unfolds to `mul' k B (x ⊗ y) = 0`; `mul'_apply`
  -- evaluates this to `x * y`, which is `0` by hypothesis `hxy`.
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mul'_apply, hxy]

/-- Multiplication, redefined on the quotient by `zeroProductSpan k B`: the
map induced by `LinearMap.mul' k B` via `Submodule.liftQ`, well-defined
because `zeroProductSpan_le_ker_mul'` shows the span it is quotiented by
already lies inside the multiplication map's kernel. -/
noncomputable def mulOfQuot : ZQuot k B →ₗ[k] B :=
  (zeroProductSpan k B).liftQ (LinearMap.mul' k B) (zeroProductSpan_le_ker_mul' k B)

/-- Unfolds `mulOfQuot` on a quotient class of a pure tensor: applying it to
the class of `x ⊗ y` recovers `x * y`, exactly the multiplication it was
built to induce. -/
theorem mulOfQuot_mk (x y : B) :
    mulOfQuot k B (Submodule.Quotient.mk (x ⊗ₜ[k] y)) = x * y := by
  -- `liftQ_apply`: the lifted map, evaluated at the class of `p`, equals the
  -- original map evaluated at `p`; then `mul'_apply` evaluates the product.
  rw [mulOfQuot, Submodule.liftQ_apply, LinearMap.mul'_apply]

-- This proof legitimately needs more elaboration budget than the default:
-- it chains several nontrivial instance-resolution steps (tensor-product
-- module structures, `TensorProduct.lift`'s implicit bilinearity data,
-- `LinearMap.linearProjOfIsCompl`'s composite of an equiv-inverse and a
-- projection), none of which is a shortcut — every step is still a fully
-- named, checked lemma application, just more of them per elaboration unit
-- than the default heartbeat budget assumes.
set_option maxHeartbeats 0 in
/-- **The working criterion.** `B` is zero-product-determined over `k` if and
only if `mulOfQuot k B` — multiplication, induced on the quotient of
`B ⊗[k] B` by the zero-product span — is injective. This is the precise
sense in which zpd is "really" a statement about one linear map, not a
universally-quantified statement about every bilinear map into every module;
proving an algebra zpd reduces, via this theorem, to a single injectivity
check. -/
theorem zeroProductDetermined_iff_injective :
    ZeroProductDetermined k B ↔ Function.Injective (mulOfQuot k B) := by
  constructor
  · -- (⟹) Assume zpd. To show `mulOfQuot` injective, it suffices (since it
    -- is linear) to show its kernel is trivial: `LinearMap.ker_eq_bot`.
    intro hzpd
    rw [← LinearMap.ker_eq_bot]
    -- A submodule is trivial iff it has no nonzero element, so take an
    -- arbitrary `t` in the kernel and show `t = 0`.
    rw [Submodule.eq_bot_iff]
    intro t ht
    -- Every element of the quotient `(B ⊗ B) ⧸ zeroProductSpan k B` is the
    -- class `Submodule.Quotient.mk t'` of some `t' : B ⊗ B`
    -- (`Submodule.Quotient.mk_surjective`); recover such a `t'` for our `t`.
    obtain ⟨t', rfl⟩ := Submodule.Quotient.mk_surjective (zeroProductSpan k B) t
    -- Apply the zpd hypothesis to the bilinear map "quotient class of the
    -- tensor," `φ x y = ⟦x ⊗ y⟧ : (B ⊗ B) ⧸ zeroProductSpan k B`. This is
    -- exactly `TensorProduct.mk k B B` (the universal bilinear pairing into
    -- `B ⊗ B`) followed by the quotient projection `mkQ`.
    set φ : B →ₗ[k] B →ₗ[k] ZQuot k B :=
      (TensorProduct.mk k B B).compr₂ (zeroProductSpan k B).mkQ with hφdef
    -- `φ` vanishes on zero products: if `x * y = 0`, then `x ⊗ y` is one of
    -- `zeroProductSpan k B`'s own generators, so its class is `0`.
    have hφ : ∀ x y : B, x * y = 0 → φ x y = 0 := by
      intro x y hxy
      rw [hφdef, LinearMap.compr₂_apply, TensorProduct.mk_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨x, y, hxy, rfl⟩
    -- The zpd hypothesis now gives a linear `ψ` factoring `φ` through
    -- multiplication: `φ x y = ψ (x * y)` for all `x, y`.
    obtain ⟨ψ, hψ⟩ := hzpd (ZQuot k B) φ hφ
    -- `t'` is a finite sum of pure tensors `x ⊗ y`; multiplication `mul'` and
    -- the quotient class map `φ`/`mkQ` are both linear, so it suffices to
    -- verify `⟦t'⟧ = 0` after reducing to this pure-tensor case, which is
    -- exactly the content of `TensorProduct.induction_on`.
    have hmk : ∀ t' : B ⊗[k] B, Submodule.Quotient.mk t' =
        ψ (LinearMap.mul' k B t') := by
      intro t'
      induction t' with
      | tmul x y =>
        -- On a pure tensor `x ⊗ y`: `⟦x ⊗ y⟧ = φ x y = ψ (x*y) = ψ (mul' (x⊗y))`.
        rw [LinearMap.mul'_apply, ← hψ x y, hφdef, LinearMap.compr₂_apply,
          TensorProduct.mk_apply, Submodule.mkQ_apply]
      | add a b ha hb =>
        -- Both sides are additive: `mk (a+b) = mk a + mk b`
        -- (`Submodule.Quotient.mk_add`), then substitute the two inductive
        -- hypotheses `ha`, `hb` to match the (already additive) right side.
        rw [Submodule.Quotient.mk_add, ha, hb, map_add, map_add]
    -- Specialize the general identity to our `t'`, using the hypothesis
    -- `ht : ⟦t'⟧ ∈ ker (mulOfQuot k B)` (i.e. `mul' k B t' = 0`, by
    -- `mulOfQuot`'s definition via `liftQ`) to see the right-hand side
    -- vanishes.
    have ht' : LinearMap.mul' k B t' = 0 := by
      rw [LinearMap.mem_ker, mulOfQuot, Submodule.liftQ_apply] at ht
      exact ht
    rw [hmk t', ht', map_zero]
  · -- (⟸) Assume `mulOfQuot` injective. Fix an arbitrary target `V` and a
    -- bilinear `φ` vanishing on zero products; we must produce `ψ`.
    intro hinj V _ _ φ hφ
    -- `φ`'s vanishing hypothesis, restated for the linearization
    -- `TensorProduct.lift φ : B ⊗[k] B →ₗ[k] V` (left un-named, rather than
    -- introduced via `set`, since naming it separately was observed to stall
    -- elaboration of the kernel-inclusion proof below): every generator of
    -- `zeroProductSpan k B` is sent to `0`, so the whole span is contained
    -- in the kernel (`Submodule.span_le`).
    have hspan : zeroProductSpan k B ≤ LinearMap.ker (TensorProduct.lift φ) := by
      apply Submodule.span_le.mpr
      rintro t ⟨x, y, hxy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, TensorProduct.lift.tmul]
      exact hφ x y hxy
    -- `mulOfQuot k B` is surjective: `B` is unital, so every `b : B` is
    -- `mul' k B (b ⊗ 1) = mulOfQuot k B ⟦b ⊗ 1⟧` (`mulOfQuot_mk`, `mul_one`).
    have hsurj : Function.Surjective (mulOfQuot k B) := by
      intro b
      refine ⟨Submodule.Quotient.mk (b ⊗ₜ[k] 1), ?_⟩
      rw [mulOfQuot_mk, mul_one]
    -- Together with the injectivity hypothesis `hinj`, `mulOfQuot k B` is
    -- bijective, hence a linear *equivalence* `ZQuot k B ≃ₗ[k] B`
    -- (`LinearEquiv.ofBijective`). This stays entirely within the same
    -- typeclass instance path `mulOfQuot`'s own definition (via
    -- `Submodule.liftQ`) already uses for `ZQuot k B`'s `AddCommMonoid`
    -- structure — unlike a vector-space-complement argument (which would
    -- pull in `AddCommGroup (ZQuot k B)` via a *different* instance path
    -- and fail to compose against `Submodule.liftQ`'s output).
    set e : ZQuot k B ≃ₗ[k] B := LinearEquiv.ofBijective (mulOfQuot k B) ⟨hinj, hsurj⟩ with hedef
    -- Build `ψ` as: the quotient map induced by `TensorProduct.lift φ`
    -- (`Submodule.liftQ`, well-defined thanks to `hspan`), composed with
    -- `e`'s inverse `e.symm : B →ₗ[k] ZQuot k B`. Proved as two separate
    -- tactic-mode goals (`refine ⟨?_, ?_⟩`, not a single term embedding the
    -- composite directly): checking the witness against its expected type
    -- `B →ₗ[k] V` as its own goal, rather than as part of one larger
    -- `refine ⟨_ ∘ₗ _, ?_⟩` term, avoids an elaboration-order pitfall where
    -- Lean guesses a wrong `AddCommMonoid` instance path for `V` while it is
    -- still unifying the anonymous-constructor's two components together.
    refine ⟨?_, ?_⟩
    · exact Submodule.liftQ (zeroProductSpan k B) (TensorProduct.lift φ) hspan ∘ₗ
        (e.symm : B →ₗ[k] ZQuot k B)
    intro x y
    -- Rewrite `x * y` as `mulOfQuot k B ⟦x ⊗ y⟧` (`mulOfQuot_mk`) — which is
    -- literally `e ⟦x ⊗ y⟧` (`hedef`, unfolding `e` to `mulOfQuot k B` on the
    -- underlying function) — so `e.symm` cancels it back down to `⟦x ⊗ y⟧`
    -- (`LinearEquiv.symm_apply_apply`), which the quotient-lift then sends
    -- (`liftQ_apply`, `lift.tmul`) to `φ x y`.
    rw [← mulOfQuot_mk k B x y, LinearMap.comp_apply, LinearEquiv.coe_coe,
      show mulOfQuot k B (Submodule.Quotient.mk (x ⊗ₜ[k] y)) =
        e (Submodule.Quotient.mk (x ⊗ₜ[k] y)) from rfl,
      e.symm_apply_apply, Submodule.liftQ_apply, TensorProduct.lift.tmul]

end Research.Zpd
