import Research.Zpd.ZadSubmodule

open Research.Zpd

/-!
# Completion of the submodule corollaries for `zpd-zad-modules.tex`

This file completes Section `sec:submodules` of
`papers/zpd-zad-modules.tex`:

* `cor:submodule-failure`: the explicit two-dimensional submodule
  `T₂ = {v : Fin 3 → F | v 2 = 0}` of the three-dimensional module `T₈`,
  its invariance, its vanishing `S`, nonzero `im x`, defect `1` and failure
  of the zero action determined property.
* `cor:submodule-minimal`: every finite-dimensional `LoopModule 1 F V`
  (an `A₄`-module in the coordinate model) which is zero action determined
  and contains an invariant subspace whose restriction is not zero action
  determined has dimension at least three.

All arguments are over an arbitrary field `F`.
-/

open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace LoopArrow
namespace Sub

variable {F : Type*} [Field F]

/-! ## The explicit submodule `T₂ = {v | v 2 = 0}` of `T₈` -/

/-- The two-dimensional subspace `T₂ = {v : Fin 3 → F | v 2 = 0}` of
`Fin 3 → F`, i.e. the span of the first two coordinate vectors. -/
def T2sub : Submodule F (Fin 3 → F) where
  carrier := {v | v 2 = 0}
  zero_mem' := rfl
  add_mem' := by
    -- Coordinate `2` is additive, so two vectors vanishing there add to one.
    intro v w hv hw
    change v 2 = 0 at hv
    change w 2 = 0 at hw
    change (v + w) 2 = 0
    simp only [Pi.add_apply, hv, hw, add_zero]
  smul_mem' := by
    -- Coordinate `2` is homogeneous, so scalar multiples stay in `T₂`.
    intro c v hv
    change v 2 = 0 at hv
    change (c • v) 2 = 0
    simp only [Pi.smul_apply, hv, smul_zero]

/-- Membership in `T₂` is exactly the vanishing of the last coordinate. -/
@[simp] lemma mem_T2sub_iff (v : Fin 3 → F) :
    v ∈ T2sub (F := F) ↔ v 2 = 0 := Iff.rfl

/-- The coordinate projection `v ↦ v 2` on `Fin 3 → F`. -/
noncomputable def coord2 : (Fin 3 → F) →ₗ[F] F :=
  LinearMap.proj (R := F) (φ := fun _ : Fin 3 => F) (2 : Fin 3)

/-- The kernel of the coordinate projection `v ↦ v 2` is exactly `T₂`. -/
lemma T2sub_eq_ker_coord2 : T2sub (F := F) = LinearMap.ker (coord2 (F := F)) := by
  -- Both sides are the vectors whose coordinate `2` vanishes.
  ext v
  rw [mem_T2sub_iff, LinearMap.mem_ker]
  rfl

/-- The coordinate projection `v ↦ v 2` is surjective. -/
lemma coord2_surjective : Function.Surjective (coord2 (F := F)) := by
  -- A value `c` is attained by the vector supported at coordinate `2`.
  intro c
  refine ⟨Pi.single (2 : Fin 3) c, ?_⟩
  change (Pi.single (2 : Fin 3) (c : F) : Fin 3 → F) 2 = c
  rw [Pi.single_eq_same]

/-- The subspace `T₂` has dimension two. -/
lemma finrank_T2sub : Module.finrank F (T2sub (F := F)) = 2 := by
  -- Apply rank-nullity to the surjective coordinate projection `coord2`.
  have h := LinearMap.finrank_range_add_finrank_ker (coord2 (F := F))
  have hrange : LinearMap.range (coord2 (F := F)) = ⊤ :=
    LinearMap.range_eq_top.mpr coord2_surjective
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  rw [← T2sub_eq_ker_coord2] at h
  -- The resulting arithmetic identity is `1 + dim T₂ = 3`.
  have h' : 1 + Module.finrank F (T2sub (F := F)) = 1 + 2 := by
    simpa only [Nat.reduceAdd] using h
  exact Nat.add_left_cancel h'

/-- The subspace `T₂` is invariant under all operators of `T₈`. -/
theorem T2inv : Invariant (T8 (F := F)) (T2sub (F := F)) where
  e_mem := by
    -- Both vertex idempotents preserve the vanishing of coordinate `2`.
    intro i v hv
    rw [mem_T2sub_iff] at hv ⊢
    fin_cases i
    · change e0op (F := F) v 2 = 0
      rw [e0op_coord2]
    · change e1op (F := F) v 2 = 0
      rw [e1op_coord2, hv]
  x_mem := by
    -- The loop `x` maps every vector into coordinates `0,1`, hence kills `2`.
    intro v hv
    rw [mem_T2sub_iff] at hv ⊢
    change xop (F := F) v 2 = 0
    rw [xop_coord2]
  a_mem := by
    -- The only arrow `a` also has image in coordinate `0`.
    intro j v hv
    rw [mem_T2sub_iff] at hv ⊢
    fin_cases j
    change aop (F := F) v 2 = 0
    rw [aop_coord2]

/-- The restricted `A₄`-module structure on `T₂` as a `LoopModule`. -/
noncomputable abbrev T2 : LoopModule 1 F (T2sub (F := F)) :=
  restrictModule (T8 (F := F)) T2inv

/-! ## Elementary translation lemmas for invariant submodules -/

section RestrictZad

variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module F V]

/-- The vertex-`0` subspace of a restricted module is the intersection of
the original vertex-`0` subspace with the invariant subspace. -/
lemma restrict_mem_V0_iff (M : LoopModule k F V) {U : Submodule F V}
    (h : Invariant M U) (u : U) :
    u ∈ (restrictModule M h).V0 ↔ (u : V) ∈ M.V0 := by
  -- Unfold `V₀ = range e₀` to the fixed-point condition of `e₀`.
  rw [LoopModule.mem_V0_iff, LoopModule.mem_V0_iff]
  constructor
  · -- Project the equality of subtype elements to the ambient space.
    intro hu
    have hh := congrArg (fun x : U => (x : V)) hu
    simpa only [restrictModule_e_coe] using hh
  · -- Lift the ambient equality back to a subtype equality.
    intro hv
    apply Subtype.ext
    simpa only [restrictModule_e_coe] using hv

/-- The complement `W = ker e₀` of a restricted module is the intersection
of the original `W` with the invariant subspace. -/
lemma restrict_mem_W_iff (M : LoopModule k F V) {U : Submodule F V}
    (h : Invariant M U) (u : U) :
    u ∈ (restrictModule M h).W ↔ (u : V) ∈ M.W := by
  -- Unfold `W = ker e₀` to the condition `e₀ u = 0`.
  rw [LoopModule.mem_W_iff, LoopModule.mem_W_iff]
  constructor
  · -- Project the equality `e₀ u = 0` to the ambient space.
    intro hu
    have hh := congrArg (fun x : U => (x : V)) hu
    simpa only [restrictModule_e_coe, Submodule.coe_zero] using hh
  · -- Lift the ambient equality `e₀ u = 0` back to the subtype.
    intro hv
    apply Subtype.ext
    simpa only [restrictModule_e_coe, Submodule.coe_zero] using hv

/-- The operator `x₀` of the restricted module is the ambient `x`, read on
the invariant subspace. -/
lemma restrict_x0_apply_coe (M : LoopModule k F V) {U : Submodule F V}
    (h : Invariant M U) (u : (restrictModule M h).V0) :
    ((((restrictModule M h).x0 u : (restrictModule M h).V0) : U) : V) =
      M.x ((u : U) : V) := by
  -- First identify `x₀` with `x` on `U`, then project the restriction of `x`.
  rw [LoopModule.x0_apply_coe]
  exact restrictModule_x_coe M h (u : U)

/-- The arrow sum `Θ` of the restricted module is the ambient arrow sum on
the invariant subspace. -/
lemma restrict_theta_apply_coe (M : LoopModule k F V) {U : Submodule F V}
    (h : Invariant M U) (w : (restrictModule M h).W) :
    ((((restrictModule M h).theta w : (restrictModule M h).V0) : U) : V) =
      ∑ j : Fin k, M.a j ((w : U) : V) := by
  -- Expand `Θ` as a sum of restricted arrows and push the coercion inside.
  rw [LoopModule.theta_apply_coe]
  simp only [Submodule.coe_sum, restrictModule_a_coe]

end RestrictZad


/-! ## Invariant structure and defect of `T₂` -/

/-- The basis vector `v₀` of `T₈` lies in `T₂`. -/
def T2vec0 : T2sub (F := F) :=
  ⟨vec0 (F := F), by
    -- The third coordinate of `v₀` is zero.
    rw [mem_T2sub_iff]
    simp only [vec0, Pi.single_eq_of_ne (i := 0) (i' := 2) fin3_20]⟩

/-- The basis vector `v₁` of `T₈` lies in `T₂`. -/
def T2vec1 : T2sub (F := F) :=
  ⟨vec1 (F := F), by
    -- The third coordinate of `v₁` is zero.
    rw [mem_T2sub_iff]
    simp only [vec1, Pi.single_eq_of_ne (i := 1) (i' := 2) fin3_21]⟩

/-- `v₀`, viewed as an element of the vertex-`0` space of `T₂`. -/
noncomputable def T2V0vec0 : (T2 (F := F)).V0 :=
  ⟨T2vec0 (F := F), by
    -- Membership in `V₀` of the restriction is ambient `V₀` membership.
    rw [restrict_mem_V0_iff (T8 (F := F)) T2inv]
    have h2 : ((T2vec0 (F := F) : T2sub (F := F)) : Fin 3 → F) 2 = 0 :=
      T2vec0 (F := F).2
    exact (T8_mem_V0_iff _).mpr h2⟩

/-- `v₁`, viewed as an element of the vertex-`0` space of `T₂`. -/
noncomputable def T2V0vec1 : (T2 (F := F)).V0 :=
  ⟨T2vec1 (F := F), by
    -- Membership in `V₀` of the restriction is ambient `V₀` membership.
    rw [restrict_mem_V0_iff (T8 (F := F)) T2inv]
    have h2 : ((T2vec1 (F := F) : T2sub (F := F)) : Fin 3 → F) 2 = 0 :=
      T2vec1 (F := F).2
    exact (T8_mem_V0_iff _).mpr h2⟩

/-- The underlying ambient vector of `T2V0vec0` is `v₀`. -/
@[simp] lemma T2V0vec0_coe :
    ((((T2V0vec0 (F := F)) : (T2 (F := F)).V0) : T2sub (F := F)) :
      Fin 3 → F) = vec0 (F := F) := rfl

/-- The underlying ambient vector of `T2V0vec1` is `v₁`. -/
@[simp] lemma T2V0vec1_coe :
    ((((T2V0vec1 (F := F)) : (T2 (F := F)).V0) : T2sub (F := F)) :
      Fin 3 → F) = vec1 (F := F) := rfl

/-- A scalar multiple of `T2V0vec0` has ambient vector `c • v₀`. -/
@[simp] lemma T2V0vec0_smul_coe (c : F) :
    (((((c • T2V0vec0 (F := F)) : (T2 (F := F)).V0) : T2sub (F := F)) :
      Fin 3 → F)) = c • vec0 (F := F) := by
  -- Push both submodule coercions through scalar multiplication.
  simp only [Submodule.coe_smul, T2V0vec0_coe]

/-- On `T₂`, the operator `x₀` is the ambient loop `x`. -/
lemma T2_x0_apply_coe (u : (T2 (F := F)).V0) :
    ((((T2 (F := F)).x0 u : (T2 (F := F)).V0) : T2sub (F := F)) :
      Fin 3 → F) = xop (F := F) ((u : T2sub (F := F)) : Fin 3 → F) := by
  -- Use the general restriction formula for `x₀` and unfold `T₈.x`.
  have h := restrict_x0_apply_coe (M := T8 (F := F)) (h := T2inv) u
  simpa only [T8_x] using h

/-- The complement `W = ker e₀` of `T₂` is zero. -/
lemma T2_W_eq_bot : (T2 (F := F)).W = ⊥ := by
  -- Show every element killed by `e₀` in `T₂` vanishes.
  rw [Submodule.eq_bot_iff]
  intro w hw
  have hW : (T2 (F := F)).e (LoopModule.zeroIdx 1) w = 0 :=
    (LoopModule.mem_W_iff (T2 (F := F)) w).mp hw
  -- Project `e₀ w = 0` from `T₂` to the ambient space `Fin 3 → F`.
  have hWv : (T8 (F := F)).e (LoopModule.zeroIdx 1)
      ((w : T2sub (F := F)) : Fin 3 → F) = 0 := by
    have hh := congrArg (fun u : T2sub (F := F) => (u : Fin 3 → F)) hW
    simpa only [restrictModule_e_coe, Submodule.coe_zero] using hh
  -- But on `T₂`, `e₀` is the identity because `e₀` fixes `v₀,v₁`.
  have hw2 : ((w : T2sub (F := F)) : Fin 3 → F) 2 = 0 := w.2
  have hV0 : ((w : T2sub (F := F)) : Fin 3 → F) ∈ (T8 (F := F)).V0 :=
    (T8_mem_V0_iff _).mpr hw2
  have heq : (T8 (F := F)).e (LoopModule.zeroIdx 1)
      ((w : T2sub (F := F)) : Fin 3 → F) =
        ((w : T2sub (F := F)) : Fin 3 → F) :=
    (LoopModule.mem_V0_iff (T8 (F := F)) _).mp hV0
  -- Combining `e₀ w = 0` and `e₀ w = w` gives `w = 0`.
  apply Subtype.ext
  change ((w : T2sub (F := F)) : Fin 3 → F) = (0 : Fin 3 → F)
  rw [← heq]
  exact hWv

/-- The arrow-image sum `S` of `T₂` is zero: the only arrow acts as zero. -/
lemma T2_S_eq_bot : (T2 (F := F)).S = ⊥ := by
  -- `S` is the range of `Θ`, whose domain `W` is zero.
  rw [LoopModule.S, Submodule.eq_bot_iff]
  intro z hz
  rcases hz with ⟨w, rfl⟩
  have hw0 : (w : T2sub (F := F)) = 0 := by
    -- Use the explicit `W = ⊥` characterization directly on `w`'s value.
    exact (Submodule.eq_bot_iff (T2 (F := F)).W).mp T2_W_eq_bot (w : T2sub (F := F)) w.2
  have hw : w = 0 := Subtype.ext hw0
  rw [hw, map_zero]

/-- The image of the loop `x` in `T₂` is spanned by `v₀`. -/
lemma T2_imx_eq_span :
    (T2 (F := F)).imx = Submodule.span F {T2V0vec0 (F := F)} := by
  apply le_antisymm
  · -- Every value `x₀ u` is a scalar multiple `u₁ • v₀`.
    rintro z ⟨u, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨((u : T2sub (F := F)) : Fin 3 → F) 1, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    -- Compare the ambient coordinates of `u₁ • v₀` and `x₀ u`.
    rw [T2V0vec0_smul_coe, T2_x0_apply_coe]
    funext k
    fin_cases k
    · -- Coordinate `0`: `x` returns the second coordinate.
      change ((((u : T2sub (F := F)) : Fin 3 → F) 1) • vec0 (F := F)) 0 =
        xop (F := F) ((u : T2sub (F := F)) : Fin 3 → F) 0
      rw [xop_coord0]
      simp only [Pi.smul_apply, smul_eq_mul, vec0, Pi.single_eq_same, mul_one]
    · -- Coordinate `1`: both sides vanish.
      change ((((u : T2sub (F := F)) : Fin 3 → F) 1) • vec0 (F := F)) 1 =
        xop (F := F) ((u : T2sub (F := F)) : Fin 3 → F) 1
      rw [xop_coord1]
      simp only [Pi.smul_apply, smul_eq_mul, vec0,
        Pi.single_eq_of_ne (i := 0) (i' := 1) fin3_10, mul_zero]
    · -- Coordinate `2`: both sides vanish.
      change ((((u : T2sub (F := F)) : Fin 3 → F) 1) • vec0 (F := F)) 2 =
        xop (F := F) ((u : T2sub (F := F)) : Fin 3 → F) 2
      rw [xop_coord2]
      simp only [Pi.smul_apply, smul_eq_mul,
        vec0, Pi.single_eq_of_ne (i := 0) (i' := 2) fin3_20, mul_zero]
  · -- Conversely, `v₀ = x₀ v₁` lies in the image of `x₀`.
    rw [Submodule.span_le, Set.singleton_subset_iff]
    change T2V0vec0 (F := F) ∈ LinearMap.range (T2 (F := F)).x0
    refine LinearMap.mem_range.mpr ⟨T2V0vec1 (F := F), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [T2_x0_apply_coe, T2V0vec1_coe, T2V0vec0_coe, xop_vec1]

/-- The vector `v₀` is nonzero in `T₂`. -/
lemma T2V0vec0_ne_zero : T2V0vec0 (F := F) ≠ 0 := by
  intro h
  -- Evaluate the equality at coordinate `0` to obtain `1 = 0`.
  have h0 := congrArg
    (fun x : (T2 (F := F)).V0 =>
      (((x : T2sub (F := F)) : Fin 3 → F) 0)) h
  have h1 : (1 : F) = 0 := by
    simpa only [T2V0vec0_coe, Submodule.coe_zero, Pi.zero_apply, vec0,
      Pi.single_eq_same] using h0
  exact one_ne_zero h1

/-- The image of `x` in `T₂` has dimension one. -/
lemma T2_imx_finrank : Module.finrank F (T2 (F := F)).imx = 1 := by
  -- Rewrite the image as the span of the nonzero vector `v₀`.
  rw [T2_imx_eq_span]
  exact finrank_span_singleton (K := F) (V := (T2 (F := F)).V0)
    (v := T2V0vec0 (F := F)) T2V0vec0_ne_zero

/-- The image of `x` in `T₂` is nonzero. -/
lemma T2_imx_ne_bot : (T2 (F := F)).imx ≠ ⊥ := by
  intro hbot
  -- `v₀` belongs to `im x`, hence would be zero if `im x = 0`.
  have hmem : T2V0vec0 (F := F) ∈ (T2 (F := F)).imx := by
    rw [T2_imx_eq_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  rw [hbot, Submodule.mem_bot] at hmem
  exact T2V0vec0_ne_zero hmem

/-- The defect of `T₂` is exactly one. -/
lemma T2_defect_eq_one : (T2 (F := F)).defect = 1 := by
  -- The loop-arrow formula gives `finrank (im x) - dim (S ∩ im x)`.
  rw [LoopModule.defect_eq_loop_arrow]
  have hSinf : LoopModule.S (T2 (F := F)) ⊓ LoopModule.imx (T2 (F := F)) = ⊥ := by
    rw [T2_S_eq_bot]
    exact bot_inf_eq _
  rw [hSinf, finrank_bot, T2_imx_finrank]

/-- The submodule `T₂` of `T₈` is not zero action determined. -/
theorem T2_not_isZad : ¬ (T2 (F := F)).IsZad := by
  intro h
  -- A zero action determined module has defect zero, contradicting defect one.
  have hdef := (LoopModule.isZad_iff_defect_eq_zero (T2 (F := F))).mp h
  rw [T2_defect_eq_one] at hdef
  exact one_ne_zero hdef

/-- **Corollary `cor:submodule-failure`**: `T₈` is a three-dimensional
cyclic faithful zero action determined `A₄`-module containing the explicit
two-dimensional invariant subspace `T₂`, whose restriction has defect one and
is not zero action determined. -/
theorem cor_submodule_failure :
    ∃ M : LoopModule 1 F (Fin 3 → F),
      M.IsZad ∧ M.defect = 0 ∧ IsCyclic M ∧ IsFaithful M ∧
        ∃ (U : Submodule F (Fin 3 → F)) (hU : Invariant M U),
          Module.finrank F U = 2 ∧
            (restrictModule M hU).defect = 1 ∧
            ¬ (restrictModule M hU).IsZad := by
  -- Witness `T₈` for `M`, `T₂` for `U`, and its invariant structure `T2inv`.
  refine ⟨T8 (F := F), T8_isZad, T8_defect, T8_isCyclic, T8_isFaithful,
    T2sub (F := F), T2inv, finrank_T2sub, ?_, T2_not_isZad⟩
  exact T2_defect_eq_one

/-! ## Minimal dimension of a module with a failing invariant submodule -/

section Minimal

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Every finite-dimensional `A_{0;k}`-module of dimension at most one is zero
action determined. -/
theorem isZad_of_finrank_le_one {k : ℕ} (M : LoopModule k F V)
    [FiniteDimensional F V] (hdim : Module.finrank F V ≤ 1) : M.IsZad := by
  -- By the loop-arrow criterion it is enough to show `im x = 0`.
  rw [LoopModule.isZad_iff]
  suffices himx : LoopModule.imx M = ⊥ by
    rw [himx]
    exact bot_le
  -- The image of `x₀` lies in the kernel of `x₀`, because `x₀² = 0`.
  have hrange_ker : LoopModule.imx M ≤ LinearMap.ker M.x0 := by
    intro y hy
    rw [LoopModule.imx, LinearMap.mem_range] at hy
    rcases hy with ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    exact M.x0_apply_x0 u
  -- The vertex-`0` space has dimension at most one.
  have hV0 : Module.finrank F (LoopModule.V0 M) ≤ 1 :=
    le_trans (Submodule.finrank_le (LoopModule.V0 M)) hdim
  -- Its image and kernel satisfy `dim im + dim ker = dim V₀` and `im ≤ ker`.
  have hle_ker : Module.finrank F (LoopModule.imx M) ≤
      Module.finrank F (LinearMap.ker M.x0) :=
    Submodule.finrank_mono hrange_ker
  have hsum : Module.finrank F (LoopModule.imx M) +
      Module.finrank F (LinearMap.ker M.x0) =
        Module.finrank F (LoopModule.V0 M) :=
    LinearMap.finrank_range_add_finrank_ker M.x0
  -- Thus `2 dim im x ≤ dim V₀ ≤ 1`, forcing `dim im x = 0`.
  have hdouble : Module.finrank F (LoopModule.imx M) +
      Module.finrank F (LoopModule.imx M) ≤ 1 := by
    calc
      Module.finrank F (LoopModule.imx M) + Module.finrank F (LoopModule.imx M)
          ≤ Module.finrank F (LoopModule.imx M) +
              Module.finrank F (LinearMap.ker M.x0) :=
            Nat.add_le_add (le_refl _) hle_ker
      _ = Module.finrank F (LoopModule.V0 M) := hsum
      _ ≤ 1 := hV0
  have ha0 : Module.finrank F (LoopModule.imx M) = 0 := by
    by_contra hne
    -- A positive natural number is at least one, so its double is at least two.
    have h1 : 1 ≤ Module.finrank F (LoopModule.imx M) :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
    have h2 : 2 ≤ Module.finrank F (LoopModule.imx M) +
        Module.finrank F (LoopModule.imx M) := by
      simpa only [Nat.reduceAdd] using add_le_add h1 h1
    have h21 : 2 ≤ 1 := le_trans h2 hdouble
    exact absurd h21 (by norm_num)
  exact (Submodule.finrank_eq_zero).mp ha0

/-- Restriction of a zero action determined module to the whole space is
again zero action determined. -/
theorem restrictModule_top_isZad {k : ℕ} (M : LoopModule k F V)
    [FiniteDimensional F V] (h : Invariant M ⊤) (hM : M.IsZad) :
    (restrictModule M h).IsZad := by
  -- Use the criterion `im x ⊆ S` in both modules.
  rw [LoopModule.isZad_iff] at hM ⊢
  intro z hz
  -- Write `z = x₀ u` in the restricted vertex-`0` space.
  rw [LoopModule.imx, LinearMap.mem_range] at hz
  rcases hz with ⟨u, rfl⟩
  -- The underlying ambient vector of `u` lies in the original `V₀`.
  have huV0 : (((u : (⊤ : Submodule F V)) : V)) ∈ LoopModule.V0 M :=
    (restrict_mem_V0_iff M h u).mp u.2
  -- Package it as an element of the original `V₀`.
  let uM : LoopModule.V0 M :=
    ⟨((u : (⊤ : Submodule F V)) : V), huV0⟩
  -- Since `M` is zero action determined, `x₀ uM` belongs to `S = range Θ`.
  have hxS : M.x0 uM ∈ LoopModule.S M := by
    apply hM
    change M.x0 uM ∈ LinearMap.range M.x0
    exact LinearMap.mem_range.mpr ⟨uM, rfl⟩
  rw [LoopModule.S, LinearMap.mem_range] at hxS
  rcases hxS with ⟨w, hw⟩
  -- Lift `w : W M` to the restricted module; its ambient vector already lies
  -- in the whole space `⊤`.
  let wU0 : (⊤ : Submodule F V) := ⟨w.1, Submodule.mem_top⟩
  have hwUW : wU0 ∈ (restrictModule M h).W := by
    rw [restrict_mem_W_iff M h wU0]
    exact w.2
  let wU : (restrictModule M h).W := ⟨wU0, hwUW⟩
  -- Show `x₀ u = Θ wU` in the restricted vertex-`0` space.
  rw [LoopModule.S, LinearMap.mem_range]
  refine ⟨wU, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [restrict_theta_apply_coe M h wU, restrict_x0_apply_coe M h u]
  -- Translate the equality `M.theta w = M.x0 uM` to the ambient space.
  have hwV := congrArg (fun y : LoopModule.V0 M => (y : V)) hw
  rw [LoopModule.theta_apply_coe, LoopModule.x0_apply_coe] at hwV
  simpa only [uM, wU, wU0] using hwV

/-- If the invariant subspace is the whole space, its restriction is zero
action determined whenever the ambient module is. -/
theorem restrictModule_of_eq_top_isZad {k : ℕ} (M : LoopModule k F V)
    [FiniteDimensional F V] {U : Submodule F V} (h : Invariant M U)
    (hTop : U = ⊤) (hM : M.IsZad) :
    (restrictModule M h).IsZad := by
  -- Replace `U` by `⊤` and apply the whole-space lemma.
  subst U
  exact restrictModule_top_isZad M h hM

/-- **Corollary `cor:submodule-minimal`**: a finite-dimensional zero action
determined `A₄`-module containing an invariant subspace whose restriction is
not zero action determined has dimension at least three. -/
theorem cor_submodule_minimal (M : LoopModule 1 F V) [FiniteDimensional F V]
    (hM : M.IsZad) {U : Submodule F V} (hU : Invariant M U)
    (hnot : ¬ (restrictModule M hU).IsZad) :
    3 ≤ Module.finrank F V := by
  -- The restricted module is not zero action determined, so it cannot have
  -- dimension at most one.
  have hUle : 2 ≤ Module.finrank F U := by
    by_contra hlt
    have hle : Module.finrank F U ≤ 1 :=
      Nat.le_of_lt_succ (not_le.mp hlt)
    exact hnot (isZad_of_finrank_le_one (restrictModule M hU) hle)
  -- The subspace cannot be the whole space, because `M` itself is zero
  -- action determined.
  have hUtop : U ≠ ⊤ := by
    intro htop
    exact hnot (restrictModule_of_eq_top_isZad M hU htop hM)
  -- A proper subspace of a finite-dimensional space has strictly smaller
  -- dimension, so `2 ≤ dim U < dim V` gives `3 ≤ dim V`.
  have hlt : Module.finrank F U < Module.finrank F V :=
    Submodule.finrank_lt hUtop
  exact Nat.succ_le_of_lt (lt_of_le_of_lt hUle hlt)

end Minimal

end Sub
end LoopArrow
end Zpd

/-! ## Paper-facing wrappers -/

namespace Zpd.PaperZadModules

/-- Paper wrapper for `cor:submodule-failure`. -/
theorem paper_cor_submodule_failure {F : Type*} [Field F] :
    ∃ M : Zpd.LoopArrow.LoopModule 1 F (Fin 3 → F),
      M.IsZad ∧ M.defect = 0 ∧ Zpd.LoopArrow.Sub.IsCyclic M ∧
        Zpd.LoopArrow.Sub.IsFaithful M ∧
        ∃ (U : Submodule F (Fin 3 → F))
          (hU : Zpd.LoopArrow.Sub.Invariant M U),
          Module.finrank F U = 2 ∧
            (Zpd.LoopArrow.Sub.restrictModule M hU).defect = 1 ∧
            ¬ (Zpd.LoopArrow.Sub.restrictModule M hU).IsZad :=
  Zpd.LoopArrow.Sub.cor_submodule_failure (F := F)

/-- Paper wrapper for `cor:submodule-minimal`. -/
theorem paper_cor_submodule_minimal {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V]
    (M : Zpd.LoopArrow.LoopModule 1 F V) (hM : M.IsZad)
    {U : Submodule F V} (hU : Zpd.LoopArrow.Sub.Invariant M U)
    (hnot : ¬ (Zpd.LoopArrow.Sub.restrictModule M hU).IsZad) :
    3 ≤ Module.finrank F V :=
  Zpd.LoopArrow.Sub.cor_submodule_minimal M hM hU hnot

end Zpd.PaperZadModules