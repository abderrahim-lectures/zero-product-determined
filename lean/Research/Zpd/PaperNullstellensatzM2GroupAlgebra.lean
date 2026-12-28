import Research.Zpd.PaperNullstellensatzM2DepthFourReduction

/-!
# Symmetric-group algebra forms of cubes and staircase block sums

This module is characteristic-free.  It identifies the canonical signed cube
vectors with products of adjacent-transposition factors, and identifies a
staircase block sum with a coefficient after right multiplication by a finite
block indicator.  No connectivity or scalarity assertion is made here.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.GroupAlgebra

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F] {m : ℕ}

/-- The linear equivalence between the symmetric-group algebra and coefficient
functions, using the finite-support coefficient equivalence from Mathlib. -/
noncomputable def permFunEquiv (F : Type u) [Field F] (m : ℕ) :
    MonoidAlgebra F (Equiv.Perm (Fin m)) ≃ₗ[F] (Equiv.Perm (Fin m) → F) :=
  (MonoidAlgebra.coeffLinearEquiv F).trans
    (Finsupp.linearEquivFunOnFinite F F (Equiv.Perm (Fin m)))

/-- Convert a finitely supported coefficient function to a symmetric-group
algebra element. -/
noncomputable def toPermAlgebra (α : Equiv.Perm (Fin m) → F) :
    MonoidAlgebra F (Equiv.Perm (Fin m)) :=
  (permFunEquiv F m).symm α

@[simp] lemma coeff_toPermAlgebra (α : Equiv.Perm (Fin m) → F)
    (σ : Equiv.Perm (Fin m)) : (toPermAlgebra α).coeff σ = α σ := by
  have h := LinearEquiv.apply_symm_apply (permFunEquiv F m) α
  exact congrFun h σ

/-- The group-algebra factor `1 - s_e` attached to an adjacent transposition. -/
noncomputable def edgeFactor (e : Edge m) : MonoidAlgebra F (Equiv.Perm (Fin m)) :=
  1 - MonoidAlgebra.single (edgePerm e) 1

/-- The ordered product of the factors attached to a list of cube edges. -/
noncomputable def cubeFactor (l : List (Edge m)) : MonoidAlgebra F (Equiv.Perm (Fin m)) :=
  (l.map edgeFactor).prod

/-- A signed cube based at `w`, as an element of the symmetric-group algebra. -/
noncomputable def cubeElement (l : List (Edge m)) (w : Equiv.Perm (Fin m)) :
    MonoidAlgebra F (Equiv.Perm (Fin m)) :=
  MonoidAlgebra.single w 1 * cubeFactor l

/-- A one-point coefficient function is the corresponding group-algebra
basis vector. -/
lemma toPermAlgebra_single (w : Equiv.Perm (Fin m)) :
    toPermAlgebra (fun σ => if σ = w then (1 : F) else 0) =
      MonoidAlgebra.single w 1 := by
  apply MonoidAlgebra.coeff_injective
  ext σ
  rw [coeff_toPermAlgebra, MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The recursive signed-cube definition is left multiplication by the base
word followed by the ordered product of its factors `1 - s_e`. -/
theorem toPermAlgebra_cubeVec (l : List (Edge m)) (w : Equiv.Perm (Fin m)) :
    toPermAlgebra (cubeVec (F := F) l w) = cubeElement l w := by
  induction l generalizing w with
  | nil =>
      have hfun : cubeVec (F := F) [] w =
          (fun σ => if σ = w then (1 : F) else 0) := by
        funext σ
        exact cubeVec_nil w σ
      rw [hfun, toPermAlgebra_single]
      unfold cubeElement cubeFactor
      rw [List.map_nil, List.prod_nil, mul_one]
  | cons e l ih =>
      have hfun : cubeVec (F := F) (e :: l) w =
          cubeVec (F := F) l w - cubeVec (F := F) l (w * edgePerm e) := by
        funext σ
        exact cubeVec_cons e l w σ
      rw [hfun]
      change (permFunEquiv F m).symm
        (cubeVec (F := F) l w - cubeVec (F := F) l (w * edgePerm e)) =
          cubeElement (e :: l) w
      rw [map_sub]
      change toPermAlgebra (cubeVec (F := F) l w) -
        toPermAlgebra (cubeVec (F := F) l (w * edgePerm e)) = cubeElement (e :: l) w
      rw [ih w, ih (w * edgePerm e)]
      have hsingle : MonoidAlgebra.single (w * edgePerm e) (1 : F) =
          MonoidAlgebra.single w (1 : F) * MonoidAlgebra.single (edgePerm e) (1 : F) := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      change MonoidAlgebra.single w (1 : F) * cubeFactor l -
        MonoidAlgebra.single (w * edgePerm e) (1 : F) * cubeFactor l =
          cubeElement (e :: l) w
      calc
        MonoidAlgebra.single w (1 : F) * cubeFactor l -
            MonoidAlgebra.single (w * edgePerm e) (1 : F) * cubeFactor l =
          MonoidAlgebra.single w (1 : F) * cubeFactor l -
            (MonoidAlgebra.single w (1 : F) *
              MonoidAlgebra.single (edgePerm e) (1 : F)) * cubeFactor l := by
                rw [← hsingle]
        _ = (MonoidAlgebra.single w (1 : F) -
            MonoidAlgebra.single w (1 : F) *
              MonoidAlgebra.single (edgePerm e) (1 : F)) * cubeFactor l := by
                rw [sub_mul]
        _ = (MonoidAlgebra.single w (1 : F) * edgeFactor e) * cubeFactor l := by
              unfold edgeFactor
              rw [mul_sub, mul_one]
        _ = MonoidAlgebra.single w (1 : F) * (edgeFactor e * cubeFactor l) := by
              rw [mul_assoc]
        _ = cubeElement (e :: l) w := by
              unfold cubeElement cubeFactor
              rw [List.map_cons, List.prod_cons]

/-- The permutations in the staircase block containing `σ`. -/
noncomputable def blockWords (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter (fun τ => SameBlock U σ τ)

/-- Right multiplier whose coefficients select the block containing `σ`.
The factor `τ⁻¹ * σ` is chosen so that `τ * (τ⁻¹ * σ) = σ`. -/
noncomputable def blockMultiplier (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    MonoidAlgebra F (Equiv.Perm (Fin m)) :=
  ∑ τ ∈ blockWords U σ, MonoidAlgebra.single (τ⁻¹ * σ) (1 : F)

/-- Right block multiplication recovers the canonical staircase block sum as
the coefficient at the base word. -/
theorem coeff_mul_blockMultiplier (α : Equiv.Perm (Fin m) → F)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    ((toPermAlgebra α) * blockMultiplier U σ).coeff σ = partSum α U σ := by
  unfold blockMultiplier blockWords partSum
  rw [Finset.mul_sum, MonoidAlgebra.coeff_sum]
  change (FunLike.evalAddMonoidHom (Equiv.Perm (Fin m) →₀ F) σ)
    (∑ τ ∈ Finset.univ.filter (fun τ => SameBlock U σ τ),
      (toPermAlgebra α * MonoidAlgebra.single (τ⁻¹ * σ) (1 : F)).coeff) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  change (toPermAlgebra α * MonoidAlgebra.single (τ⁻¹ * σ) (1 : F)).coeff σ = α τ
  rw [MonoidAlgebra.coeff_mul_single_apply, coeff_toPermAlgebra]
  have hgroup : σ * (τ⁻¹ * σ)⁻¹ = τ := by
    group
  rw [hgroup, mul_one]

end Zpd.PaperM2.GroupAlgebra

namespace Zpd.PaperM2.GroupAlgebra

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F] {m : ℕ}

/-- `PartitionProp` says exactly that the two right block-multiplied group
algebra elements have proportional coefficients at every block base word. -/
theorem partitionProp_iff_coeff_mul_blockMultiplier
    {α β : Equiv.Perm (Fin m) → F} {d : ℕ} :
    PartitionProp α β d ↔ ∀ U : Finset (Fin m), U.card < d →
      ∃ lam : F, ∀ σ : Equiv.Perm (Fin m),
        ((toPermAlgebra β) * blockMultiplier U σ).coeff σ =
          lam * ((toPermAlgebra α) * blockMultiplier U σ).coeff σ := by
  constructor
  · intro hP U hU
    obtain ⟨lam, hlam⟩ := hP U hU
    refine ⟨lam, ?_⟩
    intro σ
    rw [coeff_mul_blockMultiplier, coeff_mul_blockMultiplier]
    exact hlam σ
  · intro h U hU
    obtain ⟨lam, hlam⟩ := h U hU
    refine ⟨lam, ?_⟩
    intro σ
    have hσ := hlam σ
    rw [coeff_mul_blockMultiplier, coeff_mul_blockMultiplier] at hσ
    exact hσ

/-- The low-margin condition is vanishing of every coefficient obtained by
right multiplication with a block multiplier below the prescribed size. -/
theorem lowMarginKernel_iff_coeff_mul_blockMultiplier
    {α : Equiv.Perm (Fin m) → F} {t : ℕ} :
    LowMarginKernel α t ↔ ∀ U : Finset (Fin m), U.card < t →
      ∀ σ : Equiv.Perm (Fin m),
        ((toPermAlgebra α) * blockMultiplier U σ).coeff σ = 0 := by
  constructor
  · intro hK U hU σ
    rw [coeff_mul_blockMultiplier]
    exact hK U hU σ
  · intro h U hU σ
    have hσ := h U hU σ
    rw [coeff_mul_blockMultiplier] at hσ
    exact hσ

/-- The group-algebra cube generators, with the same length and disjointness
conditions as canonical `cubeFamily`. -/
def cubeElementFamily (F : Type u) [Field F] (m t : ℕ) :
    Set (MonoidAlgebra F (Equiv.Perm (Fin m))) :=
  {z | ∃ (l : List (Edge m)) (w : Equiv.Perm (Fin m)),
    l.length = t ∧ DisjointEdges l ∧ z = cubeElement l w}

/-- The submodule spanned by the group-algebra cube generators. -/
noncomputable def cubeElementSpan (F : Type u) [Field F] (m t : ℕ) :
    Submodule F (MonoidAlgebra F (Equiv.Perm (Fin m))) :=
  Submodule.span F (cubeElementFamily F m t)

/-- Left multiplication by a basis permutation changes only the base word of
a cube element. -/
lemma single_mul_cubeElement (ρ w : Equiv.Perm (Fin m)) (l : List (Edge m)) :
    MonoidAlgebra.single ρ (1 : F) * cubeElement l w = cubeElement l (ρ * w) := by
  unfold cubeElement
  rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]

/-- The coefficient-function cube span maps into the group-algebra cube span. -/
theorem toPermAlgebra_mem_cubeElementSpan {t : ℕ}
    {α : Equiv.Perm (Fin m) → F} (hα : α ∈ cubeSpan F m t) :
    toPermAlgebra α ∈ cubeElementSpan F m t := by
  refine Submodule.span_induction
    (p := fun α _ => toPermAlgebra α ∈ cubeElementSpan F m t) ?_ ?_ ?_ ?_ hα
  · intro γ hγ
    rcases hγ with ⟨l, w, hlen, hdis, rfl⟩
    rw [toPermAlgebra_cubeVec]
    apply Submodule.subset_span
    exact ⟨l, w, hlen, hdis, rfl⟩
  · change (permFunEquiv F m).symm 0 ∈ cubeElementSpan F m t
    rw [map_zero]
    exact (cubeElementSpan F m t).zero_mem
  · intro x y hx hy ihx ihy
    change (permFunEquiv F m).symm (x + y) ∈ cubeElementSpan F m t
    rw [map_add]
    exact (cubeElementSpan F m t).add_mem ihx ihy
  · intro a x hx ihx
    change (permFunEquiv F m).symm (a • x) ∈ cubeElementSpan F m t
    rw [map_smul]
    exact (cubeElementSpan F m t).smul_mem a ihx

/-- Conversely, every group-algebra cube-span element has coefficient function
in the canonical `cubeSpan`. -/
theorem permFunEquiv_mem_cubeSpan {t : ℕ}
    {x : MonoidAlgebra F (Equiv.Perm (Fin m))}
    (hx : x ∈ cubeElementSpan F m t) :
    permFunEquiv F m x ∈ cubeSpan F m t := by
  refine Submodule.span_induction
    (p := fun x _ => permFunEquiv F m x ∈ cubeSpan F m t) ?_ ?_ ?_ ?_ hx
  · intro z hz
    rcases hz with ⟨l, w, hlen, hdis, rfl⟩
    rw [← toPermAlgebra_cubeVec]
    change permFunEquiv F m ((permFunEquiv F m).symm (cubeVec (F := F) l w)) ∈
      cubeSpan F m t
    rw [LinearEquiv.apply_symm_apply]
    apply Submodule.subset_span
    exact ⟨l, w, hlen, hdis, rfl⟩
  · rw [map_zero]
    exact (cubeSpan F m t).zero_mem
  · intro x y hx hy ihx ihy
    rw [map_add]
    exact (cubeSpan F m t).add_mem ihx ihy
  · intro a x hx ihx
    rw [map_smul]
    exact (cubeSpan F m t).smul_mem a ihx

/-- Exact group-algebra characterization of the canonical cube span. -/
theorem mem_cubeElementSpan_iff_permFunEquiv {t : ℕ}
    (x : MonoidAlgebra F (Equiv.Perm (Fin m))) :
    x ∈ cubeElementSpan F m t ↔ permFunEquiv F m x ∈ cubeSpan F m t := by
  constructor
  · exact permFunEquiv_mem_cubeSpan
  · intro hx
    have hmem := toPermAlgebra_mem_cubeElementSpan hx
    change (permFunEquiv F m).symm (permFunEquiv F m x) ∈
      cubeElementSpan F m t at hmem
    rw [LinearEquiv.symm_apply_apply] at hmem
    exact hmem

/-- The group-algebra cube span is a left ideal: it is stable under left
multiplication by every group-algebra element. -/
theorem mul_mem_cubeElementSpan {t : ℕ}
    (x : MonoidAlgebra F (Equiv.Perm (Fin m)))
    {y : MonoidAlgebra F (Equiv.Perm (Fin m))}
    (hy : y ∈ cubeElementSpan F m t) :
    x * y ∈ cubeElementSpan F m t := by
  refine Submodule.span_induction
    (p := fun y _ => x * y ∈ cubeElementSpan F m t) ?_ ?_ ?_ ?_ hy
  · intro z hz
    rcases hz with ⟨l, w, hlen, hdis, rfl⟩
    induction x using MonoidAlgebra.induction_linear with
    | zero =>
        rw [zero_mul]
        exact (cubeElementSpan F m t).zero_mem
    | add x y ihx ihy =>
        rw [add_mul]
        exact (cubeElementSpan F m t).add_mem ihx ihy
    | single ρ a =>
        have hsingle : MonoidAlgebra.single ρ a =
            a • MonoidAlgebra.single ρ (1 : F) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsingle, smul_mul_assoc, single_mul_cubeElement]
        apply (cubeElementSpan F m t).smul_mem
        apply Submodule.subset_span
        exact ⟨l, ρ * w, hlen, hdis, rfl⟩
  · rw [mul_zero]
    exact (cubeElementSpan F m t).zero_mem
  · intro y z hy hz ihy ihz
    rw [mul_add]
    exact (cubeElementSpan F m t).add_mem ihy ihz
  · intro a y hy ihy
    rw [mul_smul_comm]
    exact (cubeElementSpan F m t).smul_mem a ihy

end Zpd.PaperM2.GroupAlgebra

namespace Zpd.PaperM2.GroupAlgebra

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F] {m : ℕ}

/-- At positive depth, the canonical low-margin kernel is exactly the
coefficient-function image of the group-algebra cube-element span. -/
theorem lowMarginKernel_iff_mem_cubeElementSpan {t : ℕ} (ht : 1 ≤ t)
    (α : Equiv.Perm (Fin m) → F) :
    LowMarginKernel α t ↔ toPermAlgebra α ∈ cubeElementSpan F m t := by
  constructor
  · intro hK
    apply toPermAlgebra_mem_cubeElementSpan
    exact lowMarginKernel_le_cubeSpan ht hK
  · intro hmem
    have hcube : permFunEquiv F m (toPermAlgebra α) ∈ cubeSpan F m t :=
      permFunEquiv_mem_cubeSpan hmem
    have hfun : permFunEquiv F m (toPermAlgebra α) = α := by
      exact LinearEquiv.apply_symm_apply (permFunEquiv F m) α
    rw [hfun] at hcube
    exact cubeSpan_le_lowMarginKernel hcube

end Zpd.PaperM2.GroupAlgebra
