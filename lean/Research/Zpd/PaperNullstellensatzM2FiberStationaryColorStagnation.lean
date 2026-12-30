import Research.Zpd.PaperNullstellensatzM2FiberStationaryResidualRecursion

/- Named arithmetic certificates have an explicit terminal `done`. -/
set_option linter.unusedTactic false

/-!
# Exact ratio-color stagnation at the seventeen/sixteen endpoint

A fiber-stationary pair whose proper-support deficiency is one has injective
pointwise ratios on the source support.  Hence its number of occurring ratio
colors is exactly its source-support cardinality.  At the proved `17/16`
endpoint this gives seventeen colors, both before and after every residual.
This is an exact color normal form; it does not assert support descent or
proportionality.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FiberStationaryResidualRecursion

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.SupportFiberAudit
open Zpd.PaperM2.GlobalRatioAssembly
open Zpd.PaperM2.FiberStationaryProperSupport

universe u

variable {F : Type u} [Field F]

/-- Deficiency one and fiber stationarity make the pointwise ratio injective
on source support, so the number of ratio colors equals the support size. -/
theorem card_ratioColors_eq_support_of_fiberStationary_of_deficiency_eq_one
    {m : ℕ} (α δ : Equiv.Perm (Fin m) → F)
    (hstat : FiberStationary α δ)
    (hdef : (wordSupport α \ wordSupport δ).card = 1) :
    (ratioColors α δ).card = (wordSupport α).card := by
  rw [ratioColors]
  apply Finset.card_image_of_injOn
  intro σ hσ τ hτ hratio
  change δ σ / α σ = δ τ / α τ at hratio
  have hσne : α σ ≠ 0 := mem_wordSupport.mp hσ
  have hτne : α τ ≠ 0 := mem_wordSupport.mp hτ
  let lam : F := δ σ / α σ
  have hσeq : δ σ = lam * α σ := by
    dsimp only [lam]
    exact (div_mul_cancel₀ (δ σ) hσne).symm
  have hτeq : δ τ = lam * α τ := by
    calc
      δ τ = (δ τ / α τ) * α τ := (div_mul_cancel₀ (δ τ) hτne).symm
      _ = lam * α τ := by rw [← hratio]
  have hσfiber : σ ∈ sourceRatioFiber α δ lam :=
    Finset.mem_filter.mpr ⟨hσ, hσeq⟩
  have hτfiber : τ ∈ sourceRatioFiber α δ lam :=
    Finset.mem_filter.mpr ⟨hτ, hτeq⟩
  have hfiberle : (sourceRatioFiber α δ lam).card ≤ 1 := by
    rw [← hdef]
    exact hstat lam
  exact Finset.card_le_one.mp hfiberle σ hσfiber τ hτfiber

/-- Under deficiency-one stationarity, every occurring ratio color has a
singleton source fiber. -/
theorem card_sourceRatioFiber_eq_one_of_mem_ratioColors_of_deficiency_eq_one
    {m : ℕ} {α δ : Equiv.Perm (Fin m) → F}
    (hstat : FiberStationary α δ)
    (hdef : (wordSupport α \ wordSupport δ).card = 1)
    {lam : F} (hlam : lam ∈ ratioColors α δ) :
    (sourceRatioFiber α δ lam).card = 1 := by
  have hfiber : (sourceRatioFiber α δ lam).Nonempty :=
    fiber_nonempty_of_mem_ratioColors hlam
  have hpos : 0 < (sourceRatioFiber α δ lam).card :=
    Finset.card_pos.mpr hfiber
  have hle : (sourceRatioFiber α δ lam).card ≤ 1 := by
    rw [← hdef]
    exact hstat lam
  exact Nat.le_antisymm hle hpos

/-- At the sharp `17/16` endpoint, exactly seventeen ratio colors occur and
every occurring ratio fiber is a singleton. -/
theorem seventeen_ratioColors_and_singleton_fibers_of_seventeen_sixteen
    {q : ℕ} (hq : 2 ≤ q)
    {α δ : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α δ (q + 2)) (hK : LowMarginKernel α 4)
    (hproper : wordSupport δ ⊂ wordSupport α)
    (htarget : (wordSupport δ).card = 16)
    (hsource : (wordSupport α).card = 17)
    (hnot : ¬ ∃ c : F, δ = c • α) :
    (ratioColors α δ).card = 17 ∧
      ∀ lam ∈ ratioColors α δ, (sourceRatioFiber α δ lam).card = 1 := by
  have hstat : FiberStationary α δ :=
    fiberStationary_of_seventeen_sixteen
      hq hP hK hproper htarget hsource hnot
  have hcompl := Finset.card_sdiff_add_card_eq_card hproper.1
  have hdef : (wordSupport α \ wordSupport δ).card = 1 := by
    omega; done
  have hcolors : (ratioColors α δ).card = 17 :=
    (card_ratioColors_eq_support_of_fiberStationary_of_deficiency_eq_one
      α δ hstat hdef).trans hsource
  refine ⟨hcolors, ?_⟩
  intro lam hlam
  exact card_sourceRatioFiber_eq_one_of_mem_ratioColors_of_deficiency_eq_one
    hstat hdef hlam

/-- Residual recursion preserves the exact seventeen-color normal form at the
`17/16` endpoint.  No nonemptiness of the selected fiber is needed for this
color-cardinality statement. -/
theorem card_ratioColors_residual_eq_seventeen_of_seventeen_sixteen
    {q : ℕ} (hq : 2 ≤ q)
    {α δ : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α δ (q + 2)) (hK : LowMarginKernel α 4)
    (hproper : wordSupport δ ⊂ wordSupport α)
    (htarget : (wordSupport δ).card = 16)
    (hsource : (wordSupport α).card = 17)
    (hnot : ¬ ∃ c : F, δ = c • α) (lam : F) :
    (ratioColors α (residual α δ lam)).card = 17 := by
  rw [card_ratioColors_residual]
  exact (seventeen_ratioColors_and_singleton_fibers_of_seventeen_sixteen
    hq hP hK hproper htarget hsource hnot).1

end Zpd.PaperM2.FiberStationaryResidualRecursion
