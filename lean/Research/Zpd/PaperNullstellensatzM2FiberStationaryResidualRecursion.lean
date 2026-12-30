import Research.Zpd.PaperNullstellensatzM2FiberStationaryProperSupport

/- Named arithmetic certificates have an explicit terminal `done`. -/
set_option linter.unusedTactic false

/-!
# Exact residual recursion for stationary ratio fibers

For a proper target support, the source-support deficiency is exactly the
zero-ratio fiber.  Subtracting the `lam`-residual translates every ratio fiber
and makes the old `lam`-fiber the new zero fiber.  Consequently fiber
stationarity is the assertion that the zero fiber is a largest fiber, and a
residual is stationary exactly when it is taken at a largest fiber.

Choosing a largest occurring fiber therefore gives a one-residual stationary
normal form.  Its target support does not increase, and it decreases strictly
exactly when the original pair was not stationary.  This is an exact support
normalization, not a proof of proportionality: the `17/16` case remains the
special case in which every occurring fiber is a singleton.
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

/-- Iterating residuals adds their scalars. -/
theorem residual_residual {m : ℕ} (α δ : Equiv.Perm (Fin m) → F)
    (lam mu : F) :
    residual α (residual α δ lam) mu = residual α δ (lam + mu) := by
  funext σ
  change δ σ - lam * α σ - mu * α σ = δ σ - (lam + mu) * α σ
  ring

/-- Residuals translate ratio fibers by exactly their scalar. -/
theorem sourceRatioFiber_residual {m : ℕ} (α δ : Equiv.Perm (Fin m) → F)
    (lam mu : F) :
    sourceRatioFiber α (residual α δ lam) mu =
      sourceRatioFiber α δ (lam + mu) := by
  ext σ
  constructor
  · intro hσ
    obtain ⟨hσsource, heq⟩ := Finset.mem_filter.mp hσ
    apply Finset.mem_filter.mpr
    refine ⟨hσsource, ?_⟩
    change δ σ - lam * α σ = mu * α σ at heq
    calc
      δ σ = (δ σ - lam * α σ) + lam * α σ := (sub_add_cancel _ _).symm
      _ = mu * α σ + lam * α σ := by rw [heq]
      _ = (lam + mu) * α σ := by ring
  · intro hσ
    obtain ⟨hσsource, heq⟩ := Finset.mem_filter.mp hσ
    apply Finset.mem_filter.mpr
    refine ⟨hσsource, ?_⟩
    change δ σ - lam * α σ = mu * α σ
    calc
      δ σ - lam * α σ = (lam + mu) * α σ - lam * α σ := by rw [heq]
      _ = mu * α σ := by ring

/-- Residuals translate the whole finite set of occurring ratio colors. -/
theorem ratioColors_residual {m : ℕ} (α δ : Equiv.Perm (Fin m) → F)
    (lam : F) :
    ratioColors α (residual α δ lam) =
      (ratioColors α δ).image (fun c => c - lam) := by
  rw [ratioColors, ratioColors, Finset.image_image]
  apply Finset.image_congr
  intro σ hσ
  have hα : α σ ≠ 0 := mem_wordSupport.mp hσ
  change (δ σ - lam * α σ) / α σ = δ σ / α σ - lam
  apply (div_eq_iff hα).mpr
  rw [sub_mul, div_mul_cancel₀ (δ σ) hα]

/-- Residuals preserve the exact number of occurring ratio colors. -/
theorem card_ratioColors_residual {m : ℕ} (α δ : Equiv.Perm (Fin m) → F)
    (lam : F) :
    (ratioColors α (residual α δ lam)).card = (ratioColors α δ).card := by
  rw [ratioColors_residual]
  apply Finset.card_image_of_injective
  intro a b hab
  change a - lam = b - lam at hab
  calc
    a = (a - lam) + lam := (sub_add_cancel _ _).symm
    _ = (b - lam) + lam := by rw [hab]
    _ = b := sub_add_cancel _ _

/-- The zero-ratio fiber is exactly the source support omitted by the target. -/
theorem sourceRatioFiber_zero {m : ℕ} (α δ : Equiv.Perm (Fin m) → F) :
    sourceRatioFiber α δ 0 = wordSupport α \ wordSupport δ := by
  ext σ
  constructor
  · intro hσ
    obtain ⟨hσsource, heq⟩ := Finset.mem_filter.mp hσ
    have hδzero : δ σ = 0 := by
      calc
        δ σ = 0 * α σ := heq
        _ = 0 := zero_mul _
    apply Finset.mem_sdiff.mpr
    refine ⟨hσsource, ?_⟩
    intro hδmem
    exact (mem_wordSupport.mp hδmem) hδzero
  · intro hσ
    obtain ⟨hσsource, hδnot⟩ := Finset.mem_sdiff.mp hσ
    have hδzero : δ σ = 0 := by
      by_contra hne
      exact hδnot (mem_wordSupport.mpr hne)
    apply Finset.mem_filter.mpr
    refine ⟨hσsource, ?_⟩
    calc
      δ σ = 0 := hδzero
      _ = 0 * α σ := (zero_mul _).symm

/-- Fiber stationarity is precisely maximality of the zero-ratio fiber. -/
theorem fiberStationary_iff_zero_fiber_maximal {m : ℕ}
    (α δ : Equiv.Perm (Fin m) → F) :
    FiberStationary α δ ↔
      ∀ lam : F, (sourceRatioFiber α δ lam).card ≤
        (sourceRatioFiber α δ 0).card := by
  constructor
  · intro hstat lam
    rw [sourceRatioFiber_zero]
    exact hstat lam
  · intro hmax
    unfold FiberStationary
    intro lam
    rw [← sourceRatioFiber_zero]
    exact hmax lam

/-- The proper-support deficiency after a residual is its selected fiber. -/
theorem source_sdiff_support_residual {m d : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    {α δ : Equiv.Perm (Fin m) → F} (hP : PartitionProp α δ d) (lam : F) :
    wordSupport α \ wordSupport (residual α δ lam) =
      sourceRatioFiber α δ lam := by
  rw [wordSupport_residual_eq_sdiff_sourceRatioFiber hd hsource hP lam]
  exact Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)

/-- A residual is fiber-stationary exactly when its selected old fiber has
maximum cardinality among all old ratio fibers. -/
theorem fiberStationary_residual_iff_fiber_maximal {m : ℕ}
    {α δ : Equiv.Perm (Fin m) → F} (lam : F) :
    FiberStationary α (residual α δ lam) ↔
      ∀ nu : F, (sourceRatioFiber α δ nu).card ≤
        (sourceRatioFiber α δ lam).card := by
  rw [fiberStationary_iff_zero_fiber_maximal]
  constructor
  · intro hmax nu
    have hshift := hmax (nu - lam)
    rw [sourceRatioFiber_residual, sourceRatioFiber_residual] at hshift
    have hleft : lam + (nu - lam) = nu := by ring
    have hright : lam + 0 = lam := by ring
    rw [hleft, hright] at hshift
    exact hshift
  · intro hmax mu
    rw [sourceRatioFiber_residual, sourceRatioFiber_residual]
    have hright : lam + 0 = lam := by ring
    rw [hright]
    exact hmax (lam + mu)

/-- A nonempty ratio fiber determines an occurring ratio color. -/
theorem mem_ratioColors_of_fiber_nonempty {m : ℕ}
    {α δ : Equiv.Perm (Fin m) → F} {lam : F}
    (hfiber : (sourceRatioFiber α δ lam).Nonempty) :
    lam ∈ ratioColors α δ := by
  obtain ⟨σ, hσ⟩ := hfiber
  obtain ⟨hσsource, heq⟩ := Finset.mem_filter.mp hσ
  rw [ratioColors]
  apply Finset.mem_image.mpr
  refine ⟨σ, hσsource, ?_⟩
  exact (div_eq_iff (mem_wordSupport.mp hσsource)).mpr heq

/-- Every occurring ratio color has a nonempty source ratio fiber. -/
theorem fiber_nonempty_of_mem_ratioColors {m : ℕ}
    {α δ : Equiv.Perm (Fin m) → F} {lam : F}
    (hlam : lam ∈ ratioColors α δ) :
    (sourceRatioFiber α δ lam).Nonempty := by
  rw [ratioColors] at hlam
  obtain ⟨σ, hσsource, hratio⟩ := Finset.mem_image.mp hlam
  refine ⟨σ, Finset.mem_filter.mpr ⟨hσsource, ?_⟩⟩
  exact (div_eq_iff (mem_wordSupport.mp hσsource)).mp hratio

/-- A scalar which is not an occurring ratio color has empty ratio fiber. -/
theorem fiber_eq_empty_of_notMem_ratioColors {m : ℕ}
    {α δ : Equiv.Perm (Fin m) → F} {lam : F}
    (hlam : lam ∉ ratioColors α δ) :
    sourceRatioFiber α δ lam = ∅ := by
  by_contra hne
  have hfiber : (sourceRatioFiber α δ lam).Nonempty :=
    Finset.ne_empty_iff_nonempty.mp hne
  exact hlam (mem_ratioColors_of_fiber_nonempty hfiber)

/-- Proper target support makes zero an occurring ratio color. -/
theorem zero_mem_ratioColors_of_proper {m : ℕ}
    {α δ : Equiv.Perm (Fin m) → F}
    (hproper : wordSupport δ ⊂ wordSupport α) :
    0 ∈ ratioColors α δ := by
  apply mem_ratioColors_of_fiber_nonempty
  rw [sourceRatioFiber_zero]
  have hnotSubset : ¬ wordSupport α ⊆ wordSupport δ := hproper.2
  obtain ⟨σ, hσsource, hσtarget⟩ := Finset.not_subset.mp hnotSubset
  exact ⟨σ, Finset.mem_sdiff.mpr ⟨hσsource, hσtarget⟩⟩

/-- A residual at an occurring ratio color has proper source support. -/
theorem wordSupport_residual_ssubset_of_fiber_nonempty {m d : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    {α δ : Equiv.Perm (Fin m) → F} (hP : PartitionProp α δ d)
    {lam : F} (hfiber : (sourceRatioFiber α δ lam).Nonempty) :
    wordSupport (residual α δ lam) ⊂ wordSupport α := by
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · rw [wordSupport_residual_eq_sdiff_sourceRatioFiber hd hsource hP lam]
    exact Finset.sdiff_subset
  · intro heq
    obtain ⟨σ, hσ⟩ := hfiber
    obtain ⟨hσsource, hσratio⟩ := Finset.mem_filter.mp hσ
    have hσres : residual α δ lam σ = 0 := sub_eq_zero.mpr hσratio
    have hσmem : σ ∈ wordSupport (residual α δ lam) := by
      rw [heq]
      exact hσsource
    exact (mem_wordSupport.mp hσmem) hσres

/-- **One-residual stationary normalization.**  Choose a largest occurring
ratio fiber.  The corresponding residual is proper and stationary, with no
increase in target support.  Support strictly decreases if the original pair
was not stationary, and is unchanged if it was stationary.  Non-proportionality
is preserved, so this is an exact normal form rather than a closure claim. -/
theorem exists_fiberStationary_residual_normalization {m d : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    {α δ : Equiv.Perm (Fin m) → F} (hP : PartitionProp α δ d)
    (hproper : wordSupport δ ⊂ wordSupport α)
    (hnot : ¬ ∃ c : F, δ = c • α) :
    ∃ (γ : Equiv.Perm (Fin m) → F) (lam : F),
      γ = residual α δ lam ∧ γ ≠ 0 ∧
      wordSupport γ ⊂ wordSupport α ∧ FiberStationary α γ ∧
      (wordSupport γ).card ≤ (wordSupport δ).card ∧
      (¬ FiberStationary α δ →
        (wordSupport γ).card < (wordSupport δ).card) ∧
      (FiberStationary α δ →
        (wordSupport γ).card = (wordSupport δ).card) ∧
      ¬ ∃ mu : F, γ = mu • α := by
  have hzeroColor : 0 ∈ ratioColors α δ := zero_mem_ratioColors_of_proper hproper
  obtain ⟨lam, hlamColor, hmaxColor⟩ :=
    Finset.exists_max_image (ratioColors α δ)
      (fun a => (sourceRatioFiber α δ a).card) ⟨0, hzeroColor⟩
  have hmax : ∀ nu : F, (sourceRatioFiber α δ nu).card ≤
      (sourceRatioFiber α δ lam).card := by
    intro nu
    by_cases hnu : nu ∈ ratioColors α δ
    · exact hmaxColor nu hnu
    · have hempty : sourceRatioFiber α δ nu = ∅ :=
        fiber_eq_empty_of_notMem_ratioColors hnu
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  have hfiber : (sourceRatioFiber α δ lam).Nonempty :=
    fiber_nonempty_of_mem_ratioColors hlamColor
  let γ : Equiv.Perm (Fin m) → F := residual α δ lam
  have hγstat : FiberStationary α γ := by
    dsimp only [γ]
    exact (fiberStationary_residual_iff_fiber_maximal lam).mpr hmax
  have hγproper : wordSupport γ ⊂ wordSupport α := by
    dsimp only [γ]
    exact wordSupport_residual_ssubset_of_fiber_nonempty hd hsource hP hfiber
  have hcount := card_sourceRatioFiber_add_card_residual hd hsource hP lam
  have hcompl := Finset.card_sdiff_add_card_eq_card hproper.1
  have hzeroMax := hmax 0
  rw [sourceRatioFiber_zero] at hzeroMax
  have hcardle : (wordSupport γ).card ≤ (wordSupport δ).card := by
    dsimp only [γ]
    omega; done
  have hcardlt : ¬ FiberStationary α δ →
      (wordSupport γ).card < (wordSupport δ).card := by
    intro hnstat
    unfold FiberStationary at hnstat
    push Not at hnstat
    obtain ⟨nu, hnu⟩ := hnstat
    have hnumax := hmax nu
    dsimp only [γ]
    omega; done
  have hcardeq : FiberStationary α δ →
      (wordSupport γ).card = (wordSupport δ).card := by
    intro hstat
    have hlammac := hstat lam
    dsimp only [γ]
    omega; done
  have hγne : γ ≠ 0 := by
    dsimp only [γ]
    exact residual_ne_zero_of_not_exists_smul lam hnot
  have hγnot : ¬ ∃ mu : F, γ = mu • α := by
    dsimp only [γ]
    exact residual_not_exists_smul_of_not_exists_smul lam hnot
  exact ⟨γ, lam, rfl, hγne, hγproper, hγstat, hcardle,
    hcardlt, hcardeq, hγnot⟩

/-- At the sharp `17/16` endpoint every residual at an occurring ratio is
stationary.  Indeed every occurring fiber and the zero fiber are singletons,
so every occurring fiber is maximal.  This strengthens the support-stagnation
normal form without asserting proportionality or support descent. -/
theorem fiberStationary_residual_of_seventeen_sixteen {q : ℕ} (hq : 2 ≤ q)
    {α δ : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α δ (q + 2)) (hK : LowMarginKernel α 4)
    (hproper : wordSupport δ ⊂ wordSupport α)
    (htarget : (wordSupport δ).card = 16)
    (hsource : (wordSupport α).card = 17)
    (hnot : ¬ ∃ c : F, δ = c • α) {lam : F}
    (hfiber : (sourceRatioFiber α δ lam).Nonempty) :
    FiberStationary α (residual α δ lam) := by
  have hstat : FiberStationary α δ :=
    fiberStationary_of_seventeen_sixteen hq hP hK hproper htarget hsource hnot
  apply (fiberStationary_residual_iff_fiber_maximal lam).mpr
  intro nu
  have hnu := hstat nu
  have hlam := hstat lam
  have hcompl := Finset.card_sdiff_add_card_eq_card hproper.1
  have hdeficiency : (wordSupport α \ wordSupport δ).card = 1 := by
    omega; done
  rw [hdeficiency] at hnu hlam
  have hfiberpos : 0 < (sourceRatioFiber α δ lam).card :=
    Finset.card_pos.mpr hfiber
  omega; done

/-- Zero-total depth-four form of the one-residual stationary normalization.
All forward induction interfaces are retained, and the strict/equal support
alternative is exactly the original nonstationary/stationary alternative. -/
theorem exists_zeroTotal_fiberStationary_residual_normalization {m d : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3) (ht : 4 ≤ d)
    {α δ : Equiv.Perm (Fin m) → F} (hP : PartitionProp α δ d)
    (hK : LowMarginKernel α 4)
    (hsumα : (∑ σ, α σ) = 0) (hsumδ : (∑ σ, δ σ) = 0)
    (hproper : wordSupport δ ⊂ wordSupport α)
    (hnot : ¬ ∃ c : F, δ = c • α) :
    ∃ (γ : Equiv.Perm (Fin m) → F) (lam : F),
      γ = residual α δ lam ∧ γ ≠ 0 ∧
      wordSupport γ ⊂ wordSupport α ∧ FiberStationary α γ ∧
      (wordSupport γ).card ≤ (wordSupport δ).card ∧
      (¬ FiberStationary α δ →
        (wordSupport γ).card < (wordSupport δ).card) ∧
      (FiberStationary α δ →
        (wordSupport γ).card = (wordSupport δ).card) ∧
      (∑ σ, γ σ) = 0 ∧ LowMarginKernel γ 4 ∧ PartitionProp α γ d ∧
      ¬ ∃ mu : F, γ = mu • α := by
  obtain ⟨γ, lam, hγdef, hγne, hγproper, hγstat, hcardle,
    hcardlt, hcardeq, hγnot⟩ :=
    exists_fiberStationary_residual_normalization
      hd hsource hP hproper hnot
  have hsumγ : (∑ σ, γ σ) = 0 := by
    rw [hγdef, PartitionKernel.sum_residual, hsumα, hsumδ]
    ring
  have hKγ : LowMarginKernel γ 4 := by
    rw [hγdef]
    exact Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
      ht hP hK lam
  have hPγ : PartitionProp α γ d := by
    rw [hγdef]
    exact partitionProp_residual hP lam
  exact ⟨γ, lam, hγdef, hγne, hγproper, hγstat, hcardle,
    hcardlt, hcardeq, hsumγ, hKγ, hPγ, hγnot⟩

end Zpd.PaperM2.FiberStationaryResidualRecursion
