import Research.Zpd.PaperNullstellensatzM2Q6QuadraticColor

/-!
# First-moment color projectors for three ratio colors

P146's quadratic residuals separate the three ratio colors in the second
moments `α^2` and `α * β`. Dividing the same numerator by the source
coefficient gives a stronger, first-moment separation. With the nonzero
Vandermonde factor normalized away, the projector at `r` is exactly `α` on
the `r`-color and zero on the other two colors. Division by zero is safe:
source-zero words project to zero.

Consequently the source and target themselves, and their arbitrary staircase
block sums, have exact three-color decompositions. We also record a small
`ZMod 7` obstruction showing that these first-moment equations and the P146
second-moment equations still do not imply aggregate noncancellation. The
obstruction is only a three-color algebraic model, not a model of the full
q=6 tripartite configuration or a counterexample to the source theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6FirstMomentColor

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.CubeFiltration

universe u v
variable {F : Type u} [Field F]

/-- The unnormalized quadratic numerator on an arbitrary coefficient index
type. On a word of ratio `r`, its value is `(r-a)*(r-b)*α^2`. -/
def colorNumerator {ι : Type v} (α β : ι → F) (a b : F) : ι → F :=
  fun i => (β i - a * α i) * (β i - b * α i)

/-- The normalized first-moment projector onto the `r`-color. The factor
`((r-a)*(r-b))⁻¹` removes the Vandermonde scalar and division by `α` lowers
the quadratic numerator to a first-moment coefficient. -/
noncomputable def colorProjection {ι : Type v} (α β : ι → F) (r a b : F) :
    ι → F := fun i =>
  ((r - a) * (r - b))⁻¹ * (colorNumerator α β a b i / α i)

/-- Evaluate the quadratic numerator at one specified pointwise ratio. -/
lemma colorNumerator_apply_of_ratio {ι : Type v} {α β : ι → F}
    {i : ι} {r a b : F} (hratio : β i = r * α i) :
    colorNumerator α β a b i = (r - a) * (r - b) * (α i) ^ 2 := by
  unfold colorNumerator
  rw [hratio]
  ring

/-- On permutation coefficients, `colorNumerator` is literally P146's
`quadResidual`; no new coefficient operation is hidden by the generic
interface. -/
lemma colorNumerator_perm_eq_quadResidual {m : ℕ}
    (α β : Equiv.Perm (Fin m) → F) (a b : F) :
    colorNumerator α β a b = Q6QuadraticColor.quadResidual α β a b := by
  funext σ
  rfl

/-- At its own ratio, the normalized projector returns the source
coefficient, including when that coefficient is zero. -/
lemma colorProjection_apply_of_ratio_self {ι : Type v} {α β : ι → F}
    {i : ι} {r a b : F} (hratio : β i = r * α i)
    (hra : r ≠ a) (hrb : r ≠ b) :
    colorProjection α β r a b i = α i := by
  unfold colorProjection
  rw [colorNumerator_apply_of_ratio hratio]
  have hra' : r - a ≠ 0 := sub_ne_zero.mpr hra
  have hrb' : r - b ≠ 0 := sub_ne_zero.mpr hrb
  have hgap : (r - a) * (r - b) ≠ 0 := mul_ne_zero hra' hrb'
  by_cases hα : α i = 0
  · rw [hα]
    ring
  · have hdiv : (r - a) * (r - b) * (α i) ^ 2 / α i =
        (r - a) * (r - b) * α i := by
      apply (div_eq_iff hα).mpr
      ring
    rw [hdiv, ← mul_assoc, inv_mul_cancel₀ hgap, one_mul]

/-- At the first subtracted ratio, the normalized projector vanishes. -/
lemma colorProjection_apply_of_ratio_left {ι : Type v} {α β : ι → F}
    {i : ι} {r a b : F} (hratio : β i = a * α i) :
    colorProjection α β r a b i = 0 := by
  unfold colorProjection
  rw [colorNumerator_apply_of_ratio hratio]
  ring

/-- At the second subtracted ratio, the normalized projector vanishes. -/
lemma colorProjection_apply_of_ratio_right {ι : Type v} {α β : ι → F}
    {i : ι} {r a b : F} (hratio : β i = b * α i) :
    colorProjection α β r a b i = 0 := by
  unfold colorProjection
  rw [colorNumerator_apply_of_ratio hratio]
  ring

/-- Among three ratio colors, nonvanishing of the normalized `r`-projector is
exactly nonvanishing of the source together with membership in the `r`-color. -/
theorem colorProjection_ne_zero_iff_of_threeRatios {ι : Type v} {α β : ι → F}
    {r a b : F}
    (hcolors : ∀ i, β i = r * α i ∨ β i = a * α i ∨ β i = b * α i)
    (hra : r ≠ a) (hrb : r ≠ b) (i : ι) :
    colorProjection α β r a b i ≠ 0 ↔ α i ≠ 0 ∧ β i = r * α i := by
  constructor
  · intro hp
    have hα : α i ≠ 0 := by
      intro hzero
      apply hp
      unfold colorProjection
      rw [hzero, div_zero, mul_zero]
    have hr : β i = r * α i := by
      rcases hcolors i with hr | hr | hr
      · exact hr
      · exfalso
        apply hp
        exact colorProjection_apply_of_ratio_left hr
      · exfalso
        apply hp
        exact colorProjection_apply_of_ratio_right hr
    exact ⟨hα, hr⟩
  · rintro ⟨hα, hr⟩
    rw [colorProjection_apply_of_ratio_self hr hra hrb]
    exact hα

/-- **First-moment source decomposition.** The three cyclic normalized
projectors add to the source coefficient, not merely to its square. -/
theorem source_eq_sum_colorProjection_of_threeRatios {ι : Type v} {α β : ι → F}
    {r a b : F}
    (hcolors : ∀ i, β i = r * α i ∨ β i = a * α i ∨ β i = b * α i)
    (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b) (i : ι) :
    α i = colorProjection α β r a b i + colorProjection α β a r b i +
      colorProjection α β b r a i := by
  rcases hcolors i with hr | hr | hr
  · rw [colorProjection_apply_of_ratio_self hr hra hrb,
      colorProjection_apply_of_ratio_left hr,
      colorProjection_apply_of_ratio_left hr]
    ring
  · rw [colorProjection_apply_of_ratio_left hr,
      colorProjection_apply_of_ratio_self hr hra.symm hab,
      colorProjection_apply_of_ratio_right hr]
    ring
  · rw [colorProjection_apply_of_ratio_right hr,
      colorProjection_apply_of_ratio_right hr,
      colorProjection_apply_of_ratio_self hr hrb.symm hab.symm]
    ring

/-- **First-moment target decomposition.** Each source color contributes
with its own scalar, so the target is the corresponding weighted sum. -/
theorem target_eq_weightedSum_colorProjection_of_threeRatios
    {ι : Type v} {α β : ι → F} {r a b : F}
    (hcolors : ∀ i, β i = r * α i ∨ β i = a * α i ∨ β i = b * α i)
    (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b) (i : ι) :
    β i = r * colorProjection α β r a b i +
      a * colorProjection α β a r b i + b * colorProjection α β b r a i := by
  rcases hcolors i with hr | hr | hr
  · rw [colorProjection_apply_of_ratio_self hr hra hrb,
      colorProjection_apply_of_ratio_left hr,
      colorProjection_apply_of_ratio_left hr, hr]
    ring
  · rw [colorProjection_apply_of_ratio_left hr,
      colorProjection_apply_of_ratio_self hr hra.symm hab,
      colorProjection_apply_of_ratio_right hr, hr]
    ring
  · rw [colorProjection_apply_of_ratio_right hr,
      colorProjection_apply_of_ratio_right hr,
      colorProjection_apply_of_ratio_self hr hrb.symm hab.symm, hr]
    ring

/-- Arbitrary staircase block sums preserve the first-moment source color
decomposition. -/
theorem partSum_source_eq_sum_colorProjection_of_threeRatios {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {r a b : F}
    (hcolors : ∀ σ, β σ = r * α σ ∨ β σ = a * α σ ∨ β σ = b * α σ)
    (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum α U σ = partSum (colorProjection α β r a b) U σ +
      partSum (colorProjection α β a r b) U σ +
      partSum (colorProjection α β b r a) U σ := by
  have hfun : α = colorProjection α β r a b + colorProjection α β a r b +
      colorProjection α β b r a := by
    funext τ
    simp only [Pi.add_apply]
    exact source_eq_sum_colorProjection_of_threeRatios hcolors hra hrb hab τ
  calc
    partSum α U σ = partSum (colorProjection α β r a b +
        colorProjection α β a r b + colorProjection α β b r a) U σ :=
      congrArg (fun γ : Equiv.Perm (Fin m) → F => partSum γ U σ) hfun
    _ = _ := by rw [partSum_add, partSum_add]

/-- Arbitrary staircase block sums also preserve the scalar-weighted target
color decomposition. -/
theorem partSum_target_eq_weightedSum_colorProjection_of_threeRatios {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {r a b : F}
    (hcolors : ∀ σ, β σ = r * α σ ∨ β σ = a * α σ ∨ β σ = b * α σ)
    (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum β U σ = r * partSum (colorProjection α β r a b) U σ +
      a * partSum (colorProjection α β a r b) U σ +
      b * partSum (colorProjection α β b r a) U σ := by
  have hfun : β = r • colorProjection α β r a b +
      a • colorProjection α β a r b + b • colorProjection α β b r a := by
    funext τ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact target_eq_weightedSum_colorProjection_of_threeRatios
      hcolors hra hrb hab τ
  calc
    partSum β U σ = partSum (r • colorProjection α β r a b +
        a • colorProjection α β a r b + b • colorProjection α β b r a) U σ :=
      congrArg (fun γ : Equiv.Perm (Fin m) → F => partSum γ U σ) hfun
    _ = _ := by
      rw [partSum_add, partSum_add, partSum_smul, partSum_smul, partSum_smul]

/-- **Asymmetric block relation.** If a staircase block has local scalar
`lam`, the three scalar-gap-weighted color sums cancel. Unlike P146's
second-moment sums, this is a relation between the source's first-moment color
components themselves. -/
theorem weighted_colorProjection_partSum_eq_zero_of_scalar {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {r a b lam : F}
    (hcolors : ∀ σ, β σ = r * α σ ∨ β σ = a * α σ ∨ β σ = b * α σ)
    (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b)
    {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hscalar : partSum β U σ = lam * partSum α U σ) :
    (r - lam) * partSum (colorProjection α β r a b) U σ +
      (a - lam) * partSum (colorProjection α β a r b) U σ +
      (b - lam) * partSum (colorProjection α β b r a) U σ = 0 := by
  have hsource := partSum_source_eq_sum_colorProjection_of_threeRatios
    hcolors hra hrb hab U σ
  have htarget := partSum_target_eq_weightedSum_colorProjection_of_threeRatios
    hcolors hra hrb hab U σ
  calc
    (r - lam) * partSum (colorProjection α β r a b) U σ +
        (a - lam) * partSum (colorProjection α β a r b) U σ +
        (b - lam) * partSum (colorProjection α β b r a) U σ =
        partSum β U σ - lam * partSum α U σ := by
      rw [htarget, hsource]
      ring
    _ = 0 := by rw [hscalar, sub_self]

/-- Every source-supported isolated word detects its normalized color
projector on the same label set. -/
theorem detected_colorProjection_of_isolates {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {U : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)} {r a b : F}
    (hU : Isolates U σ) (hα : α σ ≠ 0) (hratio : β σ = r * α σ)
    (hra : r ≠ a) (hrb : r ≠ b) :
    Detected (colorProjection α β r a b) U := by
  refine ⟨σ, ?_⟩
  rw [partSum_of_singleton _ hU,
    colorProjection_apply_of_ratio_self hratio hra hrb]
  exact hα

/-- **Canonical q=6 first-moment equations.** In the tripartite
configuration, every staircase block has an exact source decomposition into
three normalized color sums and a target decomposition weighted by the three
local scalars. -/
theorem partSum_firstMoments_colorProjection_tripartite_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    (U : Finset (Fin 12)) (σ : Equiv.Perm (Fin 12)) :
    (partSum α U σ = partSum (colorProjection α β lamT lamV lamR) U σ +
      partSum (colorProjection α β lamV lamT lamR) U σ +
      partSum (colorProjection α β lamR lamT lamV) U σ) ∧
    (partSum β U σ =
      lamT * partSum (colorProjection α β lamT lamV lamR) U σ +
      lamV * partSum (colorProjection α β lamV lamT lamR) U σ +
      lamR * partSum (colorProjection α β lamR lamT lamV) U σ) := by
  have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  have hsource := partSum_source_eq_sum_colorProjection_of_threeRatios
    hcolors hne hRneT.symm hRneV.symm U σ
  have htarget := partSum_target_eq_weightedSum_colorProjection_of_threeRatios
    hcolors hne hRneT.symm hRneV.symm U σ
  exact ⟨hsource, htarget⟩

/-- **Two-color relation on the first q=6 minimal block.** The local scalar
`lamT` eliminates the `T`-projector's coefficient. Only the `V` and `R`
color sums remain, with unequal asymmetric weights. This does not assert
that either remaining sum vanishes. -/
theorem otherColors_partSum_eq_zero_on_T_tripartite_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    (σ : Equiv.Perm (Fin 12)) :
    (lamV - lamT) * partSum (colorProjection α β lamV lamT lamR) T σ +
      (lamR - lamT) * partSum (colorProjection α β lamR lamT lamV) T σ = 0 := by
  have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  have hrel := weighted_colorProjection_partSum_eq_zero_of_scalar
    hcolors hne hRneT.symm hRneV.symm (hT σ)
  rw [sub_self, zero_mul, zero_add] at hrel
  exact hrel

/-! ## A certified canonical-block noncancellation obstruction

The following six-word model over `ZMod 7` uses the three two-word fibers of
evaluation at zero in `S_3`. Its source values are `1,2,4` and its ratios are
`0,1,3`. The empty-label staircase block is the whole six-word block. All
three normalized color sums and all three unnormalized quadratic color sums
are nonzero there, yet the total source, target, and source-square `partSum`s
vanish. The pair even satisfies `PartitionProp ... ... 1` and is not globally
proportional.

This is a sharp obstruction to excluding cancellation from first- and
second-moment color identities alone. It has depth one and three labels, so it
does not model the q=6 tripartite hypotheses or contradict the source theorem.
-/

local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Source coefficients on the three two-word fibers of evaluation at zero. -/
def permAlpha (σ : Equiv.Perm (Fin 3)) : ZMod 7 :=
  if σ 0 = 0 then 1 else if σ 0 = 1 then 2 else 4

/-- Target coefficients with respective pointwise ratios `0,1,3`. -/
def permBeta (σ : Equiv.Perm (Fin 3)) : ZMod 7 :=
  if σ 0 = 0 then 0 else if σ 0 = 1 then 2 else 5

/-- A value in `Fin 3` other than zero and one is two. -/
lemma perm_eq_two_of_ne_zero_ne_one {σ : Equiv.Perm (Fin 3)}
    (h0 : σ 0 ≠ 0) (h1 : σ 0 ≠ 1) : σ 0 = 2 := by
  generalize hx : σ 0 = x
  fin_cases x
  · exact (h0 hx).elim
  · exact (h1 hx).elim
  · exact rfl

/-- The source value on the zero fiber is one. -/
lemma perm_alpha_eq_one {σ : Equiv.Perm (Fin 3)} (h0 : σ 0 = 0) :
    permAlpha σ = 1 := by
  unfold permAlpha
  exact ite_eq_left h0

/-- The source value on the one fiber is two. -/
lemma perm_alpha_eq_two {σ : Equiv.Perm (Fin 3)}
    (h0 : σ 0 ≠ 0) (h1 : σ 0 = 1) : permAlpha σ = 2 := by
  unfold permAlpha
  rw [ite_eq_right h0]
  exact ite_eq_left h1

/-- The source value on the two fiber is four. -/
lemma perm_alpha_eq_four {σ : Equiv.Perm (Fin 3)}
    (h0 : σ 0 ≠ 0) (h1 : σ 0 ≠ 1) : permAlpha σ = 4 := by
  unfold permAlpha
  rw [ite_eq_right h0]
  exact ite_eq_right h1

/-- A word known to lie in the zero fiber does not lie in the one fiber. -/
lemma perm_ne_one_of_eq_zero {σ : Equiv.Perm (Fin 3)} (h0 : σ 0 = 0) :
    σ 0 ≠ 1 := by
  intro h1
  have hbad : (0 : Fin 3) = 1 := h0.symm.trans h1
  exact (of_decide_eq_true rfl : (0 : Fin 3) ≠ 1) hbad

/-- A word known to lie in the zero fiber does not lie in the two fiber. -/
lemma perm_ne_two_of_eq_zero {σ : Equiv.Perm (Fin 3)} (h0 : σ 0 = 0) :
    σ 0 ≠ 2 := by
  intro h2
  have hbad : (0 : Fin 3) = 2 := h0.symm.trans h2
  exact (of_decide_eq_true rfl : (0 : Fin 3) ≠ 2) hbad

/-- A word known to lie in the one fiber does not lie in the two fiber. -/
lemma perm_ne_two_of_eq_one {σ : Equiv.Perm (Fin 3)} (h1 : σ 0 = 1) :
    σ 0 ≠ 2 := by
  intro h2
  have hbad : (1 : Fin 3) = 2 := h1.symm.trans h2
  exact (of_decide_eq_true rfl : (1 : Fin 3) ≠ 2) hbad

/-- The fiber over zero has ratio zero. -/
lemma perm_ratio_zero {σ : Equiv.Perm (Fin 3)} (h0 : σ 0 = 0) :
    permBeta σ = 0 * permAlpha σ := by
  calc
    permBeta σ = 0 := by
      unfold permBeta
      exact ite_eq_left h0
    _ = 0 * permAlpha σ := by rw [zero_mul]

/-- The fiber over one has ratio one. -/
lemma perm_ratio_one {σ : Equiv.Perm (Fin 3)}
    (h0 : σ 0 ≠ 0) (h1 : σ 0 = 1) : permBeta σ = 1 * permAlpha σ := by
  calc
    permBeta σ = 2 := by
      unfold permBeta
      rw [ite_eq_right h0]
      exact ite_eq_left h1
    _ = 1 * permAlpha σ := by rw [perm_alpha_eq_two h0 h1, one_mul]

/-- The fiber over two has ratio three. -/
lemma perm_ratio_three {σ : Equiv.Perm (Fin 3)}
    (h0 : σ 0 ≠ 0) (h1 : σ 0 ≠ 1) : permBeta σ = 3 * permAlpha σ := by
  calc
    permBeta σ = 5 := by
      unfold permBeta
      rw [ite_eq_right h0]
      exact ite_eq_right h1
    _ = 3 * permAlpha σ := by
      rw [perm_alpha_eq_four h0 h1]
      exact of_decide_eq_true rfl

/-- Every permutation has one of the three ratio colors. -/
lemma perm_colors (σ : Equiv.Perm (Fin 3)) :
    permBeta σ = 0 * permAlpha σ ∨ permBeta σ = 1 * permAlpha σ ∨
      permBeta σ = 3 * permAlpha σ := by
  by_cases h0 : σ 0 = 0
  · exact Or.inl (perm_ratio_zero h0)
  · by_cases h1 : σ 0 = 1
    · exact Or.inr (Or.inl (perm_ratio_one h0 h1))
    · exact Or.inr (Or.inr (perm_ratio_three h0 h1))

/-- The three ratios are pairwise distinct. -/
lemma perm_distinct_ratios :
    (0 : ZMod 7) ≠ 1 ∧ (0 : ZMod 7) ≠ 3 ∧ (1 : ZMod 7) ≠ 3 := by
  exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- Each color occurs twice, so the full source sum is `2*(1+2+4)=0`. -/
lemma perm_sum_source : ∑ σ, permAlpha σ = 0 := by
  exact of_decide_eq_true rfl

/-- The full target sum likewise vanishes. -/
lemma perm_sum_target : ∑ σ, permBeta σ = 0 := by
  exact of_decide_eq_true rfl

/-- The full source-square sum is `2*(1+4+16)=0`. -/
lemma perm_sum_sourceSq : ∑ σ, (permAlpha σ) ^ 2 = 0 := by
  exact of_decide_eq_true rfl

/-- The normalized zero-color sum is two, not zero. -/
lemma perm_sum_projection_zero :
    ∑ σ, colorProjection permAlpha permBeta 0 1 3 σ = 2 := by
  have hfun : colorProjection permAlpha permBeta 0 1 3 =
      fun σ => if σ 0 = 0 then 1 else 0 := by
    funext σ
    by_cases h0 : σ 0 = 0
    · rw [colorProjection_apply_of_ratio_self (perm_ratio_zero h0)
        perm_distinct_ratios.1 perm_distinct_ratios.2.1, perm_alpha_eq_one h0]
      exact (ite_eq_left h0).symm
    · by_cases h1 : σ 0 = 1
      · rw [colorProjection_apply_of_ratio_left (perm_ratio_one h0 h1)]
        exact (ite_eq_right h0).symm
      · rw [colorProjection_apply_of_ratio_right (perm_ratio_three h0 h1)]
        exact (ite_eq_right h0).symm
  rw [hfun]
  exact of_decide_eq_true rfl

/-- The normalized one-color sum is four, not zero. -/
lemma perm_sum_projection_one :
    ∑ σ, colorProjection permAlpha permBeta 1 0 3 σ = 4 := by
  have hfun : colorProjection permAlpha permBeta 1 0 3 =
      fun σ => if σ 0 = 1 then 2 else 0 := by
    funext σ
    by_cases h0 : σ 0 = 0
    · rw [colorProjection_apply_of_ratio_left (perm_ratio_zero h0)]
      exact (ite_eq_right (perm_ne_one_of_eq_zero h0)).symm
    · by_cases h1 : σ 0 = 1
      · rw [colorProjection_apply_of_ratio_self (perm_ratio_one h0 h1)
          perm_distinct_ratios.1.symm perm_distinct_ratios.2.2,
          perm_alpha_eq_two h0 h1]
        exact (ite_eq_left h1).symm
      · rw [colorProjection_apply_of_ratio_right (perm_ratio_three h0 h1)]
        exact (ite_eq_right h1).symm
  rw [hfun]
  exact of_decide_eq_true rfl

/-- The normalized three-color sum is one, not zero. -/
lemma perm_sum_projection_three :
    ∑ σ, colorProjection permAlpha permBeta 3 0 1 σ = 1 := by
  have hfun : colorProjection permAlpha permBeta 3 0 1 =
      fun σ => if σ 0 = 2 then 4 else 0 := by
    funext σ
    by_cases h0 : σ 0 = 0
    · rw [colorProjection_apply_of_ratio_left (perm_ratio_zero h0)]
      exact (ite_eq_right (perm_ne_two_of_eq_zero h0)).symm
    · by_cases h1 : σ 0 = 1
      · rw [colorProjection_apply_of_ratio_right (perm_ratio_one h0 h1)]
        exact (ite_eq_right (perm_ne_two_of_eq_one h1)).symm
      · have h2 := perm_eq_two_of_ne_zero_ne_one h0 h1
        rw [colorProjection_apply_of_ratio_self (perm_ratio_three h0 h1)
          perm_distinct_ratios.2.1.symm perm_distinct_ratios.2.2.symm,
          perm_alpha_eq_four h0 h1]
        exact (ite_eq_left h2).symm
  rw [hfun]
  exact of_decide_eq_true rfl

/-- The quadratic zero-color sum is six, not zero. -/
lemma perm_sum_numerator_zero :
    ∑ σ, colorNumerator permAlpha permBeta 1 3 σ = 6 := by
  exact of_decide_eq_true rfl

/-- The quadratic one-color sum is five, not zero. -/
lemma perm_sum_numerator_one :
    ∑ σ, colorNumerator permAlpha permBeta 0 3 σ = 5 := by
  exact of_decide_eq_true rfl

/-- The quadratic three-color sum is three, not zero. -/
lemma perm_sum_numerator_three :
    ∑ σ, colorNumerator permAlpha permBeta 0 1 σ = 3 := by
  exact of_decide_eq_true rfl

/-- **Canonical staircase-block obstruction.** The empty-label block is a
single full `S_3` block. All six individual color sums are nonzero there,
while the source, target, and source-square `partSum`s vanish. -/
theorem perm_partSum_moment_obstruction :
    partSum permAlpha (∅ : Finset (Fin 3)) 1 = 0 ∧
    partSum permBeta (∅ : Finset (Fin 3)) 1 = 0 ∧
    partSum (fun σ => (permAlpha σ) ^ 2) (∅ : Finset (Fin 3)) 1 = 0 ∧
    partSum (colorProjection permAlpha permBeta 0 1 3) (∅ : Finset (Fin 3)) 1 ≠ 0 ∧
    partSum (colorProjection permAlpha permBeta 1 0 3) (∅ : Finset (Fin 3)) 1 ≠ 0 ∧
    partSum (colorProjection permAlpha permBeta 3 0 1) (∅ : Finset (Fin 3)) 1 ≠ 0 ∧
    partSum (colorNumerator permAlpha permBeta 1 3) (∅ : Finset (Fin 3)) 1 ≠ 0 ∧
    partSum (colorNumerator permAlpha permBeta 0 3) (∅ : Finset (Fin 3)) 1 ≠ 0 ∧
    partSum (colorNumerator permAlpha permBeta 0 1) (∅ : Finset (Fin 3)) 1 ≠ 0 := by
  have hsource : partSum permAlpha (∅ : Finset (Fin 3)) 1 = 0 := by
    rw [Zpd.PaperM2.StaircasePencil.partSum_empty]
    exact perm_sum_source
  have htarget : partSum permBeta (∅ : Finset (Fin 3)) 1 = 0 := by
    rw [Zpd.PaperM2.StaircasePencil.partSum_empty]
    exact perm_sum_target
  have hsq : partSum (fun σ => (permAlpha σ) ^ 2) (∅ : Finset (Fin 3)) 1 = 0 := by
    rw [Zpd.PaperM2.StaircasePencil.partSum_empty]
    exact perm_sum_sourceSq
  have hp0 : partSum (colorProjection permAlpha permBeta 0 1 3)
      (∅ : Finset (Fin 3)) 1 ≠ 0 := by
    rw [Zpd.PaperM2.StaircasePencil.partSum_empty, perm_sum_projection_zero]
    exact of_decide_eq_true rfl
  have hp1 : partSum (colorProjection permAlpha permBeta 1 0 3)
      (∅ : Finset (Fin 3)) 1 ≠ 0 := by
    rw [Zpd.PaperM2.StaircasePencil.partSum_empty, perm_sum_projection_one]
    exact of_decide_eq_true rfl
  have hp3 : partSum (colorProjection permAlpha permBeta 3 0 1)
      (∅ : Finset (Fin 3)) 1 ≠ 0 := by
    rw [Zpd.PaperM2.StaircasePencil.partSum_empty, perm_sum_projection_three]
    exact one_ne_zero
  have hn0 : partSum (colorNumerator permAlpha permBeta 1 3)
      (∅ : Finset (Fin 3)) 1 ≠ 0 := by
    rw [Zpd.PaperM2.StaircasePencil.partSum_empty, perm_sum_numerator_zero]
    exact of_decide_eq_true rfl
  have hn1 : partSum (colorNumerator permAlpha permBeta 0 3)
      (∅ : Finset (Fin 3)) 1 ≠ 0 := by
    rw [Zpd.PaperM2.StaircasePencil.partSum_empty, perm_sum_numerator_one]
    exact of_decide_eq_true rfl
  have hn3 : partSum (colorNumerator permAlpha permBeta 0 1)
      (∅ : Finset (Fin 3)) 1 ≠ 0 := by
    rw [Zpd.PaperM2.StaircasePencil.partSum_empty, perm_sum_numerator_three]
    exact of_decide_eq_true rfl
  exact ⟨hsource, htarget, hsq, hp0, hp1, hp3, hn0, hn1, hn3⟩

/-- The six-word pair satisfies the literal `PartitionProp` at depth one:
the only allowed label set is empty, where both block sums vanish. -/
theorem perm_partitionProp_one : PartitionProp permAlpha permBeta 1 := by
  intro U hU
  have hUempty : U = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hU)
  subst U
  refine ⟨0, fun σ => ?_⟩
  rw [Zpd.PaperM2.StaircasePencil.partSum_empty,
    Zpd.PaperM2.StaircasePencil.partSum_empty,
    perm_sum_target, perm_sum_source, mul_zero]

/-- The same pair is not globally proportional: the zero-color word forces
`lam=0`, while the one-color word has nonzero source and target coefficients. -/
theorem perm_not_smul : ¬ ∃ lam : ZMod 7, permBeta = lam • permAlpha := by
  rintro ⟨lam, hlam⟩
  have hzero := congrFun hlam (1 : Equiv.Perm (Fin 3))
  change permBeta 1 = lam * permAlpha 1 at hzero
  have hb0 : permBeta 1 = 0 := rfl
  have ha0 : permAlpha 1 = 1 := rfl
  rw [hb0, ha0, mul_one] at hzero
  have hlam0 : lam = 0 := hzero.symm
  have hone := congrFun hlam (Equiv.swap (0 : Fin 3) 1)
  change permBeta (Equiv.swap (0 : Fin 3) 1) =
    lam * permAlpha (Equiv.swap (0 : Fin 3) 1) at hone
  have hb1 : permBeta (Equiv.swap (0 : Fin 3) 1) = 2 := rfl
  have ha1 : permAlpha (Equiv.swap (0 : Fin 3) 1) = 2 := rfl
  rw [hb1, ha1, hlam0, zero_mul] at hone
  exact (of_decide_eq_true rfl : (2 : ZMod 7) ≠ 0) hone

/-- **Packaged certified obstruction.** One explicit nonproportional
`PartitionProp` pair has all three ratio colors and every nonzero color-sum
alternative of `perm_partSum_moment_obstruction` on its unique allowed block,
while all three aggregate moments vanish there. -/
theorem certified_canonical_block_cancellation_obstruction :
    PartitionProp permAlpha permBeta 1 ∧
    (¬ ∃ lam : ZMod 7, permBeta = lam • permAlpha) ∧
    (∀ σ, permBeta σ = 0 * permAlpha σ ∨ permBeta σ = 1 * permAlpha σ ∨
      permBeta σ = 3 * permAlpha σ) ∧
    ((0 : ZMod 7) ≠ 1 ∧ (0 : ZMod 7) ≠ 3 ∧ (1 : ZMod 7) ≠ 3) ∧
    (partSum permAlpha (∅ : Finset (Fin 3)) 1 = 0 ∧
      partSum permBeta (∅ : Finset (Fin 3)) 1 = 0 ∧
      partSum (fun σ => (permAlpha σ) ^ 2) (∅ : Finset (Fin 3)) 1 = 0 ∧
      partSum (colorProjection permAlpha permBeta 0 1 3)
        (∅ : Finset (Fin 3)) 1 ≠ 0 ∧
      partSum (colorProjection permAlpha permBeta 1 0 3)
        (∅ : Finset (Fin 3)) 1 ≠ 0 ∧
      partSum (colorProjection permAlpha permBeta 3 0 1)
        (∅ : Finset (Fin 3)) 1 ≠ 0 ∧
      partSum (colorNumerator permAlpha permBeta 1 3)
        (∅ : Finset (Fin 3)) 1 ≠ 0 ∧
      partSum (colorNumerator permAlpha permBeta 0 3)
        (∅ : Finset (Fin 3)) 1 ≠ 0 ∧
      partSum (colorNumerator permAlpha permBeta 0 1)
        (∅ : Finset (Fin 3)) 1 ≠ 0) := by
  exact ⟨perm_partitionProp_one, perm_not_smul, perm_colors,
    perm_distinct_ratios, perm_partSum_moment_obstruction⟩

end Zpd.PaperM2.Q6FirstMomentColor
