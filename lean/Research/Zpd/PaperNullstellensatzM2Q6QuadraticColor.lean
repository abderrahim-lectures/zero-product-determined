import Research.Zpd.PaperNullstellensatzM2Q6TripartiteRunIsolation

/-!
# Quadratic coefficient projectors for the q=6 tripartite configuration

The three possible pointwise ratios give quadratic, not merely detection-level,
coefficient equations. The product of the two residuals at the other scalars
vanishes outside one ratio color and is a nonzero scalar times `α σ ^ 2` on
that color. Cyclic products therefore give an orthogonal second-moment
decomposition with nonzero Vandermonde denominators.

We also upgrade an isolated word to canonical `Detected` for the corresponding
quadratic coefficient vector. In particular, P145's eight-label pair-union
isolation supplies actual nonzero quadratic block sums. This is an
intermediate coefficient interface, not a proof of tripartite exclusion.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6QuadraticColor

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.CubeFiltration

universe u
variable {F : Type u} [Field F]

/-- The product of the residuals at two scalars `a` and `b`. This is a new
coefficient vector obtained by pointwise multiplication, not a staircase
block product or a convolution. -/
noncomputable def quadResidual {m : ℕ} (α β : Equiv.Perm (Fin m) → F) (a b : F) :
    Equiv.Perm (Fin m) → F := fun σ =>
  residual α β a σ * residual α β b σ

/-- On a word of pointwise ratio `r`, the quadratic residual is the product of
the two scalar gaps times the square of the source coefficient. -/
lemma quadResidual_apply_of_ratio {m : ℕ} {α β : Equiv.Perm (Fin m) → F}
    {σ : Equiv.Perm (Fin m)} {r a b : F} (hratio : β σ = r * α σ) :
    quadResidual α β a b σ = (r - a) * (r - b) * (α σ) ^ 2 := by
  unfold quadResidual
  change (β σ - a * α σ) * (β σ - b * α σ) = (r - a) * (r - b) * (α σ) ^ 2
  rw [hratio]
  ring

/-- The three-ratio disjunction holds at every word, including words where the
source coefficient vanishes. Source-range support inclusion handles the
latter case. -/
theorem ratio_eq_tripartite_scalar_of_tripartite_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    (σ : Equiv.Perm (Fin 12)) :
    β σ = lamT * α σ ∨ β σ = lamV * α σ ∨ β σ = lamR * α σ := by
  by_cases hα : α σ = 0
  · have hβ : β σ = 0 :=
      Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hP hα
    left
    calc
      β σ = 0 := hβ
      _ = lamT * α σ := by rw [hα, mul_zero]
  · exact Q6TripartiteRunIsolation.ratio_eq_tripartite_scalar_of_mem_wordSupport
      hP hT hV hR hunique (mem_wordSupport.mpr hα)

/-- A quadratic residual detects precisely its own ratio color. The forward
direction uses all three ratio alternatives; the reverse direction uses the
nonzero product of the two scalar gaps. -/
theorem quadResidual_ne_zero_iff_of_threeRatios {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {r a b : F}
    (hcolors : ∀ σ, β σ = r * α σ ∨ β σ = a * α σ ∨ β σ = b * α σ)
    (hra : r ≠ a) (hrb : r ≠ b) (σ : Equiv.Perm (Fin m)) :
    quadResidual α β a b σ ≠ 0 ↔ α σ ≠ 0 ∧ β σ = r * α σ := by
  constructor
  · intro hQ
    have hα : α σ ≠ 0 := by
      intro hzero
      apply hQ
      rcases hcolors σ with hr | hr | hr
      · rw [quadResidual_apply_of_ratio hr, hzero]
        ring
      · rw [quadResidual_apply_of_ratio hr, hzero]
        ring
      · rw [quadResidual_apply_of_ratio hr, hzero]
        ring
    have hr : β σ = r * α σ := by
      rcases hcolors σ with hr | hr | hr
      · exact hr
      · exfalso
        apply hQ
        rw [quadResidual_apply_of_ratio hr]
        ring
      · exfalso
        apply hQ
        rw [quadResidual_apply_of_ratio hr]
        ring
    exact ⟨hα, hr⟩
  · rintro ⟨hα, hr⟩
    rw [quadResidual_apply_of_ratio hr]
    have hgap : (r - a) * (r - b) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hra) (sub_ne_zero.mpr hrb)
    exact mul_ne_zero hgap (pow_ne_zero 2 hα)

/-- Specialize exact quadratic color separation to the first scalar in the
q=6 tripartite configuration. The other two colors follow by cyclic
permutation of the three scalar arguments. -/
theorem quadResidual_ne_zero_iff_tripartite_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    (σ : Equiv.Perm (Fin 12)) :
    quadResidual α β lamV lamR σ ≠ 0 ↔
      α σ ≠ 0 ∧ β σ = lamT * α σ := by
  have hcolors := ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  exact quadResidual_ne_zero_iff_of_threeRatios hcolors hne hRneT.symm σ

/-- Lagrange evaluation at one of three distinct scalars. Exactly one of the
three quadratic terms survives at each alternative. -/
lemma lagrange_three_of_mem {x r r₀ a b : F}
    (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b)
    (hr₀ : r₀ = r ∨ r₀ = a ∨ r₀ = b) :
    x = (r - a)⁻¹ * (r - b)⁻¹ * (r₀ - a) * (r₀ - b) * x +
      (a - r)⁻¹ * (a - b)⁻¹ * (r₀ - r) * (r₀ - b) * x +
      (b - r)⁻¹ * (b - a)⁻¹ * (r₀ - r) * (r₀ - a) * x := by
  have hra' : r - a ≠ 0 := sub_ne_zero.mpr hra
  have hrb' : r - b ≠ 0 := sub_ne_zero.mpr hrb
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have har' : a - r ≠ 0 := sub_ne_zero.mpr hra.symm
  have hbr' : b - r ≠ 0 := sub_ne_zero.mpr hrb.symm
  have hba' : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rcases hr₀ with hr | hr | hr
  · rw [hr]
    field_simp [hra', hrb', hab', har', hbr', hba'] ; ring
  · rw [hr]
    field_simp [hra', hrb', hab', har', hbr', hba'] ; ring
  · rw [hr]
    field_simp [hra', hrb', hab', har', hbr', hba'] ; ring

/-- The cyclic quadratic residuals decompose the source square. This is an
exact second-moment equation, with all three scalar-gap inverses nonzero. -/
theorem alpha_sq_eq_quadLagrange_of_threeRatios {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {r a b : F}
    (hcolors : ∀ σ, β σ = r * α σ ∨ β σ = a * α σ ∨ β σ = b * α σ)
    (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b)
    (σ : Equiv.Perm (Fin m)) :
    (α σ) ^ 2 =
      (r - a)⁻¹ * (r - b)⁻¹ * quadResidual α β a b σ +
      (a - r)⁻¹ * (a - b)⁻¹ * quadResidual α β r b σ +
      (b - r)⁻¹ * (b - a)⁻¹ * quadResidual α β r a σ := by
  rcases hcolors σ with hr | hr | hr
  · rw [quadResidual_apply_of_ratio hr, quadResidual_apply_of_ratio hr,
      quadResidual_apply_of_ratio hr]
    have h := lagrange_three_of_mem (x := (α σ) ^ 2) hra hrb hab (Or.inl rfl)
    calc
      (α σ) ^ 2 = _ := h
      _ = _ := by ring
  · rw [quadResidual_apply_of_ratio hr, quadResidual_apply_of_ratio hr,
      quadResidual_apply_of_ratio hr]
    have h := lagrange_three_of_mem (x := (α σ) ^ 2) hra hrb hab
      (Or.inr (Or.inl rfl))
    calc
      (α σ) ^ 2 = _ := h
      _ = _ := by ring
  · rw [quadResidual_apply_of_ratio hr, quadResidual_apply_of_ratio hr,
      quadResidual_apply_of_ratio hr]
    have h := lagrange_three_of_mem (x := (α σ) ^ 2) hra hrb hab
      (Or.inr (Or.inr rfl))
    calc
      (α σ) ^ 2 = _ := h
      _ = _ := by ring

/-- The same three quadratic vectors decompose the mixed second moment
`α σ * β σ`, now with the corresponding scalar weights. -/
theorem alpha_mul_beta_eq_quadLagrange_of_threeRatios {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {r a b : F}
    (hcolors : ∀ σ, β σ = r * α σ ∨ β σ = a * α σ ∨ β σ = b * α σ)
    (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b)
    (σ : Equiv.Perm (Fin m)) :
    α σ * β σ =
      r * ((r - a)⁻¹ * (r - b)⁻¹ * quadResidual α β a b σ) +
      a * ((a - r)⁻¹ * (a - b)⁻¹ * quadResidual α β r b σ) +
      b * ((b - r)⁻¹ * (b - a)⁻¹ * quadResidual α β r a σ) := by
  rcases hcolors σ with hr | hr | hr
  · rw [quadResidual_apply_of_ratio hr, quadResidual_apply_of_ratio hr,
      quadResidual_apply_of_ratio hr, hr]
    have h := lagrange_three_of_mem (x := r * (α σ) ^ 2) hra hrb hab (Or.inl rfl)
    calc
      α σ * (r * α σ) = r * (α σ) ^ 2 := by ring
      _ = _ := h
      _ = _ := by ring
  · rw [quadResidual_apply_of_ratio hr, quadResidual_apply_of_ratio hr,
      quadResidual_apply_of_ratio hr, hr]
    have h := lagrange_three_of_mem (x := a * (α σ) ^ 2) hra hrb hab
      (Or.inr (Or.inl rfl))
    calc
      α σ * (a * α σ) = a * (α σ) ^ 2 := by ring
      _ = _ := h
      _ = _ := by ring
  · rw [quadResidual_apply_of_ratio hr, quadResidual_apply_of_ratio hr,
      quadResidual_apply_of_ratio hr, hr]
    have h := lagrange_three_of_mem (x := b * (α σ) ^ 2) hra hrb hab
      (Or.inr (Or.inr rfl))
    calc
      α σ * (b * α σ) = b * (α σ) ^ 2 := by ring
      _ = _ := h
      _ = _ := by ring

/-- **Second-moment scalar equations at q=6.**  The three cyclic quadratic
residuals simultaneously decompose `α σ ^ 2` and `α σ * β σ`.  This packages
the generic Lagrange identities directly in the canonical tripartite
configuration. -/
theorem secondMoments_eq_quadLagrange_tripartite_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    (σ : Equiv.Perm (Fin 12)) :
    ((α σ) ^ 2 =
      (lamT - lamV)⁻¹ * (lamT - lamR)⁻¹ * quadResidual α β lamV lamR σ +
      (lamV - lamT)⁻¹ * (lamV - lamR)⁻¹ * quadResidual α β lamT lamR σ +
      (lamR - lamT)⁻¹ * (lamR - lamV)⁻¹ * quadResidual α β lamT lamV σ) ∧
    (α σ * β σ =
      lamT * ((lamT - lamV)⁻¹ * (lamT - lamR)⁻¹ *
        quadResidual α β lamV lamR σ) +
      lamV * ((lamV - lamT)⁻¹ * (lamV - lamR)⁻¹ *
        quadResidual α β lamT lamR σ) +
      lamR * ((lamR - lamT)⁻¹ * (lamR - lamV)⁻¹ *
        quadResidual α β lamT lamV σ)) := by
  have hcolors := ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  have hsq := alpha_sq_eq_quadLagrange_of_threeRatios hcolors hne hRneT.symm
    hRneV.symm σ
  have hmixed := alpha_mul_beta_eq_quadLagrange_of_threeRatios hcolors hne
    hRneT.symm hRneV.symm σ
  exact ⟨hsq, hmixed⟩

/-- The source-square Lagrange identity summed over an arbitrary staircase
block. No cardinality or detection premise on the block is needed. -/
theorem partSum_sourceSq_eq_quadLagrange_of_threeRatios {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {r a b : F}
    (hcolors : ∀ σ, β σ = r * α σ ∨ β σ = a * α σ ∨ β σ = b * α σ)
    (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum (fun τ => (α τ) ^ 2) U σ =
      (r - a)⁻¹ * (r - b)⁻¹ * partSum (quadResidual α β a b) U σ +
      (a - r)⁻¹ * (a - b)⁻¹ * partSum (quadResidual α β r b) U σ +
      (b - r)⁻¹ * (b - a)⁻¹ * partSum (quadResidual α β r a) U σ := by
  have hfun : (fun τ => (α τ) ^ 2) =
      ((r - a)⁻¹ * (r - b)⁻¹) • quadResidual α β a b +
      ((a - r)⁻¹ * (a - b)⁻¹) • quadResidual α β r b +
      ((b - r)⁻¹ * (b - a)⁻¹) • quadResidual α β r a := by
    funext τ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact alpha_sq_eq_quadLagrange_of_threeRatios hcolors hra hrb hab τ
  rw [hfun, partSum_add, partSum_add, partSum_smul, partSum_smul, partSum_smul]

/-- The mixed second-moment Lagrange identity summed over an arbitrary
staircase block. -/
theorem partSum_alphaMulBeta_eq_quadLagrange_of_threeRatios {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {r a b : F}
    (hcolors : ∀ σ, β σ = r * α σ ∨ β σ = a * α σ ∨ β σ = b * α σ)
    (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum (fun τ => α τ * β τ) U σ =
      r * ((r - a)⁻¹ * (r - b)⁻¹ * partSum (quadResidual α β a b) U σ) +
      a * ((a - r)⁻¹ * (a - b)⁻¹ * partSum (quadResidual α β r b) U σ) +
      b * ((b - r)⁻¹ * (b - a)⁻¹ * partSum (quadResidual α β r a) U σ) := by
  have hfun : (fun τ => α τ * β τ) =
      r • (((r - a)⁻¹ * (r - b)⁻¹) • quadResidual α β a b) +
      a • (((a - r)⁻¹ * (a - b)⁻¹) • quadResidual α β r b) +
      b • (((b - r)⁻¹ * (b - a)⁻¹) • quadResidual α β r a) := by
    funext τ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact alpha_mul_beta_eq_quadLagrange_of_threeRatios hcolors hra hrb hab τ
  rw [hfun, partSum_add, partSum_add, partSum_smul, partSum_smul,
    partSum_smul, partSum_smul, partSum_smul, partSum_smul]

/-- **Arbitrary-block second-moment equations at q=6.** These are scalar
relations between source and quadratic-residual block sums, valid in
particular on the eight-label pair unions where P145 had only run isolation. -/
theorem partSum_secondMoments_eq_quadLagrange_tripartite_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    (U : Finset (Fin 12)) (σ : Equiv.Perm (Fin 12)) :
    (partSum (fun τ => (α τ) ^ 2) U σ =
      (lamT - lamV)⁻¹ * (lamT - lamR)⁻¹ *
        partSum (quadResidual α β lamV lamR) U σ +
      (lamV - lamT)⁻¹ * (lamV - lamR)⁻¹ *
        partSum (quadResidual α β lamT lamR) U σ +
      (lamR - lamT)⁻¹ * (lamR - lamV)⁻¹ *
        partSum (quadResidual α β lamT lamV) U σ) ∧
    (partSum (fun τ => α τ * β τ) U σ =
      lamT * ((lamT - lamV)⁻¹ * (lamT - lamR)⁻¹ *
        partSum (quadResidual α β lamV lamR) U σ) +
      lamV * ((lamV - lamT)⁻¹ * (lamV - lamR)⁻¹ *
        partSum (quadResidual α β lamT lamR) U σ) +
      lamR * ((lamR - lamT)⁻¹ * (lamR - lamV)⁻¹ *
        partSum (quadResidual α β lamT lamV) U σ)) := by
  have hcolors := ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  have hsq := partSum_sourceSq_eq_quadLagrange_of_threeRatios hcolors hne
    hRneT.symm hRneV.symm U σ
  have hmixed := partSum_alphaMulBeta_eq_quadLagrange_of_threeRatios hcolors hne
    hRneT.symm hRneV.symm U σ
  exact ⟨hsq, hmixed⟩

/-- The quadratic color at `r` is canonically detected by every isolating set
of a source-supported word of that color. -/
theorem detected_quadResidual_of_isolates {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {U : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)} {r a b : F}
    (hU : Isolates U σ) (hα : α σ ≠ 0) (hratio : β σ = r * α σ)
    (hra : r ≠ a) (hrb : r ≠ b) :
    Detected (quadResidual α β a b) U := by
  refine ⟨σ, ?_⟩
  rw [partSum_of_singleton _ hU, quadResidual_apply_of_ratio hratio]
  have hgap : (r - a) * (r - b) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hra) (sub_ne_zero.mpr hrb)
  exact mul_ne_zero hgap (pow_ne_zero 2 hα)

/-- **Eight-label quadratic detection at q=6.** For any ratio `r` distinct
from `a` and `b`, P145's pair-union isolation upgrades to canonical detection
of `quadResidual α β a b` on the same eight-label union. Instantiating
`(r,a,b)` cyclically gives all three quadratic colors. -/
theorem exists_detected_quadResidual_pairUnion_tripartite_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hdisj : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {σ : Equiv.Perm (Fin 12)} (hσ : σ ∈ wordSupport α)
    {r a b : F} (hratio : β σ = r * α σ) (hra : r ≠ a) (hrb : r ≠ b) :
    (Detected (quadResidual α β a b) (T ∪ V) ∧ Isolates (T ∪ V) σ) ∨
      (Detected (quadResidual α β a b) (T ∪ (T ∪ V)ᶜ) ∧
        Isolates (T ∪ (T ∪ V)ᶜ) σ) ∨
      (Detected (quadResidual α β a b) (V ∪ (T ∪ V)ᶜ) ∧
        Isolates (V ∪ (T ∪ V)ᶜ) σ) := by
  have hα : α σ ≠ 0 := mem_wordSupport.mp hσ
  rcases Q6TripartiteRunIsolation.exists_pairUnion_isolates_of_mem_wordSupport_tripartite_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
    hT hV hR hne hRneT hRneV hunique hσ with hU | hU | hU
  · exact Or.inl ⟨detected_quadResidual_of_isolates hU hα hratio hra hrb, hU⟩
  · exact Or.inr (Or.inl
      ⟨detected_quadResidual_of_isolates hU hα hratio hra hrb, hU⟩)
  · exact Or.inr (Or.inr
      ⟨detected_quadResidual_of_isolates hU hα hratio hra hrb, hU⟩)

end Zpd.PaperM2.Q6QuadraticColor
