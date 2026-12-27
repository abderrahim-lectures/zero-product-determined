import Research.Zpd.PaperNullstellensatzM2ResidualGap

/-!
# Zero-total residuals with two pointwise scalar colors

If `β` is obtained from `α` by two pointwise scalars `a,b`, then the two
coefficient vectors selecting those colors have complementary supports.  When
both total sums vanish and `a ≠ b`, each color vector has total zero.  The two
un-normalized color vectors are the residuals at `b` and `a`, and both satisfy
`PartitionProp` with respect to `α`.  This is a structural reduction for the
two-color case; it does not handle three or more colors.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

universe u

variable {m d : ℕ} {F : Type u} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- Restrict a coefficient vector to one pointwise scalar color. -/
noncomputable def colorVector (α : Equiv.Perm (Fin m) → F)
    (lam : Equiv.Perm (Fin m) → F) (a : F) : Equiv.Perm (Fin m) → F :=
  fun σ => if lam σ = a then α σ else 0

/-- A residual satisfies the same partition-kernel inclusion, with each local
scalar shifted by the subtracted scalar. -/
theorem partitionProp_residual (hP : PartitionProp α β d) (lam : F) :
    PartitionProp α (residual α β lam) d := by
  intro U hUcard
  obtain ⟨lamU, hU⟩ := hP U hUcard
  refine ⟨lamU - lam, ?_⟩
  intro σ
  rw [partSum_residual, hU σ]
  exact (sub_mul lamU lam (partSum α U σ)).symm

/-- The total sum of a residual is the corresponding affine combination of
the two original total sums. -/
lemma sum_residual (α β : Equiv.Perm (Fin m) → F) (lam : F) :
    (∑ σ : Equiv.Perm (Fin m), residual α β lam σ) =
      (∑ σ : Equiv.Perm (Fin m), β σ) -
        lam * ∑ σ : Equiv.Perm (Fin m), α σ := by
  unfold residual
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The residual at the second color is the first color vector scaled by the
color difference. -/
lemma residual_color_right (lam : Equiv.Perm (Fin m) → F) {a b : F}
    (hpoint : ∀ σ, β σ = lam σ * α σ)
    (hcolors : ∀ σ, lam σ = a ∨ lam σ = b) (σ : Equiv.Perm (Fin m)) :
    residual α β b σ = (a - b) * colorVector α lam a σ := by
  unfold residual colorVector
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : lam σ = a
  · rw [if_pos h, hpoint σ, h]
    ring
  · have hb : lam σ = b := (hcolors σ).resolve_left h
    rw [if_neg h, hpoint σ, hb]
    ring

/-- The residual at the first color is the second color vector scaled by the
opposite color difference. -/
lemma residual_color_left (lam : Equiv.Perm (Fin m) → F) {a b : F}
    (hpoint : ∀ σ, β σ = lam σ * α σ)
    (hcolors : ∀ σ, lam σ = a ∨ lam σ = b) (σ : Equiv.Perm (Fin m)) :
    residual α β a σ = (b - a) * colorVector α lam b σ := by
  unfold residual colorVector
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : lam σ = b
  · rw [if_pos h, hpoint σ, h]
    ring
  · have ha : lam σ = a := (hcolors σ).resolve_right h
    rw [if_neg h, hpoint σ, ha]
    ring

/-- Two distinct colors partition the source vector pointwise. -/
lemma colorVector_add (lam : Equiv.Perm (Fin m) → F) {a b : F}
    (hcolors : ∀ σ, lam σ = a ∨ lam σ = b) (hab : a ≠ b)
    (σ : Equiv.Perm (Fin m)) :
    colorVector α lam a σ + colorVector α lam b σ = α σ := by
  unfold colorVector
  rcases hcolors σ with ha | hb
  · have hb : lam σ ≠ b := by
      rw [ha]
      exact hab
    rw [if_pos ha, if_neg hb, add_zero]
  · have ha : lam σ ≠ a := by
      rw [hb]
      exact Ne.symm hab
    rw [if_neg ha, if_pos hb, zero_add]

/-- In the two-color zero-total case, both color vectors have total zero. -/
theorem sum_colorVector_eq_zero_of_twoColor (lam : Equiv.Perm (Fin m) → F)
    {a b : F} (hpoint : ∀ σ, β σ = lam σ * α σ)
    (hcolors : ∀ σ, lam σ = a ∨ lam σ = b) (hab : a ≠ b)
    (hsumα : (∑ σ : Equiv.Perm (Fin m), α σ) = 0)
    (hsumβ : (∑ σ : Equiv.Perm (Fin m), β σ) = 0) :
    (∑ σ : Equiv.Perm (Fin m), colorVector α lam a σ) = 0 ∧
      (∑ σ : Equiv.Perm (Fin m), colorVector α lam b σ) = 0 := by
  have hresFun : residual α β b = (a - b) • colorVector α lam a := by
    funext σ
    exact residual_color_right lam hpoint hcolors σ
  have hsumres : (∑ σ : Equiv.Perm (Fin m), residual α β b σ) = 0 := by
    rw [sum_residual, hsumα, hsumβ]
    ring
  have hsumA : (∑ σ : Equiv.Perm (Fin m), colorVector α lam a σ) = 0 := by
    have hm := congrArg (fun γ : Equiv.Perm (Fin m) → F => ∑ σ, γ σ) hresFun
    rw [hsumres] at hm
    have hmul : (∑ σ : Equiv.Perm (Fin m), ((a - b) • colorVector α lam a) σ) =
        (a - b) * ∑ σ : Equiv.Perm (Fin m), colorVector α lam a σ := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum]
    rw [hmul] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left (sub_ne_zero.mpr hab)
  refine ⟨hsumA, ?_⟩
  have htot : (∑ σ : Equiv.Perm (Fin m), α σ) =
      (∑ σ : Equiv.Perm (Fin m), colorVector α lam a σ) +
        ∑ σ : Equiv.Perm (Fin m), colorVector α lam b σ := by
    calc
      (∑ σ : Equiv.Perm (Fin m), α σ) =
          ∑ σ : Equiv.Perm (Fin m),
            (colorVector α lam a σ + colorVector α lam b σ) := by
        apply Finset.sum_congr rfl
        intro σ _
        exact (colorVector_add lam hcolors hab σ).symm
      _ = (∑ σ : Equiv.Perm (Fin m), colorVector α lam a σ) +
          ∑ σ : Equiv.Perm (Fin m), colorVector α lam b σ :=
        Finset.sum_add_distrib
  rw [hsumα, hsumA, zero_add] at htot
  exact htot.symm

/-- Unequal local scalars force a union-cardinality gap, stated directly for
the two source-detected sets rather than through a residual. -/
theorem union_card_ge_of_scalars_ne (hP : PartitionProp α β d)
    {U V : Finset (Fin m)} (hUdet : Detected α U) (hVdet : Detected α V)
    {lamU lamV : F}
    (hU : ∀ σ, partSum β U σ = lamU * partSum α U σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hne : lamU ≠ lamV) : d ≤ (U ∪ V).card := by
  by_contra hnot
  have hunion : (U ∪ V).card < d := Nat.lt_of_not_ge hnot
  exact hne (scalar_eq_of_detected_union hP hUdet hVdet hunion hU hV)

/-- Detection in opposite two-color residuals gives the same cross-color
union gap once the corresponding local scalar equations are supplied. -/
theorem union_card_ge_of_twoColor_residual_detected
    (hP : PartitionProp α β d) {U V : Finset (Fin m)}
    (hUcard : U.card < d) (hVcard : V.card < d) {a b : F}
    (hUres : Detected (residual α β b) U)
    (hVres : Detected (residual α β a) V)
    (hU : ∀ σ, partSum β U σ = a * partSum α U σ)
    (hV : ∀ σ, partSum β V σ = b * partSum α V σ)
    (hab : a ≠ b) : d ≤ (U ∪ V).card := by
  have hUdet : Detected α U := detected_alpha_of_detected_residual hP hUcard hUres
  have hVdet : Detected α V := detected_alpha_of_detected_residual hP hVcard hVres
  exact union_card_ge_of_scalars_ne hP hUdet hVdet hU hV hab

/-- Full two-color residual decomposition: both un-normalized color vectors
are partition residuals and both color totals vanish. -/
theorem twoColor_residual_decomposition (lam : Equiv.Perm (Fin m) → F)
    {a b : F} (hP : PartitionProp α β d)
    (hpoint : ∀ σ, β σ = lam σ * α σ)
    (hcolors : ∀ σ, lam σ = a ∨ lam σ = b) (hab : a ≠ b)
    (hsumα : (∑ σ : Equiv.Perm (Fin m), α σ) = 0)
    (hsumβ : (∑ σ : Equiv.Perm (Fin m), β σ) = 0) :
    (∑ σ : Equiv.Perm (Fin m), colorVector α lam a σ) = 0 ∧
      (∑ σ : Equiv.Perm (Fin m), colorVector α lam b σ) = 0 ∧
      residual α β b = (a - b) • colorVector α lam a ∧
      residual α β a = (b - a) • colorVector α lam b ∧
      PartitionProp α (residual α β b) d ∧
      PartitionProp α (residual α β a) d := by
  obtain ⟨hA, hB⟩ := sum_colorVector_eq_zero_of_twoColor
    lam hpoint hcolors hab hsumα hsumβ
  refine ⟨hA, hB, ?_, ?_, partitionProp_residual hP b,
    partitionProp_residual hP a⟩
  · funext σ
    exact residual_color_right lam hpoint hcolors σ
  · funext σ
    exact residual_color_left lam hpoint hcolors σ

end Zpd.PaperM2.PartitionKernel
