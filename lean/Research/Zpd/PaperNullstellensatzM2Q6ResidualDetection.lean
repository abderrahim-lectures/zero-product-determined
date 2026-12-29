import Research.Zpd.PaperNullstellensatzM2Q6EqualityGeometry

/-!
# Residual minimal sets in the tripartite `q = 6` configuration

Suppose the non-proportional branch of `Q6EqualityGeometry` occurs and subtract
one of its three local scalars.  The other two four-sets remain minimal for
the residual.  We prove that they are its *only* minimal detected sets.

Indeed, source-range deletion makes every residual-minimal set allowed, and
`ScalarCocycle.minimalDetected_source_of_target` makes it source-minimal.  It
is therefore one of the three tripartite sets.  The removed scalar's set is
excluded by the residual union-gap: it would otherwise give eight labels in
an allowed set.  As a consequence, residual detection on an arbitrary label
set is exactly containment of one of the two remaining four-sets.

This is coefficient-level residual information, not a tripartite exclusion.
The available partition relation is `PartitionProp α (residual α β lam)`, not
the reversed relation with the residual as source, so no such exclusion is
asserted here.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6ResidualDetection

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u
variable {F : Type u} [Field F]

/-- **Two residual-minimal sets.**  In a tripartite q=6 configuration,
`V` and `(T ∪ V)ᶜ` are minimal for the residual at `lamT`, and every
residual-minimal detected set equals one of them. -/
theorem minimalDetected_residual_of_tripartite_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hVcard : V.card = 4) (hRcard : (T ∪ V)ᶜ.card = 4)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ) :
    MinimalDetected (residual α β lamT) V ∧
      MinimalDetected (residual α β lamT) (T ∪ V)ᶜ ∧
      ∀ E : Finset (Fin 12), MinimalDetected (residual α β lamT) E →
        E = V ∨ E = (T ∪ V)ᶜ := by
  have hVallowed : V.card < 8 := by
    rw [hVcard]
    exact of_decide_eq_true rfl
  have hRallowed : (T ∪ V)ᶜ.card < 8 := by
    rw [hRcard]
    exact of_decide_eq_true rfl
  -- Different local scalars make the two remaining sets residual-minimal.
  have hVresmin : MinimalDetected (residual α β lamT) V :=
    Zpd.PaperM2.Q6EqualityGeometry.minimalDetected_residual_of_scalar_ne_general
      hP hVmin hVallowed hV hne.symm
  have hRresmin : MinimalDetected (residual α β lamT) (T ∪ V)ᶜ :=
    Zpd.PaperM2.Q6EqualityGeometry.minimalDetected_residual_of_scalar_ne_general
      hP hRmin hRallowed hR hRneT
  refine ⟨hVresmin, hRresmin, ?_⟩
  intro E hEmin
  have hEallowed : E.card < 8 :=
    card_lt_of_minimalDetected_source (d := 8) (of_decide_eq_true rfl) hEmin
  have hPres : PartitionProp α (residual α β lamT) 8 :=
    partitionProp_residual hP lamT
  -- Target-minimality descends to source-minimality at an allowed set.
  have hEminα : MinimalDetected α E :=
    Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target
      hPres hEallowed hEmin
  rcases hunique E hEminα with rfl | rfl | rfl
  · exfalso
    -- The residual union-gap forbids the removed scalar's own set.
    have hgap := union_card_ge_of_detected_residual hP hTmin.1 hT hEmin.1
    have hunion : E ∪ E = E := Finset.union_self E
    rw [hunion] at hgap
    exact (Nat.not_le_of_lt hEallowed) hgap
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Exact residual detection.**  A label set is detected by the residual at
`lamT` precisely when it contains `V` or `(T ∪ V)ᶜ`.  No cardinality
hypothesis on the label set is needed. -/
theorem detected_residual_iff_of_tripartite_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hVcard : V.card = 4) (hRcard : (T ∪ V)ᶜ.card = 4)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    (U : Finset (Fin 12)) :
    Detected (residual α β lamT) U ↔ V ⊆ U ∨ (T ∪ V)ᶜ ⊆ U := by
  obtain ⟨hVresmin, hRresmin, hclass⟩ :=
    minimalDetected_residual_of_tripartite_qSix hP hTmin hVmin hRmin
      hVcard hRcard hT hV hR hne hRneT hunique
  constructor
  · intro hUdet
    obtain ⟨E, hEU, hEmin⟩ := exists_minimalDetected_subset hUdet
    rcases hclass E hEmin with rfl | rfl
    · exact Or.inl hEU
    · exact Or.inr hEU
  · intro hU
    rcases hU with hVU | hRU
    · exact Detected.mono hVU hVresmin.1
    · exact Detected.mono hRU hRresmin.1


/-- **Refined q=6 dichotomy.**  The non-proportional alternative of
`exists_smul_or_unique_tripartite_qSix` already carries the exact detection
formula for the residual at its first scalar. -/
theorem exists_smul_or_tripartite_residualDetection_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    (honly : ∀ E : Finset (Fin 12), MinimalDetected α E → E.card = 4) :
    (∃ lam : F, β = lam • α) ∨
      ∃ (T V : Finset (Fin 12)) (lamT lamV lamR : F),
        MinimalDetected α T ∧ MinimalDetected α V ∧
        MinimalDetected α (T ∪ V)ᶜ ∧
        T.card = 4 ∧ V.card = 4 ∧ (T ∪ V)ᶜ.card = 4 ∧
        Disjoint T V ∧ Disjoint T (T ∪ V)ᶜ ∧ Disjoint V (T ∪ V)ᶜ ∧
        (∀ σ, partSum β T σ = lamT * partSum α T σ) ∧
        (∀ σ, partSum β V σ = lamV * partSum α V σ) ∧
        (∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ) ∧
        lamT ≠ lamV ∧ lamR ≠ lamT ∧ lamR ≠ lamV ∧
        (∀ E : Finset (Fin 12), MinimalDetected α E →
          E = T ∨ E = V ∨ E = (T ∪ V)ᶜ) ∧
        ∀ U : Finset (Fin 12), Detected (residual α β lamT) U ↔
          V ⊆ U ∨ (T ∪ V)ᶜ ⊆ U := by
  by_cases hsmul : ∃ lam : F, β = lam • α
  · exact Or.inl hsmul
  · obtain ⟨T, V, lamT, lamV, lamR, hTmin, hVmin, hRmin,
      hTcard, hVcard, hRcard, hdisj, hTR, hVR,
      hT, hV, hR, hne, hRneT, hRneV, hunique⟩ :=
      (Zpd.PaperM2.Q6EqualityGeometry.exists_smul_or_unique_tripartite_qSix
        hP honly).resolve_left hsmul
    refine Or.inr ⟨T, V, lamT, lamV, lamR, hTmin, hVmin, hRmin,
      hTcard, hVcard, hRcard, hdisj, hTR, hVR, hT, hV, hR,
      hne, hRneT, hRneV, hunique, ?_⟩
    exact detected_residual_iff_of_tripartite_qSix hP hTmin hVmin hRmin
      hVcard hRcard hT hV hR hne hRneT hunique

end Zpd.PaperM2.Q6ResidualDetection
