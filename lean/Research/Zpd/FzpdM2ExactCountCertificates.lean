import Research.Zpd.FzpdM2V0F3Core
import Research.Zpd.FzpdM2SupportF3Counts

/-!
# Reusable certificates for the remaining exact orbit counts

An external enumeration becomes a proof of an exact finite cardinality only
when it supplies both an exhaustive-list upper bound and a duplicate-free
lower bound.  The first section exposes these two bounds separately for
`Nat.card`, and specializes them to the corrected negative `G₄`-orbit count.
The second section transports negativity along every generator of the
corrected orbit relation, so certificates can be checked on representatives.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2.ExactCountCertificate

/-- Coverage by a list proves an upper bound, without any nodup assumption. -/
lemma natCard_le_length_of_cover {X : Type*} [Finite X] [DecidableEq X]
    (l : List X) (hcover : ∀ x : X, x ∈ l) :
    Nat.card X ≤ l.length := by
  classical
  letI : Fintype X := Fintype.ofFinite X
  have hsub : (Finset.univ : Finset X) ⊆ l.toFinset := by
    intro x _hx
    exact List.mem_toFinset.mpr (hcover x)
  calc
    Nat.card X = (Finset.univ : Finset X).card := by
      rw [Nat.card_eq_fintype_card, Finset.card_univ]
    _ ≤ l.toFinset.card := Finset.card_le_card hsub
    _ ≤ l.length := List.toFinset_card_le l

/-- A duplicate-free list proves a lower bound, without any coverage assumption. -/
lemma length_le_natCard_of_nodup {X : Type*} [Finite X]
    (l : List X) (hnodup : l.Nodup) :
    l.length ≤ Nat.card X := by
  classical
  letI : Fintype X := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card]
  exact hnodup.length_le_card

/-- An exhaustive duplicate-free list proves the exact cardinality. -/
lemma natCard_eq_length_of_cover_of_nodup {X : Type*} [Finite X] [DecidableEq X]
    (l : List X) (hcover : ∀ x : X, x ∈ l) (hnodup : l.Nodup) :
    Nat.card X = l.length := by
  exact Nat.le_antisymm (natCard_le_length_of_cover l hcover)
    (length_le_natCard_of_nodup l hnodup)

/-- Ordinary representatives certify a quotient-subtype cardinality.  Coverage
is required only for classes satisfying the predicate, and nodup is required
of the quotient classes rather than of the raw representatives. -/
lemma natCard_quotient_subtype_eq_length_of_reps
    {X : Type*} [Finite X] (s : Setoid X) (P : X → Prop) (reps : List X)
    (hP : ∀ x ∈ reps, P x)
    (hcover : ∀ y : Quotient s, (∃ x, Quotient.mk s x = y ∧ P x) →
      ∃ x ∈ reps, Quotient.mk s x = y)
    (hnodup : (reps.map (Quotient.mk s)).Nodup) :
    Nat.card {y : Quotient s // ∃ x, Quotient.mk s x = y ∧ P x} = reps.length := by
  classical
  let f : {x // x ∈ reps} →
      {y : Quotient s // ∃ x, Quotient.mk s x = y ∧ P x} := fun a =>
    ⟨Quotient.mk s a.1, ⟨a.1, rfl, hP a.1 a.2⟩⟩
  let l : List {y : Quotient s // ∃ x, Quotient.mk s x = y ∧ P x} :=
    reps.attach.map f
  have hl_cover : ∀ y, y ∈ l := by
    intro y
    rcases hcover y.1 y.2 with ⟨x, hxreps, hxy⟩
    let a : {x // x ∈ reps} := ⟨x, hxreps⟩
    have hf : f a = y := by
      apply Subtype.ext
      exact hxy
    rw [← hf]
    exact List.mem_map.mpr ⟨a, List.mem_attach _ _, rfl⟩
  have hval : l.map Subtype.val = reps.map (Quotient.mk s) := by
    simp only [l, List.map_map, Function.comp_def, f,
      List.attach_map_subtype_val]
    conv_rhs => rw [← List.attach_map_subtype_val reps]
    rw [List.map_map]
    rfl
  have hl_nodup : l.Nodup := by
    apply List.Nodup.of_map Subtype.val
    rw [hval]
    exact hnodup
  have hcard : Nat.card {y : Quotient s // ∃ x, Quotient.mk s x = y ∧ P x} =
      l.length := natCard_eq_length_of_cover_of_nodup l hl_cover hl_nodup
  calc
    Nat.card {y : Quotient s // ∃ x, Quotient.mk s x = y ∧ P x} = l.length := hcard
    _ = reps.length := by simp only [l, List.length_map, List.length_attach]

variable {F : Type*} [Field F]

/-- The upper-bound half of a certificate for `g4NegOrbitCountPaper`. -/
lemma g4NegOrbitCountPaper_le_length_of_cover [Finite F]
    (l : List {x : Quotient (g4OrbitSetoidPaper F) //
      ∃ α : P4c F, Quotient.mk (g4OrbitSetoidPaper F) α = x ∧ ¬ IsFZPD4 α})
    (hcover : ∀ x, x ∈ l) :
    g4NegOrbitCountPaper F ≤ l.length := by
  classical
  exact natCard_le_length_of_cover l hcover

/-- The lower-bound half of a certificate for `g4NegOrbitCountPaper`. -/
lemma length_le_g4NegOrbitCountPaper_of_nodup [Finite F]
    (l : List {x : Quotient (g4OrbitSetoidPaper F) //
      ∃ α : P4c F, Quotient.mk (g4OrbitSetoidPaper F) α = x ∧ ¬ IsFZPD4 α})
    (hnodup : l.Nodup) :
    l.length ≤ g4NegOrbitCountPaper F := by
  exact length_le_natCard_of_nodup l hnodup

/-- A list certificate with both coverage and nodup proves the exact corrected
negative `G₄`-orbit count. -/
lemma g4NegOrbitCountPaper_eq_length_of_cover_of_nodup [Finite F]
    (l : List {x : Quotient (g4OrbitSetoidPaper F) //
      ∃ α : P4c F, Quotient.mk (g4OrbitSetoidPaper F) α = x ∧ ¬ IsFZPD4 α})
    (hcover : ∀ x, x ∈ l) (hnodup : l.Nodup) :
    g4NegOrbitCountPaper F = l.length := by
  classical
  exact natCard_eq_length_of_cover_of_nodup l hcover hnodup

/-- Ordinary negative representatives with complete orbit coverage and distinct
quotient classes certify the exact corrected negative `G₄`-orbit count. -/
lemma g4NegOrbitCountPaper_eq_length_of_reps [Finite F]
    (reps : List (P4c F)) (hneg : ∀ α ∈ reps, ¬ IsFZPD4 α)
    (hcover : ∀ y : Quotient (g4OrbitSetoidPaper F),
      (∃ α : P4c F, Quotient.mk (g4OrbitSetoidPaper F) α = y ∧ ¬ IsFZPD4 α) →
      ∃ α ∈ reps, Quotient.mk (g4OrbitSetoidPaper F) α = y)
    (hnodup : (reps.map (Quotient.mk (g4OrbitSetoidPaper F))).Nodup) :
    g4NegOrbitCountPaper F = reps.length := by
  exact natCard_quotient_subtype_eq_length_of_reps (g4OrbitSetoidPaper F)
    (fun α : P4c F => ¬ IsFZPD4 α) reps hneg hcover hnodup

/-! ## Negativity is invariant along the corrected orbit relation -/

/-- Scalar multiplication commutes with conversion to permutation coefficients. -/
lemma coeffP4_smul_eq_scalarCoeff (c : F) (α : P4c F) :
    coeffP4 (c • α) = Zpd.FZPDM2.M8.scalarCoeff c (coeffP4 α) := by
  rfl

/-- Addition commutes with conversion to permutation coefficients. -/
lemma coeffP4_add_eq (α β : P4c F) :
    coeffP4 (α + β) = coeffP4 α + coeffP4 β := by
  rfl

/-- The standard polynomial has zero evaluation in the permutation model. -/
lemma evalMap_coeffP4_s4Coeff (x : Fin 4 → M2 F) :
    evalMap (coeffP4 (s4Coeff F)) x = 0 := by
  rw [evalMap_coeffP4_apply]
  exact Zpd.M2Deg4.s4_eval_zero x

/-- Nonzero scaling preserves `IsFZPD4`. -/
lemma isFZPD4_smul_iff {c : F} (hc : c ≠ 0) (α : P4c F) :
    IsFZPD4 (c • α) ↔ IsFZPD4 α := by
  rw [isFZPD4_iff_isFZPDGen_coeffP4, isFZPD4_iff_isFZPDGen_coeffP4,
    coeffP4_smul_eq_scalarCoeff]
  exact Zpd.FZPDM2.M8.isFZPDGen_scalarCoeff_iff c hc (coeffP4 α)

/-- Corrected variable relabelling preserves `IsFZPD4`. -/
lemma isFZPD4_paperRelabel4_iff (π : Equiv.Perm (Fin 4)) (α : P4c F) :
    IsFZPD4 (paperRelabel4 π α) ↔ IsFZPD4 α := by
  rw [isFZPD4_iff_isFZPDGen_coeffP4, isFZPD4_iff_isFZPDGen_coeffP4,
    Zpd.FZPDM2.V0F3.coeffP4_paperRelabel4]
  exact Zpd.FZPDM2.M8.isFZPDGen_permCoeffGen_iff π (coeffP4 α)

/-- Word reversal preserves `IsFZPD4`. -/
lemma isFZPD4_rev4_iff (α : P4c F) :
    IsFZPD4 (rev4 α) ↔ IsFZPD4 α := by
  rw [isFZPD4_iff_isFZPDGen_coeffP4, isFZPD4_iff_isFZPDGen_coeffP4,
    Zpd.FZPDM2.V0F3.coeffP4_rev4]
  exact Zpd.FZPDM2.M8.isFZPDGen_revCoeffGen_iff (coeffP4 α)

/-- Adding the standard polynomial preserves `IsFZPD4`. -/
lemma isFZPD4_add_s4Coeff_iff (α : P4c F) :
    IsFZPD4 (α + s4Coeff F) ↔ IsFZPD4 α := by
  rw [isFZPD4_iff_isFZPDGen_coeffP4, isFZPD4_iff_isFZPDGen_coeffP4,
    coeffP4_add_eq]
  exact Zpd.FZPDM2.M8.isFZPDGen_add_identity_iff (coeffP4 α)
    (coeffP4 (s4Coeff F)) evalMap_coeffP4_s4Coeff

/-- The identically zero quartic form is `f`-zpd. -/
lemma isFZPD4_zero : IsFZPD4 (0 : P4c F) := by
  intro φ hφ
  refine ⟨0, fun x => ?_⟩
  have hz : eval4 (0 : P4c F) x = 0 := Zpd.M2Deg4.evalP4_zero x
  have hzero : φ x = 0 := hφ x hz
  rw [hz, LinearMap.zero_apply]
  exact hzero

/-- The standard polynomial is `f`-zpd because it is identically zero on `M₂`. -/
lemma isFZPD4_s4Coeff : IsFZPD4 (s4Coeff F) := by
  have h := (isFZPD4_add_s4Coeff_iff (0 : P4c F)).mpr isFZPD4_zero
  simpa only [zero_add] using h

/-- Every member of the scalar class `Fs₄` is `f`-zpd. -/
lemma isFZPD4_of_mem_span_s4 (α : P4c F)
    (hα : α ∈ Submodule.span F {s4Coeff F}) : IsFZPD4 α := by
  rcases Submodule.mem_span_singleton.mp hα with ⟨c, rfl⟩
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact isFZPD4_zero
  · exact (isFZPD4_smul_iff hc (s4Coeff F)).mpr isFZPD4_s4Coeff

/-- Every generator of the corrected relation preserves `IsFZPD4`. -/
lemma isFZPD4_iff_of_g4StepPaper {α β : P4c F}
    (h : g4StepPaper F α β) :
    IsFZPD4 β ↔ IsFZPD4 α := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl | rfl
  · exact isFZPD4_smul_iff hc α
  · exact isFZPD4_paperRelabel4_iff π α
  · exact isFZPD4_rev4_iff α
  · exact isFZPD4_add_s4Coeff_iff α

/-- Positivity, and hence negativity, is constant on a corrected `G₄` orbit. -/
lemma isFZPD4_iff_of_eqvGen {α β : P4c F}
    (h : Relation.EqvGen (g4StepPaper F) α β) :
    IsFZPD4 β ↔ IsFZPD4 α := by
  induction h with
  | refl => exact Iff.rfl
  | rel _ _ hstep => exact isFZPD4_iff_of_g4StepPaper hstep
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih2.trans ih1

/-- The existential negative-orbit predicate can be tested on any chosen
representative of the orbit. -/
lemma negative_orbit_witness_iff {x : Quotient (g4OrbitSetoidPaper F)}
    (α : P4c F) (hx : Quotient.mk (g4OrbitSetoidPaper F) α = x) :
    (∃ β : P4c F, Quotient.mk (g4OrbitSetoidPaper F) β = x ∧ ¬ IsFZPD4 β) ↔
      ¬ IsFZPD4 α := by
  constructor
  · rintro ⟨β, hβ, hneg⟩
    have hrel : Relation.EqvGen (g4StepPaper F) β α := Quotient.exact (hβ.trans hx.symm)
    exact (not_congr (isFZPD4_iff_of_eqvGen hrel)).mpr hneg
  · intro hneg
    exact ⟨α, hx, hneg⟩

/-- Equality of quotient classes gives equality of their negativity status. -/
lemma not_isFZPD4_iff_of_quotient_eq {α β : P4c F}
    (h : Quotient.mk (g4OrbitSetoidPaper F) α =
      Quotient.mk (g4OrbitSetoidPaper F) β) :
    (¬ IsFZPD4 α) ↔ (¬ IsFZPD4 β) := by
  have hrel : Relation.EqvGen (g4StepPaper F) α β := Quotient.exact h
  exact (not_congr (isFZPD4_iff_of_eqvGen hrel)).symm

/-- No negative corrected orbit is the excluded scalar class.  In particular,
the negative count is bounded by the projective count by an explicit injection
on orbit subtypes. -/
lemma g4NegOrbitCountPaper_le_g4ProjOrbitCountPaper [Finite F] :
    g4NegOrbitCountPaper F ≤ g4ProjOrbitCountPaper F := by
  classical
  let f : {x : Quotient (g4OrbitSetoidPaper F) //
      ∃ α : P4c F, Quotient.mk (g4OrbitSetoidPaper F) α = x ∧ ¬ IsFZPD4 α} →
      {x : Quotient (g4OrbitSetoidPaper F) //
      ∃ α : P4c F, α ∉ Submodule.span F {s4Coeff F} ∧
        Quotient.mk (g4OrbitSetoidPaper F) α = x} := fun x =>
    ⟨x.1, by
      rcases x.2 with ⟨α, hαx, hneg⟩
      refine ⟨α, ?_, hαx⟩
      intro hmem
      exact hneg (isFZPD4_of_mem_span_s4 α hmem)⟩
  apply Nat.card_le_card_of_injective f
  intro x y hxy
  have hxy' : (f x).1 = (f y).1 := congrArg (fun z => z.1) hxy
  exact Subtype.ext hxy'

/-! ## The coefficient sum is also an orbit invariant -/

/-- Scalar multiplication acts on `sum4` by multiplication. -/
lemma sum4_smul_eq (c : F) (α : P4c F) :
    sum4 (c • α) = c * sum4 α := by
  change (∑ i, c * α i) = c * ∑ i, α i
  rw [Finset.mul_sum]

/-- Addition of coefficient vectors adds their coefficient sums. -/
lemma sum4_add_eq (α β : P4c F) :
    sum4 (α + β) = sum4 α + sum4 β := by
  exact Finset.sum_add_distrib

/-- The corrected linear word action preserves the coefficient sum. -/
lemma sum4_actG4 (g : Zpd.FZPDM2.OrbitDeg4M9.G4Paper) (α : P4c F) :
    sum4 (Zpd.FZPDM2.OrbitDeg4M9.actG4 g α) = sum4 α := by
  change (∑ i, α ((Zpd.FZPDM2.OrbitDeg4M9.g4IdxEquiv g).symm i)) = ∑ i, α i
  exact Equiv.sum_comp (Zpd.FZPDM2.OrbitDeg4M9.g4IdxEquiv g).symm α

/-- Corrected relabelling preserves `sum4`. -/
lemma sum4_paperRelabel4 (π : Equiv.Perm (Fin 4)) (α : P4c F) :
    sum4 (paperRelabel4 π α) = sum4 α := by
  rw [Zpd.FZPDM2.OrbitDeg4M9.paperRelabel4_eq_actG4]
  exact sum4_actG4 (π, 1) α

/-- Word reversal preserves `sum4`. -/
lemma sum4_rev4 (α : P4c F) : sum4 (rev4 α) = sum4 α := by
  rw [Zpd.FZPDM2.OrbitDeg4M9.paperRev4_eq_actG4]
  exact sum4_actG4 (1, Equiv.swap (0 : Fin 2) 1) α

/-- The coefficients of `s₄` have sum zero over every field. -/
lemma sum4_s4Coeff : sum4 (s4Coeff F) = 0 := by
  apply (paper_lem_deg4_trace_equiv F (s4Coeff F)).1.mp
  change Zpd.M2Deg4.evalP4 (s4Coeff F) ![I2 F, I2 F, I2 F, I2 F] = 0
  exact Zpd.M2Deg4.s4_eval_zero _

/-- Adding `s₄` does not change the coefficient sum. -/
lemma sum4_add_s4Coeff (α : P4c F) :
    sum4 (α + s4Coeff F) = sum4 α := by
  rw [sum4_add_eq, sum4_s4Coeff, add_zero]

/-- Vanishing of `sum4` is invariant under every corrected orbit generator. -/
lemma sum4_eq_zero_iff_of_g4StepPaper {α β : P4c F}
    (h : g4StepPaper F α β) : sum4 β = 0 ↔ sum4 α = 0 := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl | rfl
  · rw [sum4_smul_eq]
    exact mul_eq_zero_iff_left hc
  · rw [sum4_paperRelabel4]
  · rw [sum4_rev4]
  · rw [sum4_add_s4Coeff]

/-- Vanishing of `sum4` is constant on every corrected `G₄` orbit. -/
lemma sum4_eq_zero_iff_of_eqvGen {α β : P4c F}
    (h : Relation.EqvGen (g4StepPaper F) α β) :
    sum4 β = 0 ↔ sum4 α = 0 := by
  induction h with
  | refl => exact Iff.rfl
  | rel _ _ hstep => exact sum4_eq_zero_iff_of_g4StepPaper hstep
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih2.trans ih1

/-- Equality of corrected quotient classes identifies their trace-zero status. -/
lemma sum4_eq_zero_iff_of_quotient_eq {α β : P4c F}
    (h : Quotient.mk (g4OrbitSetoidPaper F) α =
      Quotient.mk (g4OrbitSetoidPaper F) β) :
    sum4 α = 0 ↔ sum4 β = 0 := by
  have hrel : Relation.EqvGen (g4StepPaper F) α β := Quotient.exact h
  exact (sum4_eq_zero_iff_of_eqvGen hrel).symm

/-! ## The same representative and cardinality interfaces for `V₀` -/

/-- Every generator of the corrected relation on `V₀` preserves `IsFZPD4`. -/
lemma isFZPD4_iff_of_g4StepV0Paper {α β : V0Space F}
    (h : g4StepV0Paper F α β) :
    IsFZPD4 (β : P4c F) ↔ IsFZPD4 (α : P4c F) := by
  rcases h with ⟨c, hc, hβ⟩ | ⟨π, hβ⟩ | hβ | hβ
  · rw [hβ]
    exact isFZPD4_smul_iff hc (α : P4c F)
  · rw [hβ]
    exact isFZPD4_paperRelabel4_iff π (α : P4c F)
  · rw [hβ]
    exact isFZPD4_rev4_iff (α : P4c F)
  · rw [hβ]
    exact isFZPD4_add_s4Coeff_iff (α : P4c F)

/-- Positivity is constant on a corrected `G₄` orbit in `V₀`. -/
lemma isFZPD4_iff_of_eqvGenV0 {α β : V0Space F}
    (h : Relation.EqvGen (g4StepV0Paper F) α β) :
    IsFZPD4 (β : P4c F) ↔ IsFZPD4 (α : P4c F) := by
  induction h with
  | refl => exact Iff.rfl
  | rel _ _ hstep => exact isFZPD4_iff_of_g4StepV0Paper hstep
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih2.trans ih1

/-- The negative `V₀` orbit predicate can be tested on any representative. -/
lemma negative_v0Orbit_witness_iff {x : Quotient (g4OrbitSetoidV0Paper F)}
    (α : V0Space F) (hx : Quotient.mk (g4OrbitSetoidV0Paper F) α = x) :
    (∃ β : V0Space F, Quotient.mk (g4OrbitSetoidV0Paper F) β = x ∧
      ¬ IsFZPD4 (β : P4c F)) ↔ ¬ IsFZPD4 (α : P4c F) := by
  constructor
  · rintro ⟨β, hβ, hneg⟩
    have hrel : Relation.EqvGen (g4StepV0Paper F) β α :=
      Quotient.exact (hβ.trans hx.symm)
    exact (not_congr (isFZPD4_iff_of_eqvGenV0 hrel)).mpr hneg
  · intro hneg
    exact ⟨α, hx, hneg⟩

/-- The negative `V₀` count is bounded by the corrected projective total.
The same representative gives an explicit injection, since the excluded scalar
class is positive. -/
lemma v0NegOrbitCountPaper_le_v0OrbitCountPaper [Finite F] :
    v0NegOrbitCountPaper F ≤ v0OrbitCountPaper F := by
  classical
  let f : {x : Quotient (g4OrbitSetoidV0Paper F) //
      ∃ α : V0Space F, Quotient.mk (g4OrbitSetoidV0Paper F) α = x ∧
        ¬ IsFZPD4 (α : P4c F)} →
      {x : Quotient (g4OrbitSetoidV0Paper F) //
      ∃ α : V0Space F, (α : P4c F) ∉ Submodule.span F {s4Coeff F} ∧
        Quotient.mk (g4OrbitSetoidV0Paper F) α = x} := fun x =>
    ⟨x.1, by
      rcases x.2 with ⟨α, hαx, hneg⟩
      refine ⟨α, ?_, hαx⟩
      intro hmem
      exact hneg (isFZPD4_of_mem_span_s4 (α : P4c F) hmem)⟩
  apply Nat.card_le_card_of_injective f
  intro x y hxy
  have hxy' : (f x).1 = (f y).1 := congrArg (fun z => z.1) hxy
  exact Subtype.ext hxy'

/-- Coverage upper bound for the corrected negative `V₀` orbit count. -/
lemma v0NegOrbitCountPaper_le_length_of_cover [Finite F]
    (l : List {x : Quotient (g4OrbitSetoidV0Paper F) //
      ∃ α : V0Space F, Quotient.mk (g4OrbitSetoidV0Paper F) α = x ∧
        ¬ IsFZPD4 (α : P4c F)})
    (hcover : ∀ x, x ∈ l) :
    v0NegOrbitCountPaper F ≤ l.length := by
  classical
  exact natCard_le_length_of_cover l hcover

/-- Nodup lower bound for the corrected negative `V₀` orbit count. -/
lemma length_le_v0NegOrbitCountPaper_of_nodup [Finite F]
    (l : List {x : Quotient (g4OrbitSetoidV0Paper F) //
      ∃ α : V0Space F, Quotient.mk (g4OrbitSetoidV0Paper F) α = x ∧
        ¬ IsFZPD4 (α : P4c F)})
    (hnodup : l.Nodup) :
    l.length ≤ v0NegOrbitCountPaper F := by
  exact length_le_natCard_of_nodup l hnodup

/-- Exact list-certificate theorem for the corrected negative `V₀` orbit count. -/
lemma v0NegOrbitCountPaper_eq_length_of_cover_of_nodup [Finite F]
    (l : List {x : Quotient (g4OrbitSetoidV0Paper F) //
      ∃ α : V0Space F, Quotient.mk (g4OrbitSetoidV0Paper F) α = x ∧
        ¬ IsFZPD4 (α : P4c F)})
    (hcover : ∀ x, x ∈ l) (hnodup : l.Nodup) :
    v0NegOrbitCountPaper F = l.length := by
  classical
  exact natCard_eq_length_of_cover_of_nodup l hcover hnodup

/-- Ordinary negative `V₀` representatives with complete orbit coverage and
distinct quotient classes certify the exact corrected negative orbit count. -/
lemma v0NegOrbitCountPaper_eq_length_of_reps [Finite F]
    (reps : List (V0Space F))
    (hneg : ∀ α ∈ reps, ¬ IsFZPD4 (α : P4c F))
    (hcover : ∀ y : Quotient (g4OrbitSetoidV0Paper F),
      (∃ α : V0Space F, Quotient.mk (g4OrbitSetoidV0Paper F) α = y ∧
        ¬ IsFZPD4 (α : P4c F)) →
      ∃ α ∈ reps, Quotient.mk (g4OrbitSetoidV0Paper F) α = y)
    (hnodup : (reps.map (Quotient.mk (g4OrbitSetoidV0Paper F))).Nodup) :
    v0NegOrbitCountPaper F = reps.length := by
  exact natCard_quotient_subtype_eq_length_of_reps (g4OrbitSetoidV0Paper F)
    (fun α : V0Space F => ¬ IsFZPD4 (α : P4c F)) reps hneg hcover hnodup

/-! ## Projective support strata -/

/-- Negativity is scale invariant in the sense used by the support-count module. -/
lemma scaleInvariant_not_isFZPD4 :
    Zpd.FzpdM2.SupportF3.ScaleInvariant (fun α : P4c F => ¬ IsFZPD4 α) := by
  intro c α hc hneg
  exact (not_congr (isFZPD4_smul_iff hc α)).mpr hneg

/-- On a scale-invariant support stratum, the existential negative projective
predicate is equivalent to negativity of any chosen nonzero representative. -/
lemma projective_support_negative_witness_iff
    {P : P4c F → Prop} (hP : Zpd.FzpdM2.SupportF3.ScaleInvariant P)
    {x : Quotient (projSetoid4 F)} (α : P4c F) (hα : α ≠ 0)
    (hx : Quotient.mk (projSetoid4 F) α = x) :
    (∃ β : P4c F, β ≠ 0 ∧ P β ∧ Quotient.mk (projSetoid4 F) β = x ∧
      ¬ IsFZPD4 β) ↔ (P α ∧ ¬ IsFZPD4 α) := by
  constructor
  · rintro ⟨β, _hβ0, hPβ, hβ, hnegβ⟩
    rcases Quotient.exact (hβ.trans hx.symm) with ⟨c, hc, hαeq⟩
    have hPα : P α := by
      rw [hαeq]
      exact hP c β hc hPβ
    have hnegα : ¬ IsFZPD4 α := by
      rw [hαeq]
      exact (not_congr (isFZPD4_smul_iff hc β)).mpr hnegβ
    exact ⟨hPα, hnegα⟩
  · rintro ⟨hPα, hnegα⟩
    exact ⟨α, hα, hPα, hx, hnegα⟩

/-- A two-point smoke test of the exact-list theorem, with coverage and nodup
kept as separate kernel-checked premises. -/
lemma natCard_two_point_subtype :
    Nat.card {x : Fin 4 // x = 0 ∨ x = 1} = 2 := by
  let l : List {x : Fin 4 // x = 0 ∨ x = 1} :=
    [⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩]
  have hcover : ∀ x, x ∈ l := by
    exact of_decide_eq_true rfl
  have hnodup : l.Nodup := by
    exact of_decide_eq_true rfl
  have hcard : Nat.card {x : Fin 4 // x = 0 ∨ x = 1} = l.length :=
    natCard_eq_length_of_cover_of_nodup l hcover hnodup
  exact hcard

#print axioms Zpd.FzpdM2.ExactCountCertificate.natCard_eq_length_of_cover_of_nodup
#print axioms Zpd.FzpdM2.ExactCountCertificate.natCard_quotient_subtype_eq_length_of_reps
#print axioms Zpd.FzpdM2.ExactCountCertificate.g4NegOrbitCountPaper_eq_length_of_cover_of_nodup
#print axioms Zpd.FzpdM2.ExactCountCertificate.g4NegOrbitCountPaper_eq_length_of_reps
#print axioms Zpd.FzpdM2.ExactCountCertificate.isFZPD4_iff_of_eqvGen
#print axioms Zpd.FzpdM2.ExactCountCertificate.negative_orbit_witness_iff
#print axioms Zpd.FzpdM2.ExactCountCertificate.isFZPD4_zero
#print axioms Zpd.FzpdM2.ExactCountCertificate.isFZPD4_s4Coeff
#print axioms Zpd.FzpdM2.ExactCountCertificate.isFZPD4_of_mem_span_s4
#print axioms Zpd.FzpdM2.ExactCountCertificate.g4NegOrbitCountPaper_le_g4ProjOrbitCountPaper
#print axioms Zpd.FzpdM2.ExactCountCertificate.sum4_s4Coeff
#print axioms Zpd.FzpdM2.ExactCountCertificate.sum4_eq_zero_iff_of_eqvGen
#print axioms Zpd.FzpdM2.ExactCountCertificate.sum4_eq_zero_iff_of_quotient_eq
#print axioms Zpd.FzpdM2.ExactCountCertificate.isFZPD4_iff_of_eqvGenV0
#print axioms Zpd.FzpdM2.ExactCountCertificate.negative_v0Orbit_witness_iff
#print axioms Zpd.FzpdM2.ExactCountCertificate.v0NegOrbitCountPaper_le_v0OrbitCountPaper
#print axioms Zpd.FzpdM2.ExactCountCertificate.v0NegOrbitCountPaper_eq_length_of_cover_of_nodup
#print axioms Zpd.FzpdM2.ExactCountCertificate.v0NegOrbitCountPaper_eq_length_of_reps
#print axioms Zpd.FzpdM2.ExactCountCertificate.scaleInvariant_not_isFZPD4
#print axioms Zpd.FzpdM2.ExactCountCertificate.projective_support_negative_witness_iff
#print axioms Zpd.FzpdM2.ExactCountCertificate.natCard_two_point_subtype

end Zpd.FzpdM2.ExactCountCertificate
