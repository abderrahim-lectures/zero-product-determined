import Research.Zpd.Support4Second
import Research.Zpd.Support4ExampleOrbit

/-!
# Distinctness of the two certified support-four orbits

Within support four, an `s₄` translation would have at least twenty nonzero
coordinates and hence cannot occur.  Scaling, relabelling, and reversal
preserve the property that every variable occurs at the first and at the last
slot of some supported word.  The support `{0,7,16,23}` has this property,
whereas `{0,1,2,3}` does not, so their restricted corrected orbits differ.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

namespace Zpd.FzpdM2.Sparse4

local notation "F3" => ZMod 3

/-- Every permutation of every lexicographic word occurs in the word list. -/
lemma exists_word_relabel (π : Equiv.Perm (Fin 4)) (k : Fin 24) :
    ∃ j : Fin 24, ∀ i, Zpd.M2Deg4.w4 j i = π (Zpd.M2Deg4.w4 k i) := by
  obtain ⟨j, hj⟩ := Zpd.FzpdM2.w4perm_bijective.surjective
    (π * Zpd.FZPDM2.w4perm k)
  refine ⟨j, fun i => ?_⟩
  have hi := congrArg (fun e : Equiv.Perm (Fin 4) => e i) hj
  simpa only [Zpd.FZPDM2.w4perm_apply, Equiv.Perm.mul_apply] using hi

/-- Every reversal of every lexicographic word occurs in the word list. -/
lemma exists_word_reverse (k : Fin 24) :
    ∃ j : Fin 24, ∀ i, Zpd.M2Deg4.w4 j i =
      Zpd.M2Deg4.w4 k (Fin.revPerm i) := by
  obtain ⟨j, hj⟩ := Zpd.FzpdM2.w4perm_bijective.surjective
    (Zpd.FZPDM2.w4perm k * Fin.revPerm)
  refine ⟨j, fun i => ?_⟩
  have hi := congrArg (fun e : Equiv.Perm (Fin 4) => e i) hj
  simpa only [Zpd.FZPDM2.w4perm_apply, Equiv.Perm.mul_apply] using hi

/-- Every variable occurs at each end of some supported word. -/
def EndIncidence (α : P4c F3) : Prop :=
  (∀ v, ∃ j, j ∈ SupportF3.support4 α ∧ Zpd.M2Deg4.w4 j 0 = v) ∧
  (∀ v, ∃ j, j ∈ SupportF3.support4 α ∧ Zpd.M2Deg4.w4 j 3 = v)

/-- Nonzero scaling preserves end incidence because it preserves support. -/
lemma endIncidence_smul {c : F3} (hc : c ≠ 0) (α : P4c F3) :
    EndIncidence (c • α) ↔ EndIncidence α := by
  unfold EndIncidence
  rw [SupportF3.support4_smul hc]

/-- Relabelling transports end incidence in the forward direction. -/
lemma endIncidence_paperRelabel4_forward (π : Equiv.Perm (Fin 4))
    (α : P4c F3) (h : EndIncidence α) :
    EndIncidence (paperRelabel4 π α) := by
  rcases h with ⟨hfirst, hlast⟩
  constructor
  · intro v
    obtain ⟨k, hk, hkv⟩ := hfirst (π⁻¹ v)
    obtain ⟨j, hj⟩ := exists_word_relabel π k
    refine ⟨j, ?_, ?_⟩
    · apply (SupportF3.mem_support4 _ _).mpr
      change α (w4idx (fun i => π⁻¹ (Zpd.M2Deg4.w4 j i))) ≠ 0
      have hidx : (fun i => π⁻¹ (Zpd.M2Deg4.w4 j i)) =
          Zpd.M2Deg4.w4 k := by
        funext i
        rw [hj i]
        change π.symm (π (Zpd.M2Deg4.w4 k i)) = Zpd.M2Deg4.w4 k i
        exact π.symm_apply_apply _
      rw [hidx, w4idx_w4]
      exact (SupportF3.mem_support4 _ _).mp hk
    · rw [hj 0, hkv]
      change π (π.symm v) = v
      exact π.apply_symm_apply v
  · intro v
    obtain ⟨k, hk, hkv⟩ := hlast (π⁻¹ v)
    obtain ⟨j, hj⟩ := exists_word_relabel π k
    refine ⟨j, ?_, ?_⟩
    · apply (SupportF3.mem_support4 _ _).mpr
      change α (w4idx (fun i => π⁻¹ (Zpd.M2Deg4.w4 j i))) ≠ 0
      have hidx : (fun i => π⁻¹ (Zpd.M2Deg4.w4 j i)) =
          Zpd.M2Deg4.w4 k := by
        funext i
        rw [hj i]
        change π.symm (π (Zpd.M2Deg4.w4 k i)) = Zpd.M2Deg4.w4 k i
        exact π.symm_apply_apply _
      rw [hidx, w4idx_w4]
      exact (SupportF3.mem_support4 _ _).mp hk
    · rw [hj 3, hkv]
      change π (π.symm v) = v
      exact π.apply_symm_apply v

/-- Applying a relabelling and then its inverse returns the original vector. -/
lemma paperRelabel4_inverse_apply (π : Equiv.Perm (Fin 4)) (α : P4c F3) :
    paperRelabel4 π⁻¹ (paperRelabel4 π α) = α := by
  rw [Zpd.FZPDM2.OrbitDeg4M9.paperRelabel4_eq_actG4,
    Zpd.FZPDM2.OrbitDeg4M9.paperRelabel4_eq_actG4,
    ← Zpd.FZPDM2.OrbitDeg4M9.actG4_mul_apply]
  have hg : (((π⁻¹, 1) * (π, 1)) :
      Zpd.FZPDM2.OrbitDeg4M9.G4Paper) = 1 := by
    apply Prod.ext
    · exact inv_mul_cancel π
    · rfl
  rw [hg, Zpd.FZPDM2.OrbitDeg4M9.actG4_one_apply]

/-- Relabelling preserves end incidence in both directions. -/
lemma endIncidence_paperRelabel4 (π : Equiv.Perm (Fin 4)) (α : P4c F3) :
    EndIncidence (paperRelabel4 π α) ↔ EndIncidence α := by
  constructor
  · intro h
    have h' := endIncidence_paperRelabel4_forward π⁻¹ (paperRelabel4 π α) h
    rw [paperRelabel4_inverse_apply] at h'
    exact h'
  · exact endIncidence_paperRelabel4_forward π α

/-- Reversal transports end incidence, exchanging the two end conditions. -/
lemma endIncidence_rev4_forward (α : P4c F3) (h : EndIncidence α) :
    EndIncidence (rev4 α) := by
  rcases h with ⟨hfirst, hlast⟩
  constructor
  · intro v
    obtain ⟨k, hk, hkv⟩ := hlast v
    obtain ⟨j, hj⟩ := exists_word_reverse k
    refine ⟨j, ?_, ?_⟩
    · apply (SupportF3.mem_support4 _ _).mpr
      change α (w4idx (fun i => Zpd.M2Deg4.w4 j (Fin.revPerm i))) ≠ 0
      have hidx : (fun i => Zpd.M2Deg4.w4 j (Fin.revPerm i)) =
          Zpd.M2Deg4.w4 k := by
        funext i
        rw [hj (Fin.revPerm i)]
        change Zpd.M2Deg4.w4 k (Fin.revPerm (Fin.revPerm i)) =
          Zpd.M2Deg4.w4 k i
        rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_rev]
      rw [hidx, w4idx_w4]
      exact (SupportF3.mem_support4 _ _).mp hk
    · rw [hj 0]
      exact hkv
  · intro v
    obtain ⟨k, hk, hkv⟩ := hfirst v
    obtain ⟨j, hj⟩ := exists_word_reverse k
    refine ⟨j, ?_, ?_⟩
    · apply (SupportF3.mem_support4 _ _).mpr
      change α (w4idx (fun i => Zpd.M2Deg4.w4 j (Fin.revPerm i))) ≠ 0
      have hidx : (fun i => Zpd.M2Deg4.w4 j (Fin.revPerm i)) =
          Zpd.M2Deg4.w4 k := by
        funext i
        rw [hj (Fin.revPerm i)]
        change Zpd.M2Deg4.w4 k (Fin.revPerm (Fin.revPerm i)) =
          Zpd.M2Deg4.w4 k i
        rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_rev]
      rw [hidx, w4idx_w4]
      exact (SupportF3.mem_support4 _ _).mp hk
    · rw [hj 3]
      exact hkv

/-- Two reversals return the original coefficient vector. -/
lemma rev4_rev4_apply (α : P4c F3) : rev4 (rev4 α) = α := by
  rw [Zpd.FZPDM2.OrbitDeg4M9.paperRev4_eq_actG4,
    Zpd.FZPDM2.OrbitDeg4M9.paperRev4_eq_actG4,
    ← Zpd.FZPDM2.OrbitDeg4M9.actG4_mul_apply]
  have hg : (((1, Equiv.swap (0 : Fin 2) 1) *
      (1, Equiv.swap (0 : Fin 2) 1)) :
      Zpd.FZPDM2.OrbitDeg4M9.G4Paper) = 1 := by
    exact of_decide_eq_true rfl
  rw [hg, Zpd.FZPDM2.OrbitDeg4M9.actG4_one_apply]

/-- Reversal preserves end incidence in both directions. -/
lemma endIncidence_rev4 (α : P4c F3) :
    EndIncidence (rev4 α) ↔ EndIncidence α := by
  constructor
  · intro h
    have h' := endIncidence_rev4_forward (rev4 α) h
    rw [rev4_rev4_apply] at h'
    exact h'
  · exact endIncidence_rev4_forward α

/-- Adding `s₄` makes every coordinate outside the original support nonzero. -/
lemma support_add_s4_compl_subset (α : P4c F3) :
    (SupportF3.support4 α)ᶜ ⊆ SupportF3.support4 (α + s4Coeff F3) := by
  intro j hj
  have hjnot : j ∉ SupportF3.support4 α := Finset.mem_compl.mp hj
  have hzero : α j = 0 := by
    by_contra hne
    exact hjnot ((SupportF3.mem_support4 α j).mpr hne)
  apply (SupportF3.mem_support4 _ _).mpr
  change α j + s4Coeff F3 j ≠ 0
  rw [hzero, zero_add]
  fin_cases j <;> exact of_decide_eq_true rfl

/-- A support-four vector cannot remain support four after adding `s₄`. -/
lemma supportSize4_add_s4_ne {α : P4c F3} (hα : supportSize4 α = 4) :
    supportSize4 (α + s4Coeff F3) ≠ 4 := by
  have hsub := support_add_s4_compl_subset α
  have hcard := Finset.card_le_card hsub
  have hcompl : ((SupportF3.support4 α)ᶜ).card = 20 := by
    rw [Finset.card_compl, Fintype.card_fin,
      ← SupportF3.supportSize4_eq_card_support4, hα]
  rw [hcompl, ← SupportF3.supportSize4_eq_card_support4] at hcard
  intro hfour
  rw [hfour] at hcard
  have hnot : ¬ 20 ≤ 4 := by exact of_decide_eq_true rfl
  exact hnot hcard

/-- Every corrected generator inside support four preserves end incidence. -/
lemma endIncidence_iff_of_support4_step {α β : P4c F3}
    (hα : supportSize4 α = 4) (hβ : supportSize4 β = 4)
    (hstep : g4StepPaper F3 α β) : EndIncidence α ↔ EndIncidence β := by
  rcases hstep with hscale | hrelabel | hrev | htranslate
  · obtain ⟨c, hc, rfl⟩ := hscale
    exact (endIncidence_smul hc α).symm
  · obtain ⟨π, rfl⟩ := hrelabel
    exact (endIncidence_paperRelabel4 π α).symm
  · subst β
    exact (endIncidence_rev4 α).symm
  · subst β
    exact (supportSize4_add_s4_ne hα hβ).elim

/-- End incidence is invariant along every restricted corrected-orbit path. -/
lemma endIncidence_iff_of_nonV0_eqvGen {a b : NonV0Support4}
    (h : Relation.EqvGen nonV0Step a b) :
    EndIncidence a.1 ↔ EndIncidence b.1 := by
  induction h with
  | refl => exact Iff.rfl
  | rel x y hab => exact endIncidence_iff_of_support4_step (α := x.1) (β := y.1) x.2.1 y.2.1 hab
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The new support has every variable at the first slot of some word. -/
lemma endIncidence_alpha071623 : EndIncidence alpha071623 := by
  constructor
  · intro v
    fin_cases v
    · exact ⟨0, (SupportF3.mem_support4 _ _).mpr (of_decide_eq_true rfl), rfl⟩
    · exact ⟨7, (SupportF3.mem_support4 _ _).mpr (of_decide_eq_true rfl), rfl⟩
    · exact ⟨16, (SupportF3.mem_support4 _ _).mpr (of_decide_eq_true rfl), rfl⟩
    · exact ⟨23, (SupportF3.mem_support4 _ _).mpr (of_decide_eq_true rfl), rfl⟩
  · intro v
    fin_cases v
    · exact ⟨23, (SupportF3.mem_support4 _ _).mpr (of_decide_eq_true rfl), rfl⟩
    · exact ⟨16, (SupportF3.mem_support4 _ _).mpr (of_decide_eq_true rfl), rfl⟩
    · exact ⟨7, (SupportF3.mem_support4 _ _).mpr (of_decide_eq_true rfl), rfl⟩
    · exact ⟨0, (SupportF3.mem_support4 _ _).mpr (of_decide_eq_true rfl), rfl⟩

/-- The original support has no supported word beginning with variable one. -/
lemma not_endIncidence_alpha0123 : ¬ EndIncidence alpha0123 := by
  intro h
  obtain ⟨j, hj, hw⟩ := h.1 1
  rw [← support4_alpha0123] at hj
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    simpa only [support0123, Finset.mem_insert, Finset.mem_singleton] using hj
  rcases hj' with rfl | rfl | rfl | rfl <;> contradiction

/-- The second certified orbit is distinct from the original certified orbit. -/
theorem alpha071623Orbit_ne_alpha0123Orbit :
    alpha071623Orbit ≠ alpha0123Orbit := by
  intro h
  have hrel : Relation.EqvGen nonV0Step alpha071623NonV0 alpha0123NonV0 :=
    Quotient.exact h
  have hiff := endIncidence_iff_of_nonV0_eqvGen hrel
  exact not_endIncidence_alpha0123 (hiff.mp endIncidence_alpha071623)

/-- The exact remaining semantic input after both checked orbits are removed. -/
def RemainingPositiveOutside0123And071623 : Prop :=
  ∀ x : NonV0Orbit, x ≠ alpha0123Orbit → x ≠ alpha071623Orbit →
    IsFZPD4 (canonicalRep x)

/-- Positivity on every other canonical orbit completes the support-four statement. -/
theorem statement_support4_f3_of_remainingPositiveOutside0123And071623
    (hpos : RemainingPositiveOutside0123And071623) : Statement_support4_f3 := by
  apply statement_support4_f3_of_positiveList_canonicalReps
  intro β hβ
  rw [canonicalReps, List.mem_map] at hβ
  obtain ⟨x, _hx, rfl⟩ := hβ
  by_cases hx0 : x = alpha0123Orbit
  · subst x
    exact isFZPD4_canonicalRep_alpha0123Orbit
  · by_cases hx1 : x = alpha071623Orbit
    · subst x
      exact isFZPD4_canonicalRep_alpha071623Orbit
    · exact hpos x hx0 hx1

end Zpd.FzpdM2.Sparse4
