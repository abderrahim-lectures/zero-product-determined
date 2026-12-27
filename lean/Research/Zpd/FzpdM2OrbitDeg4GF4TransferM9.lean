import Research.Zpd.FzpdM2GF4ComputationalM9
import Research.Zpd.FzpdM2OrbitDeg4BridgeM9

/-!
# Transport of degree-four projective orbit counts across field isomorphisms

The corrected orbit relation is defined only by coefficient reindexing,
scalars, and integer multiples of the standard-polynomial signs.  It therefore
transports functorially along a ring equivalence.  We specialize this to the
kernel-computable four-element field `GF4c`.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.OrbitDeg4M9

noncomputable section

variable {K L : Type*} [Field K] [Field L]

/-- Pointwise action of a ring equivalence on coefficient vectors. -/
noncomputable def coeffRingEquiv (e : K ≃+* L) : P4c K ≃+* P4c L :=
  RingEquiv.piCongrRight (fun _ : Fin 24 => e)

lemma coeffRingEquiv_symm (e : K ≃+* L) :
    coeffRingEquiv e.symm = (coeffRingEquiv e).symm := by
  ext α j
  rfl

lemma coeffRingEquiv_s4 (e : K ≃+* L) :
    coeffRingEquiv e (s4Coeff K) = s4Coeff L := by
  ext j
  change e (Zpd.M2Deg4.s4Sign j : K) = (Zpd.M2Deg4.s4Sign j : L)
  exact map_intCast e _

lemma coeffRingEquiv_smul (e : K ≃+* L) (c : K) (α : P4c K) :
    coeffRingEquiv e (c • α) = e c • coeffRingEquiv e α := by
  ext j
  exact map_mul e c (α j)

lemma coeffRingEquiv_relabel (e : K ≃+* L) (π : Equiv.Perm (Fin 4)) (α : P4c K) :
    coeffRingEquiv e (paperRelabel4 π α) = paperRelabel4 π (coeffRingEquiv e α) := rfl

lemma coeffRingEquiv_rev (e : K ≃+* L) (α : P4c K) :
    coeffRingEquiv e (rev4 α) = rev4 (coeffRingEquiv e α) := rfl

lemma g4StepPaper_map (e : K ≃+* L) {a b : P4c K} (h : g4StepPaper K a b) :
    g4StepPaper L (coeffRingEquiv e a) (coeffRingEquiv e b) := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl | rfl
  · exact Or.inl ⟨e c, (map_ne_zero_iff e e.injective).mpr hc, coeffRingEquiv_smul e c a⟩
  · exact Or.inr (Or.inl ⟨π, coeffRingEquiv_relabel e π a⟩)
  · exact Or.inr (Or.inr (Or.inl (coeffRingEquiv_rev e a)))
  · rw [map_add, coeffRingEquiv_s4]
    exact Or.inr (Or.inr (Or.inr rfl))

lemma g4StepPaper_iff (e : K ≃+* L) (a b : P4c K) :
    g4StepPaper K a b ↔
      g4StepPaper L (coeffRingEquiv e a) (coeffRingEquiv e b) := by
  constructor
  · exact g4StepPaper_map e
  · intro h
    have h' := g4StepPaper_map e.symm h
    change g4StepPaper K (coeffRingEquiv e.symm (coeffRingEquiv e a))
      (coeffRingEquiv e.symm (coeffRingEquiv e b)) at h'
    rw [coeffRingEquiv_symm] at h'
    simpa only [RingEquiv.symm_apply_apply] using h'

lemma eqvGen_map (e : K ≃+* L) {a b : P4c K}
    (h : Relation.EqvGen (g4StepPaper K) a b) :
    Relation.EqvGen (g4StepPaper L) (coeffRingEquiv e a) (coeffRingEquiv e b) := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (g4StepPaper_map e hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y hxy ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z hxy hyz ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

lemma eqvGen_iff (e : K ≃+* L) (a b : P4c K) :
    Relation.EqvGen (g4StepPaper K) a b ↔
      Relation.EqvGen (g4StepPaper L) (coeffRingEquiv e a) (coeffRingEquiv e b) := by
  constructor
  · exact eqvGen_map e
  · intro h
    have h' := eqvGen_map e.symm h
    change Relation.EqvGen (g4StepPaper K)
      (coeffRingEquiv e.symm (coeffRingEquiv e a))
      (coeffRingEquiv e.symm (coeffRingEquiv e b)) at h'
    rw [coeffRingEquiv_symm] at h'
    simpa only [RingEquiv.symm_apply_apply] using h'

/-- Quotient equivalence induced by a ring equivalence. -/
noncomputable def quotientRingEquiv (e : K ≃+* L) :
    Quotient (g4OrbitSetoidPaper K) ≃ Quotient (g4OrbitSetoidPaper L) :=
  Quotient.congr (coeffRingEquiv e) (eqvGen_iff e)

lemma quotientRingEquiv_symm (e : K ≃+* L) :
    quotientRingEquiv e.symm = (quotientRingEquiv e).symm := by
  apply Equiv.ext
  intro x
  induction x using Quotient.inductionOn with
  | _ a => rfl

lemma mem_span_map (e : K ≃+* L) (α : P4c K)
    (h : α ∈ Submodule.span K {s4Coeff K}) :
    coeffRingEquiv e α ∈ Submodule.span L {s4Coeff L} := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp h
  rw [coeffRingEquiv_smul, coeffRingEquiv_s4]
  exact Submodule.mem_span_singleton.mpr ⟨e t, rfl⟩

lemma mem_span_map_iff (e : K ≃+* L) (α : P4c K) :
    α ∈ Submodule.span K {s4Coeff K} ↔
      coeffRingEquiv e α ∈ Submodule.span L {s4Coeff L} := by
  constructor
  · exact mem_span_map e α
  · intro h
    have h' := mem_span_map e.symm (coeffRingEquiv e α) h
    rw [coeffRingEquiv_symm] at h'
    simpa only [RingEquiv.symm_apply_apply] using h'

lemma projective_map (e : K ≃+* L) (x : Quotient (g4OrbitSetoidPaper K))
    (hx : ∃ α : P4c K, α ∉ Submodule.span K {s4Coeff K} ∧
      Quotient.mk (g4OrbitSetoidPaper K) α = x) :
    ∃ β : P4c L, β ∉ Submodule.span L {s4Coeff L} ∧
      Quotient.mk (g4OrbitSetoidPaper L) β = quotientRingEquiv e x := by
  obtain ⟨α, hα, rfl⟩ := hx
  refine ⟨coeffRingEquiv e α, ?_, rfl⟩
  exact fun h => hα ((mem_span_map_iff e α).mpr h)

lemma projective_iff (e : K ≃+* L) (x : Quotient (g4OrbitSetoidPaper K)) :
    (∃ α : P4c K, α ∉ Submodule.span K {s4Coeff K} ∧
      Quotient.mk (g4OrbitSetoidPaper K) α = x) ↔
    (∃ β : P4c L, β ∉ Submodule.span L {s4Coeff L} ∧
      Quotient.mk (g4OrbitSetoidPaper L) β = quotientRingEquiv e x) := by
  constructor
  · exact projective_map e x
  · intro h
    have h' := projective_map e.symm (quotientRingEquiv e x) h
    rw [quotientRingEquiv_symm] at h'
    simpa only [Equiv.symm_apply_apply] using h'

/-- Equivalence of the corrected projective orbit subtypes. -/
noncomputable def paperOrbitsRingEquiv (e : K ≃+* L) :
    PaperOrbits K ≃ PaperOrbits L :=
  (quotientRingEquiv e).subtypeEquiv (projective_iff e)

/-- Corrected projective orbit counts are invariant under field isomorphism. -/
theorem orbitCount_ringEquiv (e : K ≃+* L) :
    g4ProjOrbitCountPaper K = g4ProjOrbitCountPaper L := by
  change Nat.card (PaperOrbits K) = Nat.card (PaperOrbits L)
  exact Nat.card_congr (paperOrbitsRingEquiv e)

/-- The computational four-element field has exactly the same corrected
projective `G₄`-orbit count as the ledger's `GaloisField 2 2`. -/
theorem orbitCount_gf4c_eq_galoisField :
    g4ProjOrbitCountPaper GF4c = g4ProjOrbitCountPaper (GaloisField 2 2) :=
  orbitCount_ringEquiv GF4c.ringEquivGaloisField

end

end Zpd.FZPDM2.OrbitDeg4M9

#print axioms Zpd.FZPDM2.OrbitDeg4M9.orbitCount_ringEquiv
#print axioms Zpd.FZPDM2.OrbitDeg4M9.orbitCount_gf4c_eq_galoisField
