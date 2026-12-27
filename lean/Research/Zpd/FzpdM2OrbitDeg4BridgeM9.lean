import Research.Zpd.FzpdM2OrbitDeg4InfrastructureM9

/-!
# Bridge from the corrected paper relation to degree-four group orbits

Translation by `s₄` disappears under normalization.  Scaling and the two word
symmetries become the full group action on nonzero vectors of `N₄`.  We prove
that the resulting orbit quotient is equivalent to the paper's projective
classes and then apply Burnside's lemma.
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

variable {F : Type*} [Field F]

/-- The paper quotient classes outside the scalar line `F s₄`. -/
abbrev PaperOrbits (F : Type*) [Field F] :=
  {x : Quotient (g4OrbitSetoidPaper F) //
    ∃ α : P4c F, α ∉ Submodule.span F {s4Coeff F} ∧
      Quotient.mk (g4OrbitSetoidPaper F) α = x}

/-- Group orbits on nonzero normalized vectors. -/
abbrev OrbitQuotient (F : Type*) [Field F] :=
  Quotient (MulAction.orbitRel (Fˣ × G4Paper) (X4 F))

lemma eqvGen_scale (c : F) (hc : c ≠ 0) (v : P4c F) :
    Relation.EqvGen (g4StepPaper F) (c • v) v :=
  Relation.EqvGen.symm v (c • v)
    (Relation.EqvGen.rel v (c • v) (Or.inl ⟨c, hc, rfl⟩))

lemma eqvGen_relabel (π : Equiv.Perm (Fin 4)) (v : P4c F) :
    Relation.EqvGen (g4StepPaper F) (paperRelabel4 π v) v :=
  Relation.EqvGen.symm v (paperRelabel4 π v)
    (Relation.EqvGen.rel v (paperRelabel4 π v) (Or.inr (Or.inl ⟨π, rfl⟩)))

lemma eqvGen_rev (v : P4c F) :
    Relation.EqvGen (g4StepPaper F) (rev4 v) v :=
  Relation.EqvGen.symm v (rev4 v)
    (Relation.EqvGen.rel v (rev4 v) (Or.inr (Or.inr (Or.inl rfl))))

lemma eqvGen_translate (v : P4c F) :
    Relation.EqvGen (g4StepPaper F) (v + s4Coeff F) v :=
  Relation.EqvGen.symm v (v + s4Coeff F)
    (Relation.EqvGen.rel v (v + s4Coeff F) (Or.inr (Or.inr (Or.inr rfl))))

/-- A scalar multiple of the translation generator is obtained by scaling,
translating once, and scaling back. -/
lemma eqvGen_translate_smul (t : F) (v : P4c F) :
    Relation.EqvGen (g4StepPaper F) (v + t • s4Coeff F) v := by
  by_cases ht : t = 0
  · subst t
    simp only [zero_smul, add_zero]
    exact Relation.EqvGen.refl v
  · have h₁ := (eqvGen_scale t⁻¹ (inv_ne_zero ht) (v + t • s4Coeff F)).symm
    have h₂ : Relation.EqvGen (g4StepPaper F)
        (t⁻¹ • (v + t • s4Coeff F)) (t⁻¹ • v) := by
      have h := eqvGen_translate (t⁻¹ • v)
      convert h using 1
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul]
    have h₃ : Relation.EqvGen (g4StepPaper F) (t⁻¹ • v) v := by
      have h := eqvGen_scale t ht (t⁻¹ • v)
      rw [smul_smul, mul_inv_cancel₀ ht, one_smul] at h
      exact h.symm
    exact Relation.EqvGen.trans _ _ _ h₁
      (Relation.EqvGen.trans _ _ _ h₂ h₃)

lemma eqvGen_norm (v : P4c F) :
    Relation.EqvGen (g4StepPaper F) (norm4 v) v := by
  have h := eqvGen_translate_smul (-v 0) v
  convert h using 1
  simp only [norm4, neg_smul, sub_eq_add_neg]

lemma eqvGen_actG4 (g : G4Paper) (v : P4c F) :
    Relation.EqvGen (g4StepPaper F) (actG4 g v) v := by
  rcases g with ⟨π, ε⟩
  have hdecomp : actG4 (π, ε) v =
      actG4 (π, (1 : C2)) (actG4 ((1 : Equiv.Perm (Fin 4)), ε) v) := by
    rw [← actG4_mul_apply]
    congr 1
  rw [hdecomp, ← paperRelabel4_eq_actG4]
  rcases C2_eq_one_or_swap ε with rfl | rfl
  · rw [show actG4 ((1 : Equiv.Perm (Fin 4)), (1 : C2)) v = v from
      actG4_one_apply v]
    exact eqvGen_relabel π v
  · rw [← paperRev4_eq_actG4 v]
    exact Relation.EqvGen.trans _ _ _
      (eqvGen_relabel π (rev4 v)) (eqvGen_rev v)

lemma eqvGen_actN4 (g : G4Paper) (v : N4 F) :
    Relation.EqvGen (g4StepPaper F) (actN4 g v).1 v.1 := by
  change Relation.EqvGen (g4StepPaper F) (norm4 (actG4Comp g v.1)) v.1
  rw [actG4Comp_eq]
  exact Relation.EqvGen.trans _ _ _ (eqvGen_norm (actG4 g v.1))
    (eqvGen_actG4 g v.1)

lemma eqvGen_actFullN4 (h : Fˣ × G4Paper) (v : N4 F) :
    Relation.EqvGen (g4StepPaper F) (h • v).1 v.1 := by
  change Relation.EqvGen (g4StepPaper F) ((h.1 : F) • actN4 h.2 v).1 v.1
  exact Relation.EqvGen.trans _ _ _
    (eqvGen_scale (h.1 : F) (Units.ne_zero h.1) (actN4 h.2 v).1)
    (eqvGen_actN4 h.2 v)

lemma norm4_zero : norm4 (0 : P4c F) = 0 := by
  ext i
  simp only [norm4, Pi.zero_apply, zero_smul, sub_zero]

lemma toN4_eq_zero_iff (v : P4c F) : toN4 v = 0 ↔ norm4 v = 0 :=
  Subtype.ext_iff

lemma actN4_toN4 (g : G4Paper) (v : P4c F) :
    actN4 g (toN4 v) = toN4 (actG4Comp g v) := by
  apply Subtype.ext
  exact norm4_act g v

lemma toN4_smul (c : F) (v : P4c F) : toN4 (c • v) = c • toN4 v := by
  apply Subtype.ext
  exact norm4_smul c v

lemma N4_smul_coe (c : F) (v : N4 F) : (c • v).1 = c • v.1 := rfl

lemma actN4_coe (g : G4Paper) (v : N4 F) :
    (actN4 g v).1 = norm4 (actG4Comp g v.1) := rfl

lemma toN4_coe (v : P4c F) : (toN4 v).1 = norm4 v := rfl

lemma norm4_eq_zero_iff (v : P4c F) :
    norm4 v = 0 ↔ v ∈ Submodule.span F {s4Coeff F} := by
  constructor
  · intro h
    have hv : v = v 0 • s4Coeff F := sub_eq_zero.mp h
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · intro h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
    rw [← ht, norm4_smul]
    have hs : norm4 (s4Coeff F) = 0 := by
      have hz := norm4_add_line (0 : P4c F) 1
      rw [zero_add, one_smul, norm4_zero] at hz
      exact hz
    rw [hs, smul_zero]

lemma actN4_eq_zero_iff (g : G4Paper) (v : N4 F) : actN4 g v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h' := congrArg (fun z : N4 F => g⁻¹ • z) h
    have hz := actN4_zero (F := F) g⁻¹
    change g⁻¹ • (0 : N4 F) = 0 at hz
    rw [hz] at h'
    change g⁻¹ • (g • v) = 0 at h'
    rwa [← mul_smul, inv_mul_cancel, one_smul] at h'
  · intro h
    rw [h, actN4_zero]

/-- One paper step preserves, in both directions, whether normalization is
nonzero. -/
lemma step_norm_ne_zero_iff {a b : P4c F} (h : g4StepPaper F a b) :
    norm4 a ≠ 0 ↔ norm4 b ≠ 0 := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl | rfl
  · rw [norm4_smul, smul_ne_zero_iff]
    exact (and_iff_right hc).symm
  · rw [paperRelabel4_eq_actG4, ← actG4Comp_eq]
    have hmid := (not_congr (actN4_eq_zero_iff (π, (1 : C2)) (toN4 a))).symm
    rw [actN4_toN4] at hmid
    exact (not_congr (toN4_eq_zero_iff a)).symm.trans
      (hmid.trans (not_congr (toN4_eq_zero_iff (actG4Comp (π, (1 : C2)) a))))
  · rw [paperRev4_eq_actG4, ← actG4Comp_eq]
    have hmid := (not_congr (actN4_eq_zero_iff
      ((1 : Equiv.Perm (Fin 4)), Equiv.swap (0 : Fin 2) 1) (toN4 a))).symm
    rw [actN4_toN4] at hmid
    exact (not_congr (toN4_eq_zero_iff a)).symm.trans
      (hmid.trans (not_congr (toN4_eq_zero_iff (actG4Comp
        ((1 : Equiv.Perm (Fin 4)), Equiv.swap (0 : Fin 2) 1) a))))
  · have hn : norm4 (a + s4Coeff F) = norm4 a := by
      simpa only [one_smul] using norm4_add_line a 1
    rw [hn]

lemma step_not_mem_iff {a b : P4c F} (h : g4StepPaper F a b) :
    a ∉ Submodule.span F {s4Coeff F} ↔ b ∉ Submodule.span F {s4Coeff F} := by
  rw [← norm4_eq_zero_iff, ← norm4_eq_zero_iff]
  exact step_norm_ne_zero_iff h

lemma eqvGen_not_mem_iff {a b : P4c F}
    (h : Relation.EqvGen (g4StepPaper F) a b) :
    a ∉ Submodule.span F {s4Coeff F} ↔ b ∉ Submodule.span F {s4Coeff F} := by
  induction h with
  | rel x y hxy => exact step_not_mem_iff hxy
  | refl x => exact Iff.rfl
  | symm x y hxy ih => exact ih.symm
  | trans x y z hxy hyz ih₁ ih₂ => exact ih₁.trans ih₂

/-- A normalized vector equipped with its non-line proof. -/
def normX (α : P4c F) (hα : α ∉ Submodule.span F {s4Coeff F}) : X4 F :=
  ⟨toN4 α, (toN4_eq_zero_iff α).not.mpr ((norm4_eq_zero_iff α).not.mpr hα)⟩

/-- A single paper step gives an orbit relation between normalized vectors. -/
lemma step_orbit {a b : P4c F}
    (ha : a ∉ Submodule.span F {s4Coeff F})
    (hb : b ∉ Submodule.span F {s4Coeff F}) (h : g4StepPaper F a b) :
    normX a ha ∈ MulAction.orbit (Fˣ × G4Paper) (normX b hb) := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl | rfl
  · refine ⟨(Units.mk0 c⁻¹ (inv_ne_zero hc), (1 : G4Paper)), ?_⟩
    change (Units.mk0 c⁻¹ (inv_ne_zero hc), (1 : G4Paper)) •
      normX (c • a) hb = normX a ha
    apply Subtype.ext
    change c⁻¹ • actN4 (1 : G4Paper) (toN4 (c • a)) = toN4 a
    rw [actN4_toN4, actG4Comp_one, toN4_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · refine ⟨((1 : Fˣ), ((π⁻¹, (1 : C2)) : G4Paper)), ?_⟩
    change ((1 : Fˣ), ((π⁻¹, (1 : C2)) : G4Paper)) •
      normX (paperRelabel4 π a) hb = normX a ha
    apply Subtype.ext
    change (1 : F) • actN4 (π⁻¹, (1 : C2)) (toN4 (paperRelabel4 π a)) = toN4 a
    rw [one_smul, actN4_toN4, paperRelabel4_eq_actG4, ← actG4Comp_eq,
      ← actG4Comp_mul]
    have hp : (π⁻¹, (1 : C2)) * (π, (1 : C2)) = (1 : G4Paper) := by
      apply Prod.ext
      · apply Equiv.ext
        intro i
        exact Equiv.symm_apply_apply π i
      · rfl
    rw [hp, actG4Comp_one]
  · refine ⟨((1 : Fˣ), ((1 : Equiv.Perm (Fin 4)),
      Equiv.swap (0 : Fin 2) 1)), ?_⟩
    change ((1 : Fˣ), ((1 : Equiv.Perm (Fin 4)), Equiv.swap (0 : Fin 2) 1)) •
      normX (rev4 a) hb = normX a ha
    apply Subtype.ext
    change (1 : F) • actN4 ((1 : Equiv.Perm (Fin 4)), Equiv.swap (0 : Fin 2) 1)
      (toN4 (rev4 a)) = toN4 a
    rw [one_smul, actN4_toN4, paperRev4_eq_actG4, ← actG4Comp_eq,
      ← actG4Comp_mul]
    have hr : ((1 : Equiv.Perm (Fin 4)), Equiv.swap (0 : Fin 2) 1) *
        ((1 : Equiv.Perm (Fin 4)), Equiv.swap (0 : Fin 2) 1) = (1 : G4Paper) := by
      apply Prod.ext
      · rfl
      · ext i; fin_cases i <;> rfl
    rw [hr, actG4Comp_one]
  · have hn : normX (a + s4Coeff F) hb = normX a ha := by
      apply Subtype.ext
      apply Subtype.ext
      change norm4 (a + s4Coeff F) = norm4 a
      simpa only [one_smul] using norm4_add_line a 1
    rw [hn]
    exact MulAction.mem_orbit_self _

lemma eqvGen_orbit {a b : P4c F}
    (h : Relation.EqvGen (g4StepPaper F) a b)
    (ha : a ∉ Submodule.span F {s4Coeff F})
    (hb : b ∉ Submodule.span F {s4Coeff F}) :
    normX a ha ∈ MulAction.orbit (Fˣ × G4Paper) (normX b hb) := by
  induction h with
  | rel x y hxy => exact step_orbit ha hb hxy
  | refl x => exact MulAction.mem_orbit_self _
  | symm x y hxy ih => exact MulAction.mem_orbit_symm.mpr (ih hb ha)
  | trans x y z hxy hyz ih₁ ih₂ =>
      have hy : y ∉ Submodule.span F {s4Coeff F} := (eqvGen_not_mem_iff hxy).mp ha
      exact MulAction.mem_orbit_trans (ih₁ ha hy) (ih₂ hy hb)

/-- Image of a paper representative in the group orbit quotient. -/
noncomputable def normOrbit (α : P4c F)
    (hα : α ∉ Submodule.span F {s4Coeff F}) : OrbitQuotient F :=
  Quotient.mk (MulAction.orbitRel (Fˣ × G4Paper) (X4 F)) (normX α hα)

/-- Send a projective paper class to a group orbit, using its stored
representative. -/
noncomputable def paperToOrbit (x : PaperOrbits F) : OrbitQuotient F :=
  normOrbit (Classical.choose x.property) (Classical.choose_spec x.property).1

lemma paperToOrbit_eq (x : PaperOrbits F) (α : P4c F)
    (hα : α ∉ Submodule.span F {s4Coeff F})
    (hq : Quotient.mk (g4OrbitSetoidPaper F) α = x.1) :
    paperToOrbit x = normOrbit α hα := by
  unfold paperToOrbit
  apply Quotient.sound
  apply eqvGen_orbit _ (Classical.choose_spec x.property).1 hα
  change (g4OrbitSetoidPaper F).r _ _
  exact Quotient.exact ((Classical.choose_spec x.property).2.trans hq.symm)

lemma normalized_not_mem (v : N4 F) (hv : v ≠ 0) :
    v.1 ∉ Submodule.span F {s4Coeff F} := by
  intro h
  apply hv
  apply Subtype.ext
  have hn : norm4 v.1 = 0 := (norm4_eq_zero_iff v.1).mpr h
  rw [norm4_of_mem] at hn
  exact hn

/-- Send a group orbit back to its paper class. -/
noncomputable def orbitToPaper (q : OrbitQuotient F) : PaperOrbits F :=
  Quotient.liftOn' q
    (fun a : X4 F =>
      ⟨Quotient.mk (g4OrbitSetoidPaper F) a.1.1,
        ⟨a.1.1, normalized_not_mem a.1 a.2, rfl⟩⟩)
    (by
      intro a b hab
      apply Subtype.ext
      apply Quotient.sound
      rcases MulAction.mem_orbit_iff.mp hab with ⟨h, rfl⟩
      exact eqvGen_actFullN4 h b.1)

/-- The paper projective classes and the full-group orbit quotient are the same
finite type. -/
noncomputable def paperOrbitEquiv (F : Type*) [Field F] :
    OrbitQuotient F ≃ PaperOrbits F where
  toFun := orbitToPaper
  invFun := paperToOrbit
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ a =>
      rw [paperToOrbit_eq _ a.1.1 (normalized_not_mem a.1 a.2) rfl]
      have hn : normX a.1.1 (normalized_not_mem a.1 a.2) = a := by
        apply Subtype.ext
        apply Subtype.ext
        exact norm4_of_mem a.1
      apply Quotient.sound
      change normX a.1.1 (normalized_not_mem a.1 a.2) ∈
        MulAction.orbit (Fˣ × G4Paper) a
      rw [hn]
      exact MulAction.mem_orbit_self _
  right_inv x := by
    apply Subtype.ext
    change (orbitToPaper (paperToOrbit x)).1 = x.1
    unfold paperToOrbit orbitToPaper normOrbit
    change Quotient.mk (g4OrbitSetoidPaper F)
      (norm4 (Classical.choose x.property)) = x.1
    calc
      Quotient.mk (g4OrbitSetoidPaper F) (norm4 (Classical.choose x.property)) =
          Quotient.mk (g4OrbitSetoidPaper F) (Classical.choose x.property) :=
        Quotient.sound (eqvGen_norm (Classical.choose x.property))
      _ = x.1 := (Classical.choose_spec x.property).2

/-- The computable fixed subtype is Burnside's `fixedBy` subtype. -/
noncomputable def fixedCompEquivFixedBy (h : Fˣ × G4Paper) :
    FixedComp F h ≃ MulAction.fixedBy (X4 F) h := by
  apply Equiv.subtypeEquivRight
  intro x
  change ((h.1 : F) • actN4 h.2 x.1 = x.1 ↔ h • x = x)
  constructor
  · intro hx
    apply Subtype.ext
    exact hx
  · intro hx
    exact congrArg Subtype.val hx

lemma fixedCardComp_eq_card_fixedBy (h : Fˣ × G4Paper)
    [Fintype F] [DecidableEq F] :
    fixedCardComp F h = Fintype.card (MulAction.fixedBy (X4 F) h) := by
  exact Fintype.card_congr (fixedCompEquivFixedBy h)

/-- Burnside's formula in the paper's corrected projective orbit notation. -/
lemma paperOrbitCount_mul_card_group (F : Type*) [Field F]
    [Fintype F] [DecidableEq F] :
    g4ProjOrbitCountPaper F * Fintype.card (Fˣ × G4Paper) =
      ∑ h : Fˣ × G4Paper, fixedCardComp F h := by
  classical
  have hcard : g4ProjOrbitCountPaper F = Fintype.card (OrbitQuotient F) := by
    rw [g4ProjOrbitCountPaper, Nat.card_congr (paperOrbitEquiv F).symm,
      Nat.card_eq_fintype_card]
  rw [hcard]
  calc
    Fintype.card (OrbitQuotient F) * Fintype.card (Fˣ × G4Paper) =
        ∑ h : Fˣ × G4Paper, Fintype.card (MulAction.fixedBy (X4 F) h) :=
      (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
        (Fˣ × G4Paper) (X4 F)).symm
    _ = ∑ h : Fˣ × G4Paper, fixedCardComp F h := by
      apply Finset.sum_congr rfl
      intro h _
      exact (fixedCardComp_eq_card_fixedBy h).symm

end

end Zpd.FZPDM2.OrbitDeg4M9
