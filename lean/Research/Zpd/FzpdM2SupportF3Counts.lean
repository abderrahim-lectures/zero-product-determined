import Research.Zpd.FzpdM2Support
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Data.Set.PowersetCard

/-!
# Exact projective counts for small-support quartic coefficients

This file counts coefficient vectors by their exact support and then divides by
the free scalar action.  No positivity or negativity classification is assumed.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.SupportF3

/-- The finite support underlying the ledger's `supportSize4`. -/
noncomputable def support4 {F : Type*} [Field F] (α : P4c F) : Finset (Fin 24) := by
  classical
  exact Finset.univ.filter fun j => α j ≠ 0

/-- Membership in `support4` is exactly nonvanishing of the coefficient. -/
lemma mem_support4 {F : Type*} [Field F] (α : P4c F) (j : Fin 24) :
    j ∈ support4 α ↔ α j ≠ 0 := by
  classical
  simp only [support4, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The ledger's support size is the cardinality of `support4`. -/
lemma supportSize4_eq_card_support4 {F : Type*} [Field F] (α : P4c F) :
    supportSize4 α = (support4 α).card := rfl

/-- A function supported on a finite set, with every value on that set nonzero. -/
abbrev NonzeroOn {F : Type*} [Field F] (S : Finset (Fin 24)) :=
  {c : (j : S) → F // ∀ j, c j ≠ 0}

/-- Functions nonzero exactly on `S` extend by zero to vectors with support `S`. -/
noncomputable def exactSupportEquiv (F : Type*) [Field F] (S : Finset (Fin 24)) :
    NonzeroOn (F := F) S ≃ {α : P4c F // support4 α = S} where
  toFun c := ⟨fun j => if h : j ∈ S then c.1 ⟨j, h⟩ else 0, by
    apply Finset.ext
    intro j
    rw [mem_support4]
    by_cases hj : j ∈ S
    · rw [dif_pos hj]
      simp only [hj, iff_true]
      exact c.property ⟨j, hj⟩
    · rw [dif_neg hj]
      simp only [hj, iff_false, ne_eq, not_true_eq_false]⟩
  invFun α := ⟨fun j => α.1 j, by
    intro j
    have hm : α.1 (j : Fin 24) ≠ 0 ↔ (j : Fin 24) ∈ S := by
      rw [← mem_support4, α.2]
    exact hm.mpr j.property⟩
  left_inv c := by
    apply Subtype.ext
    funext j
    exact dif_pos j.property
  right_inv α := by
    apply Subtype.ext
    funext j
    change (if h : j ∈ S then α.1 j else 0) = α.1 j
    by_cases hj : j ∈ S
    · rw [dif_pos hj]
    · rw [dif_neg hj]
      have hm : α.1 j ≠ 0 ↔ j ∈ S := by
        rw [← mem_support4, α.2]
      by_contra hne
      exact hj (hm.mp (fun h => hne h.symm))

/-- The nonzero scalars form a type of cardinality `|F| - 1`. -/
lemma natCard_nonzero (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Nat.card {a : F // a ≠ 0} = Nat.card F - 1 := by
  rw [← Nat.card_congr unitsEquivNeZero, Nat.card_eq_fintype_card,
    Fintype.card_units, Nat.card_eq_fintype_card]

/-- There are `(|F| - 1)^k` vectors with a prescribed support of size `k`. -/
lemma natCard_exactSupport {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset (Fin 24)) :
    Nat.card {α : P4c F // support4 α = S} = (Nat.card F - 1) ^ S.card := by
  classical
  calc
    Nat.card {α : P4c F // support4 α = S} = Nat.card (NonzeroOn (F := F) S) :=
      (Nat.card_congr (exactSupportEquiv F S)).symm
    _ = Nat.card ((j : S) → {a : F // a ≠ 0}) :=
      Nat.card_congr (Equiv.subtypePiEquivPi
        (p := fun (_ : S) (a : F) => a ≠ 0))
    _ = (Nat.card F - 1) ^ S.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
        ← Nat.card_eq_fintype_card, natCard_nonzero]

/-- The exact-support stratum is the disjoint union of its prescribed supports. -/
noncomputable def supportStratumEquiv {F : Type*} [Field F] (k : ℕ) :
    (Σ S : Set.powersetCard (Fin 24) k, {α : P4c F // support4 α = S}) ≃
      {α : P4c F // supportSize4 α = k} :=
  Equiv.sigmaSubtypeFiberEquivSubtype support4 (fun α => by
    change supportSize4 α = k ↔ (support4 α).card = k
    rw [← supportSize4_eq_card_support4])

/-- The cardinality of the exact-support stratum is a binomial count times the
number of choices of nonzero coefficients. -/
lemma natCard_supportStratum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) :
    Nat.card {α : P4c F // supportSize4 α = k} =
      (Nat.choose 24 k) * (Nat.card F - 1) ^ k := by
  classical
  rw [← Nat.card_congr (supportStratumEquiv k), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  calc
    (∑ S : Set.powersetCard (Fin 24) k,
        Fintype.card {α : P4c F // support4 α = S}) =
        ∑ _S : Set.powersetCard (Fin 24) k, (Nat.card F - 1) ^ k := by
      apply Finset.sum_congr rfl
      intro S _hS
      rw [← Nat.card_eq_fintype_card, natCard_exactSupport,
        Set.powersetCard.card_eq S]
    _ = Nat.card (Set.powersetCard (Fin 24) k) * (Nat.card F - 1) ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact congrArg (fun n => n * (Nat.card F - 1) ^ k)
        (Nat.card_eq_fintype_card (α := Set.powersetCard (Fin 24) k)).symm
    _ = (Nat.choose 24 k) * (Nat.card F - 1) ^ k := by
      rw [Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Support zero is equivalent to being the zero vector. -/
lemma supportSize4_eq_zero_iff {F : Type*} [Field F] (α : P4c F) :
    supportSize4 α = 0 ↔ α = 0 := by
  rw [supportSize4_eq_card_support4, Finset.card_eq_zero]
  constructor
  · intro h
    funext j
    by_contra hj
    have hmem : j ∈ support4 α := (mem_support4 α j).mpr hj
    rw [h] at hmem
    exact Finset.notMem_empty j hmem
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    rw [h] at hj
    exact (mem_support4 0 j).mp hj rfl

/-- The nonzero vectors of support at most three, partitioned by support size. -/
noncomputable def supportLe3Equiv {F : Type*} [Field F] :
    (Σ k : Set.Icc (1 : ℕ) 3, {α : P4c F // supportSize4 α = k}) ≃
      {α : P4c F // α ≠ 0 ∧ supportSize4 α ≤ 3} :=
  (Equiv.sigmaSubtypeFiberEquivSubtype supportSize4 (fun _ => Iff.rfl)).trans
    (Equiv.subtypeEquivRight (fun α => by
      simp only [Set.mem_Icc]
      constructor
      · rintro ⟨h1, h3⟩
        refine ⟨?_, h3⟩
        intro hzero
        have hz : supportSize4 α = 0 := (supportSize4_eq_zero_iff α).mpr hzero
        rw [hz] at h1
        exact Nat.not_succ_le_zero 0 h1
      · rintro ⟨hne, h3⟩
        refine ⟨?_, h3⟩
        by_contra hnot
        have hz : supportSize4 α = 0 := Nat.eq_zero_of_not_pos hnot
        exact hne ((supportSize4_eq_zero_iff α).mp hz)))

/-- The nonzero support-at-most-three vectors have `24*2 + C(24,2)*2^2 +
C(24,3)*2^3` elements. -/
lemma natCard_supportLe3 {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Nat.card {α : P4c F // α ≠ 0 ∧ supportSize4 α ≤ 3} =
      24 * (Nat.card F - 1) + Nat.choose 24 2 * (Nat.card F - 1) ^ 2 +
        Nat.choose 24 3 * (Nat.card F - 1) ^ 3 := by
  classical
  let k1 : Set.Icc (1 : ℕ) 3 := ⟨1, by norm_num [Set.mem_Icc]⟩
  let k2 : Set.Icc (1 : ℕ) 3 := ⟨2, by norm_num [Set.mem_Icc]⟩
  let k3 : Set.Icc (1 : ℕ) 3 := ⟨3, by norm_num [Set.mem_Icc]⟩
  have huniv : (Finset.univ : Finset (Set.Icc (1 : ℕ) 3)) = {k1, k2, k3} := by
    apply Finset.ext
    rintro ⟨k, hk⟩
    simp only [Set.mem_Icc] at hk
    rcases hk with ⟨hk1, hk3⟩
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert,
      Finset.mem_singleton, k1, k2, k3, Subtype.mk.injEq]
    interval_cases k <;> simp only [Nat.reduceEqDiff, or_true, true_or]
  rw [← Nat.card_congr supportLe3Equiv, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card]
  rw [huniv]
  rw [Finset.sum_insert (by norm_num [k1, k2, k3]),
    Finset.sum_insert (by norm_num [k2, k3]), Finset.sum_singleton]
  rw [natCard_supportStratum, natCard_supportStratum, natCard_supportStratum]
  norm_num [Nat.choose, k1, k2, k3]
  rw [← Nat.add_assoc]

/-- A support-four vector is automatically nonzero. -/
noncomputable def support4NonzeroEquiv {F : Type*} [Field F] :
    {α : P4c F // supportSize4 α = 4} ≃
      {α : P4c F // α ≠ 0 ∧ supportSize4 α = 4} :=
  Equiv.subtypeEquivRight (fun α => by
    constructor
    · intro h
      refine ⟨?_, h⟩
      intro hzero
      have hz : supportSize4 α = 0 := (supportSize4_eq_zero_iff α).mpr hzero
      rw [hz] at h
      exact Nat.noConfusion h
    · exact fun h => h.2)

/-- Over `F₃` there are 17,344 nonzero vectors of support at most three. -/
lemma natCard_supportLe3_zmod3 :
    Nat.card {α : P4c (ZMod 3) // α ≠ 0 ∧ supportSize4 α ≤ 3} = 17344 := by
  rw [natCard_supportLe3]
  norm_num [Nat.choose]

/-- Over `F₃` there are 170,016 vectors of support exactly four. -/
lemma natCard_support4_zmod3 :
    Nat.card {α : P4c (ZMod 3) // α ≠ 0 ∧ supportSize4 α = 4} = 170016 := by
  rw [← Nat.card_congr support4NonzeroEquiv, natCard_supportStratum]
  norm_num [Nat.choose]

/-! ## Free scalar actions on scale-invariant support strata -/

/-- Invariance of a coefficient predicate under every nonzero scalar. -/
def ScaleInvariant {F : Type*} [Field F] (P : P4c F → Prop) : Prop :=
  ∀ (c : F) (α : P4c F), c ≠ 0 → P α → P (c • α)

/-- A scale-invariant predicate is also transported backwards by scaling. -/
lemma ScaleInvariant.of_smul {F : Type*} [Field F] {P : P4c F → Prop}
    (hP : ScaleInvariant P) {c : F} (hc : c ≠ 0) {α : P4c F}
    (hα : P (c • α)) : P α := by
  have h := hP c⁻¹ (c • α) (inv_ne_zero hc) hα
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  exact h

/-- Nonzero vectors satisfying a scale-invariant predicate form a scalar-action
subset of coefficient space. -/
noncomputable def scalarSupportSubMul {F : Type*} [Field F]
    (P : P4c F → Prop) (hP : ScaleInvariant P) : SubMulAction Fˣ (P4c F) where
  carrier := {α | α ≠ 0 ∧ P α}
  smul_mem' := by
    intro c α hα
    refine ⟨(smul_ne_zero_iff_ne c).mpr hα.1, hP c α (Units.ne_zero c) hα.2⟩

/-- Projective points having a nonzero representative with predicate `P`. -/
abbrev PaperSupport {F : Type*} [Field F] (P : P4c F → Prop) :=
  {x : Quotient (projSetoid4 F) //
    ∃ α : P4c F, α ≠ 0 ∧ P α ∧ Quotient.mk (projSetoid4 F) α = x}

/-- Map a scalar orbit to its projective point. -/
noncomputable def orbitToPaper {F : Type*} [Field F]
    (P : P4c F → Prop) (hP : ScaleInvariant P) :
    Quotient (MulAction.orbitRel Fˣ (scalarSupportSubMul P hP)) → PaperSupport P :=
  Quotient.lift
    (fun α => ⟨Quotient.mk (projSetoid4 F) α.1,
      ⟨α.1, α.2.1, α.2.2, rfl⟩⟩)
    (by
      intro a b hab
      apply Subtype.ext
      apply Quotient.sound
      rcases hab with ⟨c, hc⟩
      have hc' : a.1 = (c : F) • b.1 := (congrArg Subtype.val hc).symm
      refine ⟨((c : F)⁻¹), inv_ne_zero (Units.ne_zero c), ?_⟩
      calc
        b.1 = (1 : F) • b.1 := (one_smul F b.1).symm
        _ = ((c : F)⁻¹ * (c : F)) • b.1 := by
          rw [inv_mul_cancel₀ (Units.ne_zero c)]
        _ = (c : F)⁻¹ • ((c : F) • b.1) := by rw [smul_smul]
        _ = (c : F)⁻¹ • a.1 := by rw [← hc'])

/-- Choose a representative supplied by a projective support point and map it
back to its scalar orbit. -/
noncomputable def paperToOrbit {F : Type*} [Field F]
    (P : P4c F → Prop) (hP : ScaleInvariant P) (x : PaperSupport P) :
    Quotient (MulAction.orbitRel Fˣ (scalarSupportSubMul P hP)) :=
  Quotient.mk (MulAction.orbitRel Fˣ (scalarSupportSubMul P hP))
    ⟨Classical.choose x.property, (Classical.choose_spec x.property).1,
      (Classical.choose_spec x.property).2.1⟩

/-- The two quotient constructions are inverse. -/
noncomputable def paperOrbitEquiv {F : Type*} [Field F]
    (P : P4c F → Prop) (hP : ScaleInvariant P) :
    PaperSupport P ≃
      Quotient (MulAction.orbitRel Fˣ (scalarSupportSubMul P hP)) where
  toFun := paperToOrbit P hP
  invFun := orbitToPaper P hP
  left_inv x := by
    apply Subtype.ext
    exact (Classical.choose_spec x.property).2.2
  right_inv q := by
    induction q using Quotient.inductionOn with
    | _ α =>
      unfold paperToOrbit orbitToPaper
      apply Quotient.sound
      have hq := (Classical.choose_spec
        (show PaperSupport P from
          ⟨Quotient.mk (projSetoid4 F) α.1, ⟨α.1, α.2.1, α.2.2, rfl⟩⟩).property).2.2
      have hrel := Quotient.exact hq
      rcases hrel with ⟨c, hc, hβ⟩
      refine ⟨Units.mk0 c⁻¹ (inv_ne_zero hc), ?_⟩
      apply Subtype.ext
      change (c : F)⁻¹ • α.1 = Classical.choose _
      rw [hβ, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rfl

/-- The scalar action on every such support stratum is free. -/
lemma scalarSupport_stabilizer_eq_bot {F : Type*} [Field F]
    (P : P4c F → Prop) (hP : ScaleInvariant P)
    (b : scalarSupportSubMul P hP) : MulAction.stabilizer Fˣ b = ⊥ := by
  rw [(scalarSupportSubMul P hP).stabilizer_of_subMul,
    Module.stabilizer_units_eq_bot_of_ne_zero F b.property.1]

/-- A support stratum is equivalent to its projective points times the nonzero
scalars. -/
noncomputable def rawEquivPaperProdUnits {F : Type*} [Field F]
    (P : P4c F → Prop) (hP : ScaleInvariant P) :
    scalarSupportSubMul P hP ≃ PaperSupport P × Fˣ :=
  (MulAction.selfEquivOrbitsQuotientProd (scalarSupport_stabilizer_eq_bot P hP)).trans
    (Equiv.prodCongrLeft (fun _ => (paperOrbitEquiv P hP).symm))

/-- Cardinality form of `rawEquivPaperProdUnits`. -/
lemma natCard_raw_eq_paper_mul_units {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (P : P4c F → Prop) (hP : ScaleInvariant P) :
    Nat.card (scalarSupportSubMul P hP) =
      Nat.card (PaperSupport P) * (Nat.card F - 1) := by
  have hu : Nat.card Fˣ = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]
  rw [Nat.card_congr (rawEquivPaperProdUnits P hP), Nat.card_prod, hu]

/-- Support size is unchanged by a nonzero scalar. -/
lemma support4_smul {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (α : P4c F) :
    support4 (c • α) = support4 α := by
  apply Finset.ext
  intro j
  rw [mem_support4, mem_support4]
  change c * α j ≠ 0 ↔ α j ≠ 0
  exact mul_ne_zero_iff_left hc

/-- Support size is a scale-invariant predicate. -/
lemma supportSize4_smul {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (α : P4c F) :
    supportSize4 (c • α) = supportSize4 α := by
  rw [supportSize4_eq_card_support4, supportSize4_eq_card_support4,
    support4_smul hc]

/-- The support-at-most-three predicate is scale invariant. -/
lemma scaleInvariant_supportLe3 {F : Type*} [Field F] :
    ScaleInvariant (fun α : P4c F => supportSize4 α ≤ 3) := by
  intro c α _hc hα
  rw [supportSize4_smul _hc]
  exact hα

/-- The support-exactly-four predicate is scale invariant. -/
lemma scaleInvariant_supportEq4 {F : Type*} [Field F] :
    ScaleInvariant (fun α : P4c F => supportSize4 α = 4) := by
  intro c α _hc hα
  rw [supportSize4_smul _hc]
  exact hα

/-- First conjunct of `thm:support3-f3`: the exact projective total. -/
theorem paper_support3_total :
    Nat.card {x : Quotient (projSetoid4 (ZMod 3)) //
      ∃ α : P4c (ZMod 3), α ≠ 0 ∧ supportSize4 α ≤ 3 ∧
        Quotient.mk (projSetoid4 (ZMod 3)) α = x} = 8672 := by
  have h := natCard_raw_eq_paper_mul_units
    (fun α : P4c (ZMod 3) => supportSize4 α ≤ 3) scaleInvariant_supportLe3
  have hraw : Nat.card (scalarSupportSubMul
      (fun α : P4c (ZMod 3) => supportSize4 α ≤ 3) scaleInvariant_supportLe3) = 17344 := by
    change Nat.card {α : P4c (ZMod 3) // α ≠ 0 ∧ supportSize4 α ≤ 3} = 17344
    exact natCard_supportLe3_zmod3
  rw [hraw] at h
  norm_num at h
  apply Nat.mul_right_cancel (m := 2) (by norm_num : 0 < 2)
  calc
    Nat.card {x : Quotient (projSetoid4 (ZMod 3)) //
        ∃ α : P4c (ZMod 3), α ≠ 0 ∧ supportSize4 α ≤ 3 ∧
          Quotient.mk (projSetoid4 (ZMod 3)) α = x} * 2 = 17344 := h.symm
    _ = 8672 * 2 := by rfl

/-- First conjunct of `thm:support4-f3`: the exact projective total. -/
theorem paper_support4_total :
    Nat.card {x : Quotient (projSetoid4 (ZMod 3)) //
      ∃ α : P4c (ZMod 3), α ≠ 0 ∧ supportSize4 α = 4 ∧
        Quotient.mk (projSetoid4 (ZMod 3)) α = x} = 85008 := by
  have h := natCard_raw_eq_paper_mul_units
    (fun α : P4c (ZMod 3) => supportSize4 α = 4) scaleInvariant_supportEq4
  have hraw : Nat.card (scalarSupportSubMul
      (fun α : P4c (ZMod 3) => supportSize4 α = 4) scaleInvariant_supportEq4) = 170016 := by
    change Nat.card {α : P4c (ZMod 3) // α ≠ 0 ∧ supportSize4 α = 4} = 170016
    exact natCard_support4_zmod3
  rw [hraw] at h
  norm_num at h
  apply Nat.mul_right_cancel (m := 2) (by norm_num : 0 < 2)
  calc
    Nat.card {x : Quotient (projSetoid4 (ZMod 3)) //
        ∃ α : P4c (ZMod 3), α ≠ 0 ∧ supportSize4 α = 4 ∧
          Quotient.mk (projSetoid4 (ZMod 3)) α = x} * 2 = 170016 := h.symm
    _ = 85008 * 2 := by rfl

#print axioms Zpd.FzpdM2.SupportF3.paper_support3_total
#print axioms Zpd.FzpdM2.SupportF3.paper_support4_total

end Zpd.FzpdM2.SupportF3
