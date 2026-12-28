import Research.Zpd.FzpdM2V0F4NegativeBurnside

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 800000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FZPDM2.V0F4

noncomputable section

set_option linter.style.haveILetI false

lemma coords_normalizedOfParams (i : Fin 144) (z : NonzeroParams (fixedDims i)) :
    v0CoordEquiv (normalizedOfParams i z).1 = (fixedCerts i).B *ᵥ z.1 := by
  let w := (nonzeroKernelEquivOfCheck (fixedCerts_check i)).symm z
  have h := congrArg Subtype.val ((fixedV0EquivKernel (hOf144 i)).apply_symm_apply w)
  exact h

lemma normalizedOfParams_smul (i : Fin 144) (c : GF4cˣ)
    (z : NonzeroParams (fixedDims i)) :
    ((normalizedOfParams i (c • z)).1.1 : P4c GF4c) =
      (c : GF4c) • ((normalizedOfParams i z).1.1 : P4c GF4c) := by
  rw [v0Coord_expand, v0Coord_expand, coords_normalizedOfParams,
    coords_normalizedOfParams]
  change v0Cert.B *ᵥ ((fixedCerts i).B *ᵥ ((c : GF4c) • z.1)) =
    (c : GF4c) • (v0Cert.B *ᵥ ((fixedCerts i).B *ᵥ z.1))
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Conjugating a scaled symmetry transports its fixed points. -/
def fixedByConjEquiv (k h : GF4cˣ × G4Paper) :
    MulAction.fixedBy XV0 h ≃ MulAction.fixedBy XV0 (k * h * k⁻¹) where
  toFun x := ⟨k • x.1, by
    change (k * h * k⁻¹) • (k • x.1) = k • x.1
    rw [mul_smul, inv_smul_smul, mul_smul, show h • x.1 = x.1 from x.2]⟩
  invFun y := ⟨k⁻¹ • y.1, by
    change h • (k⁻¹ • y.1) = k⁻¹ • y.1
    have hy : (k * h * k⁻¹) • y.1 = y.1 := y.2
    have hy' := congrArg (fun z : XV0 => k⁻¹ • z) hy
    rw [mul_smul, mul_smul, inv_smul_smul] at hy'
    exact hy'⟩
  left_inv x := Subtype.ext (inv_smul_smul k x.1)
  right_inv y := Subtype.ext (smul_inv_smul k y.1)

/-- Negativity is invariant under every scaled word symmetry. -/
lemma negativeXV0_smul_iff (k : GF4cˣ × G4Paper) (x : XV0) :
    NegativeXV0 (k • x) ↔ NegativeXV0 x := by
  have hi := Zpd.FzpdM2.ExactCountCertificate.isFZPD4_iff_of_eqvGenV0
    (eqvGen_actFullV0N4 k x.1)
  exact not_congr hi.symm

/-- Conjugation preserves the negative fixed-point subtype. -/
def negativeFixedConjEquiv (k h : GF4cˣ × G4Paper) :
    {x : MulAction.fixedBy XV0 h // NegativeXV0 x.1} ≃
      {x : MulAction.fixedBy XV0 (k * h * k⁻¹) // NegativeXV0 x.1} :=
  (fixedByConjEquiv k h).subtypeEquiv (fun x => by
    change NegativeXV0 x.1 ↔ NegativeXV0 (k • x.1)
    exact (negativeXV0_smul_iff k x.1).symm)

/-- Negative fixed count at an arbitrary scaled symmetry. -/
def negativeFixedCountAt (h : GF4cˣ × G4Paper) : ℕ :=
  Fintype.card {x : MulAction.fixedBy XV0 h // NegativeXV0 x.1}

/-- Negative fixed count is a conjugacy invariant. -/
lemma negativeFixedCountAt_conj (k h : GF4cˣ × G4Paper) :
    negativeFixedCountAt (k * h * k⁻¹) = negativeFixedCountAt h := by
  exact (Fintype.card_congr (negativeFixedConjEquiv k h)).symm

/-- Negative kernel parameters are invariant under the free scalar action. -/
def negativeParamSubMulAction (i : Fin 144) :
    SubMulAction GF4cˣ (NonzeroParams (fixedDims i)) where
  carrier := {z | NegativeParams i z}
  smul_mem' c z hz := by
    change ¬ IsFZPD4 (((normalizedOfParams i (c • z)).1.1 : V0Space GF4c) : P4c GF4c)
    rw [normalizedOfParams_smul]
    exact (not_congr (Zpd.FzpdM2.ExactCountCertificate.isFZPD4_smul_iff
      c.ne_zero (((normalizedOfParams i z).1.1 : V0Space GF4c) : P4c GF4c))).mpr hz

/-- Negative projective points in one fixed block. -/
abbrev NegativeProjectiveParams (i : Fin 144) :=
  Quotient (MulAction.orbitRel GF4cˣ (negativeParamSubMulAction i))

/-- The number of scalar classes of negative parameters in one fixed block. -/
noncomputable def negativeProjectiveParamCount (i : Fin 144) : ℕ :=
  Nat.card (NegativeProjectiveParams i)

/-- A zero-dimensional fixed block has no negative projective points. -/
lemma negativeProjectiveParamCount_eq_zero_of_fixedDims_eq_zero (i : Fin 144)
    (hi : fixedDims i = 0) : negativeProjectiveParamCount i = 0 := by
  haveI : IsEmpty (NonzeroParams (fixedDims i)) := by
    rw [hi]
    exact ⟨fun z => z.2 (Subsingleton.elim z.1 0)⟩
  haveI : IsEmpty (negativeParamSubMulAction i) :=
    ⟨fun z => isEmptyElim z.1⟩
  haveI : IsEmpty (NegativeProjectiveParams i) :=
    ⟨fun q => Quotient.inductionOn q (fun z => isEmptyElim z)⟩
  exact Nat.card_of_isEmpty

/-- The semantic negative subtype is the carrier of its scalar sub-action. -/
def negativeParamSubtypeEquiv (i : Fin 144) :
    {z : NonzeroParams (fixedDims i) // NegativeParams i z} ≃
      negativeParamSubMulAction i where
  toFun z := ⟨z.1, z.2⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every negative projective parameter class has exactly three representatives. -/
noncomputable def negativeParamsEquivProjectiveProdUnits (i : Fin 144) :
    negativeParamSubMulAction i ≃ NegativeProjectiveParams i × GF4cˣ :=
  MulAction.selfEquivOrbitsQuotientProd (fun b => by
    apply eq_bot_iff.mpr
    intro c (hc : c • b = b)
    have hc' : c ∈ MulAction.stabilizer GF4cˣ
        (b.1.1 : Fin (fixedDims i) → GF4c) := by
      change (c : GF4c) • b.1.1 = b.1.1
      exact congrArg (fun x : negativeParamSubMulAction i =>
        (x.1.1 : Fin (fixedDims i) → GF4c)) hc
    rw [Module.stabilizer_units_eq_bot_of_ne_zero GF4c b.1.2] at hc'
    exact Subgroup.mem_bot.mp hc')

/-- Exact three-to-one count for negative parameters in a fixed block. -/
theorem negativeParamCount_eq_three_mul_projective (i : Fin 144) :
    negativeParamCount i = 3 * negativeProjectiveParamCount i := by
  rw [negativeParamCount, ← Nat.card_eq_fintype_card,
    Nat.card_congr ((negativeParamSubtypeEquiv i).trans
      (negativeParamsEquivProjectiveProdUnits i)), Nat.card_prod]
  have hc : Nat.card GF4cˣ = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, GF4c.card]
  rw [negativeProjectiveParamCount, hc, Nat.mul_comm]

/-- The fixed-block negative sum is three times its projective counterpart. -/
theorem negativeParamCount_sum_eq_three_mul :
    (∑ i : Fin 144, negativeParamCount i) =
      3 * ∑ i : Fin 144, negativeProjectiveParamCount i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact negativeParamCount_eq_three_mul_projective i

/-- The negative `V₀/F₄` census needs only `11040` projective fixed-block
points, rather than `33120` nonzero parameter vectors. -/
theorem v0NegOrbitCountPaper_galoisField_eq_230_of_projectiveParamCounts
    (hsum : ∑ i : Fin 144, negativeProjectiveParamCount i = 11040) :
    v0NegOrbitCountPaper (GaloisField 2 2) = 230 := by
  apply v0NegOrbitCountPaper_galoisField_eq_230_of_paramCounts
  calc
    (∑ i : Fin 144, negativeParamCount i) =
        3 * ∑ i : Fin 144, negativeProjectiveParamCount i :=
      negativeParamCount_sum_eq_three_mul
    _ = 33120 := by
      rw [hsum]

/-- Corrected `thm:v0-f4`, with its negative conjunct reduced to projective
fixed-block certificates. -/
theorem statement_v0_f4_fixed_of_projectiveParamCounts
    (hsum : ∑ i : Fin 144, negativeProjectiveParamCount i = 11040) :
    Statement_v0_f4_fixed := by
  constructor
  · exact v0OrbitCountPaper_galoisField
  · exact v0NegOrbitCountPaper_galoisField_eq_230_of_projectiveParamCounts hsum

/-- An exhaustive duplicate-free list certifies one projective fixed block. -/
lemma negativeProjectiveParamCount_eq_length_of_cover_of_nodup (i : Fin 144)
    (l : List (NegativeProjectiveParams i))
    (hcover : ∀ z, z ∈ l) (hnodup : l.Nodup) :
    negativeProjectiveParamCount i = l.length := by
  classical
  exact Zpd.FzpdM2.ExactCountCertificate.natCard_eq_length_of_cover_of_nodup
    l hcover hnodup

/-- The negative `F₄` count reduces to exact lists of negative projective
points in the 144 fixed blocks. -/
theorem v0NegOrbitCountPaper_galoisField_eq_230_of_projectiveBlockLists
    (l : ∀ i : Fin 144, List (NegativeProjectiveParams i))
    (hcover : ∀ i z, z ∈ l i) (hnodup : ∀ i, (l i).Nodup)
    (hsum : ∑ i : Fin 144, (l i).length = 11040) :
    v0NegOrbitCountPaper (GaloisField 2 2) = 230 := by
  apply v0NegOrbitCountPaper_galoisField_eq_230_of_projectiveParamCounts
  calc
    (∑ i : Fin 144, negativeProjectiveParamCount i) =
        ∑ i : Fin 144, (l i).length := by
      apply Finset.sum_congr rfl
      intro i _
      exact negativeProjectiveParamCount_eq_length_of_cover_of_nodup i (l i)
        (hcover i) (hnodup i)
    _ = 11040 := hsum

/-- Fixed blocks with a nonzero parameter space. -/
abbrev ActiveFixedBlock := {i : Fin 144 // fixedDims i ≠ 0}

/-- The active blocks as a finite set of indices. -/
def activeFixedBlocks : Finset (Fin 144) :=
  Finset.univ.filter (fun i => fixedDims i ≠ 0)

/-- Sums over the active subtype and the active finite set agree. -/
lemma sum_activeFixedBlock (f : Fin 144 → ℕ) :
    (∑ i : ActiveFixedBlock, f i.1) = ∑ i ∈ activeFixedBlocks, f i := by
  classical
  rw [← Finset.subtype_univ (fun i : Fin 144 => fixedDims i ≠ 0),
    Finset.sum_subtype_eq_sum_filter]
  rfl

/-- Exactly 80 of the 144 fixed blocks are nonempty. -/
lemma card_activeFixedBlock : Fintype.card ActiveFixedBlock = 80 := by
  classical
  exact of_decide_eq_true rfl

/-- Empty fixed blocks can be discarded from the projective negative sum. -/
theorem negativeProjectiveParamCount_sum_eq_active :
    (∑ i : Fin 144, negativeProjectiveParamCount i) =
      ∑ i : ActiveFixedBlock, negativeProjectiveParamCount i.1 := by
  classical
  rw [sum_activeFixedBlock]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hiactive
  apply negativeProjectiveParamCount_eq_zero_of_fixedDims_eq_zero
  by_contra hi0
  exact hiactive (Finset.mem_filter.mpr ⟨hi, hi0⟩)

/-- The full negative census reduces to `11040` points in the 80 nonempty
fixed blocks. -/
theorem v0NegOrbitCountPaper_galoisField_eq_230_of_activeParamCounts
    (hsum : ∑ i : ActiveFixedBlock, negativeProjectiveParamCount i.1 = 11040) :
    v0NegOrbitCountPaper (GaloisField 2 2) = 230 := by
  apply v0NegOrbitCountPaper_galoisField_eq_230_of_projectiveParamCounts
  rw [negativeProjectiveParamCount_sum_eq_active]
  exact hsum

/-- Exact-list certificates are needed only on the 80 active blocks. -/
theorem v0NegOrbitCountPaper_galoisField_eq_230_of_activeBlockLists
    (l : ∀ i : ActiveFixedBlock, List (NegativeProjectiveParams i.1))
    (hcover : ∀ i z, z ∈ l i) (hnodup : ∀ i, (l i).Nodup)
    (hsum : ∑ i : ActiveFixedBlock, (l i).length = 11040) :
    v0NegOrbitCountPaper (GaloisField 2 2) = 230 := by
  apply v0NegOrbitCountPaper_galoisField_eq_230_of_activeParamCounts
  calc
    (∑ i : ActiveFixedBlock, negativeProjectiveParamCount i.1) =
        ∑ i : ActiveFixedBlock, (l i).length := by
      apply Finset.sum_congr rfl
      intro i _
      exact negativeProjectiveParamCount_eq_length_of_cover_of_nodup i.1 (l i)
        (hcover i) (hnodup i)
    _ = 11040 := hsum

end

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.coords_normalizedOfParams
#print axioms Zpd.FZPDM2.V0F4.normalizedOfParams_smul
#print axioms Zpd.FZPDM2.V0F4.negativeParamSubMulAction
#print axioms Zpd.FZPDM2.V0F4.negativeParamSubtypeEquiv
#print axioms Zpd.FZPDM2.V0F4.negativeParamsEquivProjectiveProdUnits
#print axioms Zpd.FZPDM2.V0F4.negativeProjectiveParamCount
#print axioms Zpd.FZPDM2.V0F4.negativeParamCount_eq_three_mul_projective
#print axioms Zpd.FZPDM2.V0F4.negativeParamCount_sum_eq_three_mul
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_galoisField_eq_230_of_projectiveParamCounts
#print axioms Zpd.FZPDM2.V0F4.statement_v0_f4_fixed_of_projectiveParamCounts
#print axioms Zpd.FZPDM2.V0F4.negativeProjectiveParamCount_eq_length_of_cover_of_nodup
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_galoisField_eq_230_of_projectiveBlockLists
#print axioms Zpd.FZPDM2.V0F4.negativeProjectiveParamCount_eq_zero_of_fixedDims_eq_zero
#print axioms Zpd.FZPDM2.V0F4.sum_activeFixedBlock
#print axioms Zpd.FZPDM2.V0F4.card_activeFixedBlock
#print axioms Zpd.FZPDM2.V0F4.negativeProjectiveParamCount_sum_eq_active
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_galoisField_eq_230_of_activeParamCounts
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_galoisField_eq_230_of_activeBlockLists
#print axioms Zpd.FZPDM2.V0F4.fixedByConjEquiv
#print axioms Zpd.FZPDM2.V0F4.negativeXV0_smul_iff
#print axioms Zpd.FZPDM2.V0F4.negativeFixedConjEquiv
#print axioms Zpd.FZPDM2.V0F4.negativeFixedCountAt_conj
