import Research.Zpd.FzpdM2V0F4Total
import Research.Zpd.FzpdM2ExactCountCertificates

/-!
# Burnside reduction for the negative scalar-blind `F₄` census

The total census `691` is proved by Burnside on all nonzero normalized
scalar-blind vectors.  Negativity is invariant under the same scaled word
action, so Burnside also applies to the negative sub-action.  This file makes
that reduction explicit and then transports each fixed-space block to the
nonzero parameter vectors of its already checked kernel basis.

No numerical negativity certificate is assumed.  The final theorems expose
exactly the finite sums which remain to be evaluated.
-/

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

/-- The orbits of an invariant sub-action are the invariant orbits of the
ambient action.  The existential on the right is independent of the chosen
representative by invariance. -/
def orbitSubMulActionEquiv {G X : Type*} [Group G] [MulAction G X]
    (p : SubMulAction G X) :
    Quotient (MulAction.orbitRel G p) ≃
      {q : Quotient (MulAction.orbitRel G X) //
        ∃ x : X, Quotient.mk (MulAction.orbitRel G X) x = q ∧ x ∈ p} where
  toFun q := Quotient.liftOn' q
    (fun x => ⟨Quotient.mk (MulAction.orbitRel G X) x.1, ⟨x.1, rfl, x.2⟩⟩)
    (by
      intro a b hab
      apply Subtype.ext
      apply Quotient.sound
      change (MulAction.orbitRel G p) a b at hab
      rw [SubMulAction.orbitRel_of_subMul] at hab
      exact hab)
  invFun y := Quotient.mk (MulAction.orbitRel G p)
    ⟨Classical.choose y.2, (Classical.choose_spec y.2).2⟩
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      apply Quotient.sound
      have hspec := Classical.choose_spec
        (show ∃ z : X, Quotient.mk (MulAction.orbitRel G X) z =
          Quotient.mk (MulAction.orbitRel G X) x.1 ∧ z ∈ p from
            ⟨x.1, rfl, x.2⟩)
      have hambient : (MulAction.orbitRel G X) (Classical.choose
          (show ∃ z : X, Quotient.mk (MulAction.orbitRel G X) z =
            Quotient.mk (MulAction.orbitRel G X) x.1 ∧ z ∈ p from
              ⟨x.1, rfl, x.2⟩)) x.1 := Quotient.exact hspec.1
      exact SubMulAction.mem_orbit_subMul_iff.mpr hambient
  right_inv y := by
    apply Subtype.ext
    exact (Classical.choose_spec y.2).1

/-- Fixed points of an invariant sub-action are invariant ambient fixed
points. -/
def fixedBySubMulActionEquiv {G X : Type*} [Group G] [MulAction G X]
    (p : SubMulAction G X) (g : G) :
    MulAction.fixedBy p g ≃ {x : MulAction.fixedBy X g // x.1 ∈ p} where
  toFun x := ⟨⟨x.1.1, congrArg Subtype.val x.2⟩, x.1.2⟩
  invFun y := ⟨⟨y.1.1, y.2⟩, Subtype.ext y.1.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- Negativity of a nonzero normalized scalar-blind vector. -/
def NegativeXV0 (x : XV0) : Prop :=
  ¬ IsFZPD4 ((x.1.1 : V0Space GF4c) : P4c GF4c)

/-- Classical decidability for finite negative-subtype enumerations. -/
instance decidableNegativeXV0 (x : XV0) : Decidable (NegativeXV0 x) :=
  Classical.propDecidable _

/-- The negative vectors form an invariant sub-action. -/
def negativeSubMulAction : SubMulAction (GF4cˣ × G4Paper) XV0 where
  carrier := {x | NegativeXV0 x}
  smul_mem' g x hx := by
    have hrel := eqvGen_actFullV0N4 g x.1
    have hi := Zpd.FzpdM2.ExactCountCertificate.isFZPD4_iff_of_eqvGenV0 hrel
    exact (not_congr hi).mp hx

/-- Negative normalized group orbits. -/
abbrev NegativeOrbits := {q : OrbitQuotient //
  ∃ x : XV0, Quotient.mk (MulAction.orbitRel (GF4cˣ × G4Paper) XV0) x = q ∧
    NegativeXV0 x}

/-- Negative corrected paper orbits in `V₀`. -/
abbrev NegativePaperOrbits := {x : Quotient (g4OrbitSetoidV0Paper GF4c) //
  ∃ α : V0Space GF4c, Quotient.mk (g4OrbitSetoidV0Paper GF4c) α = x ∧
    ¬ IsFZPD4 (α : P4c GF4c)}

/-- The total-to-negative equivalence on normalized group orbits. -/
def negativeOrbitEquivPaperOrbits : NegativeOrbits ≃
    {p : PaperOrbits // ∃ α : V0Space GF4c,
      Quotient.mk (g4OrbitSetoidV0Paper GF4c) α = p.1 ∧
        ¬ IsFZPD4 (α : P4c GF4c)} :=
  paperOrbitEquiv.subtypeEquiv (by
    intro q
    constructor
    · rintro ⟨x, hx, hneg⟩
      subst q
      exact ⟨x.1.1, rfl, hneg⟩
    · intro h
      induction q using Quotient.inductionOn with
      | _ x =>
        rcases h with ⟨α, hα, hneg⟩
        refine ⟨x, rfl, ?_⟩
        have hrel : Relation.EqvGen (g4StepV0Paper GF4c) α x.1.1 :=
          Quotient.exact hα
        have hi := Zpd.FzpdM2.ExactCountCertificate.isFZPD4_iff_of_eqvGenV0 hrel
        exact (not_congr hi).mpr hneg)

/-- Remove the redundant non-line condition from a negative paper orbit. -/
def negativePaperOrbitsEquiv :
    {p : PaperOrbits // ∃ α : V0Space GF4c,
      Quotient.mk (g4OrbitSetoidV0Paper GF4c) α = p.1 ∧
        ¬ IsFZPD4 (α : P4c GF4c)} ≃ NegativePaperOrbits :=
  (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun x : Quotient (g4OrbitSetoidV0Paper GF4c) =>
      ∃ α : V0Space GF4c,
        (α : P4c GF4c) ∉ Submodule.span GF4c {s4Coeff GF4c} ∧
          Quotient.mk (g4OrbitSetoidV0Paper GF4c) α = x)
    (fun x : Quotient (g4OrbitSetoidV0Paper GF4c) =>
      ∃ α : V0Space GF4c, Quotient.mk (g4OrbitSetoidV0Paper GF4c) α = x ∧
        ¬ IsFZPD4 (α : P4c GF4c))).trans
    (Equiv.subtypeEquivRight (by
      intro x
      constructor
      · exact And.right
      · rintro ⟨α, hq, hneg⟩
        refine ⟨⟨α, ?_, hq⟩, ⟨α, hq, hneg⟩⟩
        intro hmem
        exact hneg (Zpd.FzpdM2.ExactCountCertificate.isFZPD4_of_mem_span_s4
          (α : P4c GF4c) hmem)))

/-- Negative normalized orbits are exactly the paper's negative corrected
`V₀` orbits. -/
def negativeOrbitEquiv :
    Quotient (MulAction.orbitRel (GF4cˣ × G4Paper) negativeSubMulAction) ≃
      NegativePaperOrbits :=
  (orbitSubMulActionEquiv negativeSubMulAction).trans
    (negativeOrbitEquivPaperOrbits.trans negativePaperOrbitsEquiv)

/-- Burnside's formula for the negative `V₀` census. -/
theorem negativeOrbitCount_mul_card_group :
    v0NegOrbitCountPaper GF4c * Fintype.card (GF4cˣ × G4Paper) =
      ∑ h : GF4cˣ × G4Paper,
        Fintype.card {x : MulAction.fixedBy XV0 h // NegativeXV0 x.1} := by
  classical
  letI : Fintype negativeSubMulAction := Fintype.ofFinite negativeSubMulAction
  letI : Fintype (Quotient
    (MulAction.orbitRel (GF4cˣ × G4Paper) negativeSubMulAction)) :=
      Fintype.ofFinite _
  letI (h : GF4cˣ × G4Paper) : Fintype (MulAction.fixedBy negativeSubMulAction h) :=
    Fintype.ofFinite _
  have hcard : Fintype.card (Quotient
      (MulAction.orbitRel (GF4cˣ × G4Paper) negativeSubMulAction)) =
        v0NegOrbitCountPaper GF4c := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr negativeOrbitEquiv]
    rfl
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (GF4cˣ × G4Paper) negativeSubMulAction
  calc
    v0NegOrbitCountPaper GF4c * Fintype.card (GF4cˣ × G4Paper) =
        Fintype.card (Quotient
          (MulAction.orbitRel (GF4cˣ × G4Paper) negativeSubMulAction)) *
            Fintype.card (GF4cˣ × G4Paper) := by rw [hcard]
    _ = ∑ h : GF4cˣ × G4Paper,
        Fintype.card (MulAction.fixedBy negativeSubMulAction h) := hb.symm
    _ = ∑ h : GF4cˣ × G4Paper,
        Fintype.card {x : MulAction.fixedBy XV0 h // NegativeXV0 x.1} := by
      apply Finset.sum_congr rfl
      intro h _
      exact Fintype.card_congr (fixedBySubMulActionEquiv negativeSubMulAction h)

/-- The group order in the negative Burnside formula is `144`. -/
theorem v0NegOrbitCountPaper_mul_144 :
    v0NegOrbitCountPaper GF4c * 144 =
      ∑ h : GF4cˣ × G4Paper,
        Fintype.card {x : MulAction.fixedBy XV0 h // NegativeXV0 x.1} := by
  have hg4 : Fintype.card G4Paper = 48 := of_decide_eq_true rfl
  have hc : Fintype.card (GF4cˣ × G4Paper) = 144 := by
    rw [Fintype.card_prod, Fintype.card_units, GF4c.card, hg4]
  rw [← hc]
  exact negativeOrbitCount_mul_card_group

/-- The negative count at one enumerated scaled symmetry. -/
def negativeFixedCount (i : Fin 144) : ℕ :=
  Fintype.card {x : MulAction.fixedBy XV0 (hOf144 i) // NegativeXV0 x.1}

/-- Exact reduction of `230` to the 144 fixed-space negative counts. -/
theorem v0NegOrbitCountPaper_gf4c_eq_230_of_fixedCounts
    (hsum : ∑ i : Fin 144, negativeFixedCount i = 33120) :
    v0NegOrbitCountPaper GF4c = 230 := by
  have hburn := v0NegOrbitCountPaper_mul_144
  rw [← Equiv.sum_comp h144Equiv
    (fun h : GF4cˣ × G4Paper =>
      Fintype.card {x : MulAction.fixedBy XV0 h // NegativeXV0 x.1})] at hburn
  change v0NegOrbitCountPaper GF4c * 144 = ∑ i : Fin 144, negativeFixedCount i at hburn
  rw [hsum] at hburn
  have hmul : v0NegOrbitCountPaper GF4c * 144 = 230 * 144 := by
    calc
      v0NegOrbitCountPaper GF4c * 144 = 33120 := hburn
      _ = 230 * 144 := of_decide_eq_true rfl
  exact Nat.mul_right_cancel (of_decide_eq_true rfl : 0 < 144) hmul

/-- Nonzero parameter vectors in a fixed kernel dimension. -/
abbrev NonzeroParams (d : ℕ) := {z : Fin d → GF4c // z ≠ 0}

/-- A checked kernel basis identifies its nonzero kernel vectors with nonzero
parameter vectors. -/
def nonzeroKernelEquivOfCheck {m n d : ℕ} {A : Matrix (Fin m) (Fin n) GF4c}
    {cert : Zpd.FzpdM2Certs.KernelCert (F := GF4c) m n d}
    (hc : cert.Check m n d A) :
    {w : Fin n → GF4c // w ≠ 0 ∧
      Zpd.FzpdM2Certs.matMulVecLM m n A w = 0} ≃ NonzeroParams d := by
  let e := kernelCoordEquiv cert hc
  exact
    { toFun := fun w => ⟨e ⟨w.1, w.2.2⟩, by
        intro hz
        apply w.2.1
        have hw := congrArg Subtype.val (e.symm_apply_apply ⟨w.1, w.2.2⟩)
        dsimp [e, kernelCoordEquiv] at hw
        calc
          w.1 = cert.B *ᵥ (cert.C *ᵥ w.1) := hw.symm
          _ = 0 := by rw [show cert.C *ᵥ w.1 = 0 from hz, Matrix.mulVec_zero]⟩
      invFun := fun z => ⟨(e.symm z.1).1, by
        intro hz
        apply z.2
        apply Zpd.FzpdM2Certs.certMap_injective hc.1
        change cert.B *ᵥ z.1 = cert.B *ᵥ 0
        rw [show cert.B *ᵥ z.1 = 0 from hz, Matrix.mulVec_zero],
        (e.symm z.1).2⟩
      left_inv := fun w =>
        Subtype.ext (congrArg
          (fun k : {v : Fin n → GF4c // A *ᵥ v = 0} => k.1)
          (e.symm_apply_apply ⟨w.1, w.2.2⟩))
      right_inv := fun z => Subtype.ext (e.apply_symm_apply z.1) }

/-- Negative fixed points transported to nonzero eight-coordinate kernel
vectors. -/
def negativeFixedEquivKernel (h : GF4cˣ × G4Paper) :
    {x : MulAction.fixedBy XV0 h // NegativeXV0 x.1} ≃
      {w : NonzeroFixedV0 h // NegativeXV0 ((fixedV0EquivKernel h).symm w).1} :=
  (fixedV0EquivKernel h).subtypeEquiv (by
    intro x
    rw [Equiv.symm_apply_apply])

/-- The full fixed space identified with its kernel parameters. -/
def fixedEquivParams (i : Fin 144) :
    MulAction.fixedBy XV0 (hOf144 i) ≃ NonzeroParams (fixedDims i) :=
  (fixedV0EquivKernel (hOf144 i)).trans
    (nonzeroKernelEquivOfCheck (fixedCerts_check i))

/-- Cardinality of one block's full parameter space. -/
lemma paramCard (i : Fin 144) :
    Fintype.card (NonzeroParams (fixedDims i)) = 4 ^ fixedDims i - 1 := by
  rw [← fixedV0Card i]
  exact Fintype.card_congr (fixedEquivParams i).symm

/-- The normalized nonzero vector reconstructed from one block's kernel
parameters. -/
def normalizedOfParams (i : Fin 144) (z : NonzeroParams (fixedDims i)) : XV0 :=
  (fixedEquivParams i).symm z |>.1

/-- Negativity on the compact parameter space of one fixed block. -/
def NegativeParams (i : Fin 144) (z : NonzeroParams (fixedDims i)) : Prop :=
  NegativeXV0 (normalizedOfParams i z)

/-- Classical decidability for finite parameter-subtype enumerations. -/
instance decidableNegativeParams (i : Fin 144) (z : NonzeroParams (fixedDims i)) :
    Decidable (NegativeParams i z) := Classical.propDecidable _

/-- Positivity on the same compact parameter space. -/
def PositiveParams (i : Fin 144) (z : NonzeroParams (fixedDims i)) : Prop :=
  IsFZPD4 (((normalizedOfParams i z).1.1 : V0Space GF4c) : P4c GF4c)

/-- Classical decidability for finite positive-subtype enumerations. -/
instance decidablePositiveParams (i : Fin 144) (z : NonzeroParams (fixedDims i)) :
    Decidable (PositiveParams i z) := Classical.propDecidable _

/-- Negative fixed points transported all the way to kernel parameters. -/
def negativeFixedEquivParams (i : Fin 144) :
    {x : MulAction.fixedBy XV0 (hOf144 i) // NegativeXV0 x.1} ≃
      {z : NonzeroParams (fixedDims i) // NegativeParams i z} :=
  (negativeFixedEquivKernel (hOf144 i)).trans
    ((nonzeroKernelEquivOfCheck (fixedCerts_check i)).subtypeEquiv (by
      intro w
      change NegativeXV0 ((fixedV0EquivKernel (hOf144 i)).symm w).1 ↔
        NegativeXV0 ((fixedV0EquivKernel (hOf144 i)).symm
          ((nonzeroKernelEquivOfCheck (fixedCerts_check i)).symm
            ((nonzeroKernelEquivOfCheck (fixedCerts_check i)) w))).1
      rw [Equiv.symm_apply_apply]))

/-- Number of negative parameter vectors in one certified fixed block. -/
def negativeParamCount (i : Fin 144) : ℕ :=
  Fintype.card {z : NonzeroParams (fixedDims i) // NegativeParams i z}

/-- The fixed-space and compact-parameter counts agree. -/
lemma negativeFixedCount_eq_paramCount (i : Fin 144) :
    negativeFixedCount i = negativeParamCount i := by
  exact Fintype.card_congr (negativeFixedEquivParams i)

/-- Number of positive parameter vectors in one certified fixed block. -/
def positiveParamCount (i : Fin 144) : ℕ :=
  Fintype.card {z : NonzeroParams (fixedDims i) // PositiveParams i z}

/-- The negative and positive parameters partition each full fixed block. -/
lemma negativeParamCount_add_positiveParamCount (i : Fin 144) :
    negativeParamCount i + positiveParamCount i = 4 ^ fixedDims i - 1 := by
  have hneg : negativeParamCount i =
      Fintype.card {z : NonzeroParams (fixedDims i) // ¬ PositiveParams i z} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun z => by rfl)
  have hcompl : Fintype.card {z : NonzeroParams (fixedDims i) // ¬ PositiveParams i z} =
      Fintype.card (NonzeroParams (fixedDims i)) - positiveParamCount i := by
    exact Fintype.card_subtype_compl (fun z => PositiveParams i z)
  have hle : positiveParamCount i ≤ Fintype.card (NonzeroParams (fixedDims i)) := by
    exact Fintype.card_subtype_le _
  calc
    negativeParamCount i + positiveParamCount i =
        Fintype.card {z : NonzeroParams (fixedDims i) // ¬ PositiveParams i z} +
          positiveParamCount i := by rw [hneg]
    _ = (Fintype.card (NonzeroParams (fixedDims i)) - positiveParamCount i) +
          positiveParamCount i := by rw [hcompl]
    _ = Fintype.card (NonzeroParams (fixedDims i)) := Nat.sub_add_cancel hle
    _ = 4 ^ fixedDims i - 1 := paramCard i

/-- Exact reduction of `thm:v0-f4`'s negative conjunct to finite checks on
nonzero parameter vectors of the 144 certified fixed kernels. -/
theorem v0NegOrbitCountPaper_gf4c_eq_230_of_paramCounts
    (hsum : ∑ i : Fin 144, negativeParamCount i = 33120) :
    v0NegOrbitCountPaper GF4c = 230 := by
  apply v0NegOrbitCountPaper_gf4c_eq_230_of_fixedCounts
  calc
    (∑ i : Fin 144, negativeFixedCount i) =
        ∑ i : Fin 144, negativeParamCount i := by
      apply Finset.sum_congr rfl
      intro i _
      exact negativeFixedCount_eq_paramCount i
    _ = 33120 := hsum

/-- The same reduction transported to the paper's `GaloisField 2 2`. -/
theorem v0NegOrbitCountPaper_galoisField_eq_230_of_paramCounts
    (hsum : ∑ i : Fin 144, negativeParamCount i = 33120) :
    v0NegOrbitCountPaper (GaloisField 2 2) = 230 := by
  rw [← Zpd.FzpdM2.F4Arithmetic.F4.v0NegOrbitCountPaper_eq_of_ringEquiv
    GF4c.ringEquivGaloisField]
  exact v0NegOrbitCountPaper_gf4c_eq_230_of_paramCounts hsum

/-- Equivalent reduction using positive certificates.  The required sum is
`144 * 461`, the Burnside count of the `461` positive paper orbits. -/
theorem v0NegOrbitCountPaper_galoisField_eq_230_of_positiveParamCounts
    (hpos : ∑ i : Fin 144, positiveParamCount i = 66384) :
    v0NegOrbitCountPaper (GaloisField 2 2) = 230 := by
  apply v0NegOrbitCountPaper_galoisField_eq_230_of_paramCounts
  have htotal : (∑ i : Fin 144, negativeParamCount i) +
      (∑ i : Fin 144, positiveParamCount i) = 99504 := by
    calc
      (∑ i : Fin 144, negativeParamCount i) +
          (∑ i : Fin 144, positiveParamCount i) =
          ∑ i : Fin 144, (negativeParamCount i + positiveParamCount i) := by
        rw [Finset.sum_add_distrib]
      _ = ∑ i : Fin 144, (4 ^ fixedDims i - 1) := by
        apply Finset.sum_congr rfl
        intro i _
        exact negativeParamCount_add_positiveParamCount i
      _ = 99504 := fixedDims_sum
  rw [hpos] at htotal
  apply Nat.add_right_cancel (m := 66384)
  calc
    (∑ i : Fin 144, negativeParamCount i) + 66384 = 99504 := htotal
    _ = 33120 + 66384 := of_decide_eq_true rfl

/-- An exhaustive duplicate-free list certifies one block's negative parameter
count.  Each list element itself carries the semantic negativity proof. -/
lemma negativeParamCount_eq_length_of_cover_of_nodup (i : Fin 144)
    (l : List {z : NonzeroParams (fixedDims i) // NegativeParams i z})
    (hcover : ∀ z, z ∈ l) (hnodup : l.Nodup) :
    negativeParamCount i = l.length := by
  classical
  rw [negativeParamCount, ← Nat.card_eq_fintype_card]
  exact Zpd.FzpdM2.ExactCountCertificate.natCard_eq_length_of_cover_of_nodup
    l hcover hnodup

/-- The negative `F₄` count reduces to independent exact-list certificates for
all 144 fixed blocks. -/
theorem v0NegOrbitCountPaper_galoisField_eq_230_of_blockLists
    (l : ∀ i : Fin 144, List {z : NonzeroParams (fixedDims i) // NegativeParams i z})
    (hcover : ∀ i z, z ∈ l i) (hnodup : ∀ i, (l i).Nodup)
    (hsum : ∑ i : Fin 144, (l i).length = 33120) :
    v0NegOrbitCountPaper (GaloisField 2 2) = 230 := by
  apply v0NegOrbitCountPaper_galoisField_eq_230_of_paramCounts
  calc
    (∑ i : Fin 144, negativeParamCount i) =
        ∑ i : Fin 144, (l i).length := by
      apply Finset.sum_congr rfl
      intro i _
      exact negativeParamCount_eq_length_of_cover_of_nodup i (l i)
        (hcover i) (hnodup i)
    _ = 33120 := hsum

/-- Corrected `thm:v0-f4`, reduced to the same compact block certificates.
The first conjunct is the already proved total `691`; the second remains an
explicit numerical hypothesis here. -/
theorem statement_v0_f4_fixed_of_paramCounts
    (hsum : ∑ i : Fin 144, negativeParamCount i = 33120) :
    Statement_v0_f4_fixed := by
  constructor
  · exact v0OrbitCountPaper_galoisField
  · exact v0NegOrbitCountPaper_galoisField_eq_230_of_paramCounts hsum

end

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.orbitSubMulActionEquiv
#print axioms Zpd.FZPDM2.V0F4.fixedBySubMulActionEquiv
#print axioms Zpd.FZPDM2.V0F4.NegativeXV0
#print axioms Zpd.FZPDM2.V0F4.decidableNegativeXV0
#print axioms Zpd.FZPDM2.V0F4.negativeSubMulAction
#print axioms Zpd.FZPDM2.V0F4.NegativeOrbits
#print axioms Zpd.FZPDM2.V0F4.NegativePaperOrbits
#print axioms Zpd.FZPDM2.V0F4.negativeOrbitEquivPaperOrbits
#print axioms Zpd.FZPDM2.V0F4.negativePaperOrbitsEquiv
#print axioms Zpd.FZPDM2.V0F4.negativeOrbitEquiv
#print axioms Zpd.FZPDM2.V0F4.negativeOrbitCount_mul_card_group
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_mul_144
#print axioms Zpd.FZPDM2.V0F4.negativeFixedCount
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_gf4c_eq_230_of_fixedCounts
#print axioms Zpd.FZPDM2.V0F4.NonzeroParams
#print axioms Zpd.FZPDM2.V0F4.nonzeroKernelEquivOfCheck
#print axioms Zpd.FZPDM2.V0F4.negativeFixedEquivKernel
#print axioms Zpd.FZPDM2.V0F4.normalizedOfParams
#print axioms Zpd.FZPDM2.V0F4.NegativeParams
#print axioms Zpd.FZPDM2.V0F4.decidableNegativeParams
#print axioms Zpd.FZPDM2.V0F4.negativeFixedEquivParams
#print axioms Zpd.FZPDM2.V0F4.negativeParamCount
#print axioms Zpd.FZPDM2.V0F4.negativeFixedCount_eq_paramCount
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_gf4c_eq_230_of_paramCounts
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_galoisField_eq_230_of_paramCounts
#print axioms Zpd.FZPDM2.V0F4.negativeParamCount_eq_length_of_cover_of_nodup
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_galoisField_eq_230_of_blockLists
#print axioms Zpd.FZPDM2.V0F4.statement_v0_f4_fixed_of_paramCounts
#print axioms Zpd.FZPDM2.V0F4.fixedEquivParams
#print axioms Zpd.FZPDM2.V0F4.paramCard
#print axioms Zpd.FZPDM2.V0F4.PositiveParams
#print axioms Zpd.FZPDM2.V0F4.decidablePositiveParams
#print axioms Zpd.FZPDM2.V0F4.positiveParamCount
#print axioms Zpd.FZPDM2.V0F4.negativeParamCount_add_positiveParamCount
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_galoisField_eq_230_of_positiveParamCounts
