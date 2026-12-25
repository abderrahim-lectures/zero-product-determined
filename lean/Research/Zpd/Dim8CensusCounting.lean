import Research.Zpd.Dim8CensusExistence
import Research.Zpd.Dim8Counting

set_option linter.style.haveILetI false

/-!
# Isomorphism invariants for the exceptional eight-dimensional models

This module proves the non-isomorphism inputs needed to turn the main census
into the cardinality formula in `cor:counts`.  The center of a matrix algebra
over a commutative field recovers the coefficient field, while the kernel of
the constant-part map is a nonzero proper ideal of `D₈`.
-/

namespace ZpdPaper.CensusCounting

noncomputable section

open Zpd

universe u v w

/-- The scalar-matrix identification of a commutative coefficient field `D`
with the `F`-algebra center of `Matrix n n D`. -/
def matrixCenterEquiv (F D : Type*) [Field F] [Field D] [Algebra F D]
    (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    D ≃ₐ[F] Subalgebra.center F (Matrix n n D) := by
  let f : D →ₐ[F] Subalgebra.center F (Matrix n n D) :=
    (Matrix.scalarAlgHom n F).codRestrict (Subalgebra.center F (Matrix n n D))
      (fun d => by
        change Matrix.scalar n d ∈ Set.center (Matrix n n D)
        rw [Matrix.center_eq_range]
        exact ⟨d, rfl⟩)
  apply AlgEquiv.ofBijective f
  constructor
  · intro x y hxy
    have h := congrArg Subtype.val hxy
    change Matrix.scalar n x = Matrix.scalar n y at h
    exact Matrix.scalar_inj.mp h
  · intro z
    have hz : (z : Matrix n n D) ∈ Set.range (Matrix.scalar n) := by
      rw [← Matrix.center_eq_range]
      exact z.2
    obtain ⟨d, hd⟩ := hz
    exact ⟨d, Subtype.ext hd⟩

/-- An `F`-algebra isomorphism of matrix algebras over commutative fields
induces an `F`-algebra isomorphism of their coefficient fields by passing to
centers and removing scalar matrices. -/
def qdCenterAlgEquiv {F : Type u} {D : Type v} {E : Type w}
    [Field F] [Field D] [Field E] [Algebra F D] [Algebra F E]
    (e : Matrix (Fin 2) (Fin 2) D ≃ₐ[F] Matrix (Fin 2) (Fin 2) E) :
    D ≃ₐ[F] E :=
  (matrixCenterEquiv F D (Fin 2)).trans
    ((Subalgebra.centerCongr e).trans (matrixCenterEquiv F E (Fin 2)).symm)

/-- Two-by-two matrix algebras over commutative fields are `F`-algebra
isomorphic exactly when their coefficient fields are `F`-algebra isomorphic. -/
theorem matrix2_algEquiv_iff_coefficient_algEquiv
    {F : Type u} {D : Type v} {E : Type w}
    [Field F] [Field D] [Field E] [Algebra F D] [Algebra F E] :
    Nonempty (Matrix (Fin 2) (Fin 2) D ≃ₐ[F] Matrix (Fin 2) (Fin 2) E) ↔
      Nonempty (D ≃ₐ[F] E) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨qdCenterAlgEquiv e⟩
  · rintro ⟨e⟩
    exact ⟨e.mapMatrix⟩

/-- For nonsquare parameters in characteristic two, the normalized `Q_D`
models are isomorphic exactly when the parameters give the same square class.
This is the matrix-model form of `Counting.qa_algEquiv_iff`. -/
theorem qd_quadraticAlgebra_algEquiv_iff {F : Type u} [Field F] [CharP F 2]
    (c d : F) [Fact (¬ IsSquare c)] [Fact (¬ IsSquare d)] :
    Nonempty (QD F (QuadraticAlgebra F c 0) ≃ₐ[F] QD F (QuadraticAlgebra F d 0)) ↔
      ∃ a s : F, s ≠ 0 ∧ c = a ^ 2 + s ^ 2 * d := by
  rw [matrix2_algEquiv_iff_coefficient_algEquiv]
  exact Counting.qa_algEquiv_iff c d Fact.out Fact.out

/-- The kernel of the constant-part map on `D₈` is nonzero: the matrix with
one entry `ε` and all other entries zero belongs to it. -/
lemma d8_scalarKer_ne_bot (F : Type u) [Field F] :
    RingHom.ker (d8ScalarMap F).toRingHom ≠ ⊥ := by
  intro hbot
  let X : D8 F := Zpd.Models.matE 0 0 DualNumber.eps
  have hXker : X ∈ RingHom.ker (d8ScalarMap F).toRingHom := by
    rw [RingHom.mem_ker]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, d8ScalarMap_apply, Zpd.Models.matE_apply, DualNumber]
  have hXbot : X ∈ (⊥ : Ideal (D8 F)) := by
    rw [← hbot]
    exact hXker
  have hXzero : X = 0 := by
    simpa only [Ideal.mem_bot] using hXbot
  have hentry := congrFun (congrFun hXzero 0) 0
  have heps : DualNumber.eps = (0 : DualNumber F) := by
    simpa [X, Zpd.Models.matE_apply] using hentry
  have hsnd := congrArg TrivSqZeroExt.snd heps
  simp only [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at hsnd
  exact one_ne_zero hsnd

/-- The constant-part kernel is proper, since it does not contain the unit. -/
lemma d8_scalarKer_ne_top (F : Type u) [Field F] :
    RingHom.ker (d8ScalarMap F).toRingHom ≠ ⊤ := by
  intro htop
  have hone : (1 : D8 F) ∈ RingHom.ker (d8ScalarMap F).toRingHom := by
    rw [htop]
    trivial
  rw [RingHom.mem_ker] at hone
  have hmap : d8ScalarMap F 1 = 0 := hone
  have honeZero : (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
    simpa only [map_one] using hmap
  exact one_ne_zero honeZero

/-- `D₈` is not a simple ring: its constant-part kernel is a nonzero proper
two-sided ideal. -/
lemma d8_not_isSimpleRing (F : Type u) [Field F] : ¬ IsSimpleRing (D8 F) := by
  intro hsimple
  rcases (isSimpleRing_iff_isTwoSided_imp.mp hsimple).2
      (RingHom.ker (d8ScalarMap F).toRingHom) inferInstance with hbot | htop
  · exact d8_scalarKer_ne_bot F hbot
  · exact d8_scalarKer_ne_top F htop

/-- No `Q_D = M₂(D)` over a field `D` is `F`-algebra isomorphic to `D₈`:
simplicity transports across a ring isomorphism, but `D₈` is not simple. -/
theorem qd_not_algEquiv_d8 {F : Type u} {D : Type v}
    [Field F] [Field D] [Algebra F D] :
    ¬ Nonempty (QD F D ≃ₐ[F] D8 F) := by
  rintro ⟨e⟩
  have hsimpleQD : IsSimpleRing (QD F D) := by
    haveI : IsSimpleRing D := DivisionRing.isSimpleRing D
    exact IsSimpleRing.matrix (Fin 2) D
  have hsimpleD8 : IsSimpleRing (D8 F) :=
    IsSimpleRing.of_ringEquiv e.toRingEquiv hsimpleQD
  exact d8_not_isSimpleRing F hsimpleD8

/-- The symmetric form of the `Q_D`/`D₈` non-isomorphism statement. -/
theorem d8_not_algEquiv_qd {F : Type u} {D : Type v}
    [Field F] [Field D] [Algebra F D] :
    ¬ Nonempty (D8 F ≃ₐ[F] QD F D) := by
  rintro ⟨e⟩
  exact qd_not_algEquiv_d8 (F := F) (D := D) ⟨e.symm⟩

/-- The type of nonsquare parameters indexing normalized quadratic models. -/
abbrev Nonsquare (F : Type u) [Field F] := {c : F // ¬ IsSquare c}

/-- A nonsquare subtype element supplies the `Fact` needed by Mathlib's field
instance on `QuadraticAlgebra`. -/
instance nonsquareFact {F : Type u} [Field F] (c : Nonsquare F) :
    Fact (¬ IsSquare c.1) := ⟨c.2⟩

/-- Indices for the normalized exceptional models: `none` is `D₈`, and
`some c` is `Q_c` for the quadratic algebra associated with `c`. -/
abbrev ExceptionalIndex (F : Type u) [Field F] := Option (Nonsquare F)

/-- The normalized exceptional algebra attached to an index. -/
def ExceptionalModel (F : Type u) [Field F] [CharP F 2] :
    ExceptionalIndex F → Type u
  | none => D8 F
  | some c => QD F (QuadraticAlgebra F c.1 0)

/-- Ring structure on a normalized exceptional model, split according to its
index so that the appropriate concrete model instance is used. -/
noncomputable instance exceptionalModelRing (F : Type u) [Field F] [CharP F 2]
    (i : ExceptionalIndex F) : Ring (ExceptionalModel F i) := by
  cases i with
  | none =>
      change Ring (D8 F)
      infer_instance
  | some c =>
      change Ring (QD F (QuadraticAlgebra F c.1 0))
      infer_instance

/-- The given `F`-algebra structure on a normalized exceptional model. -/
noncomputable instance exceptionalModelAlgebra (F : Type u) [Field F] [CharP F 2]
    (i : ExceptionalIndex F) : Algebra F (ExceptionalModel F i) := by
  cases i with
  | none =>
      change Algebra F (D8 F)
      infer_instance
  | some c =>
      change Algebra F (QD F (QuadraticAlgebra F c.1 0))
      infer_instance

/-- Two normalized model indices are related when their associated algebras
are `F`-algebra isomorphic. -/
def exceptionalModelSetoid (F : Type u) [Field F] [CharP F 2] :
    Setoid (ExceptionalIndex F) where
  r i j := Nonempty (ExceptionalModel F i ≃ₐ[F] ExceptionalModel F j)
  iseqv := by
    constructor
    · intro i
      exact ⟨AlgEquiv.refl⟩
    · rintro i j ⟨e⟩
      exact ⟨e.symm⟩
    · rintro i j k ⟨e⟩ ⟨f⟩
      exact ⟨e.trans f⟩

/-- Isomorphism classes of the normalized exceptional models. -/
abbrev ExceptionalClass (F : Type u) [Field F] [CharP F 2] :=
  Quotient (exceptionalModelSetoid F)

/-- Map a normalized model class to `none` for `D₈` or to the square-class
quotient for a normalized `Q_c`.  The non-isomorphism theorems prove that this
respects the model setoid. -/
def exceptionalClassToOption (F : Type u) [Field F] [CharP F 2] :
    ExceptionalClass F → Option (Counting.PIExtIso F) :=
  Quotient.lift
    (fun i => match i with
      | none => none
      | some c => some (Quotient.mk (Counting.sameSquareClassSetoid F) c))
    (by
      intro i j hij
      cases i with
      | none =>
          cases j with
          | none => rfl
          | some d =>
              change Nonempty (D8 F ≃ₐ[F] QD F (QuadraticAlgebra F d.1 0)) at hij
              exact (d8_not_algEquiv_qd (F := F)
                (D := QuadraticAlgebra F d.1 0) hij).elim
      | some c =>
          cases j with
          | none =>
              change Nonempty (QD F (QuadraticAlgebra F c.1 0) ≃ₐ[F] D8 F) at hij
              exact (qd_not_algEquiv_d8 (F := F)
                (D := QuadraticAlgebra F c.1 0) hij).elim
          | some d =>
              change Nonempty (QD F (QuadraticAlgebra F c.1 0) ≃ₐ[F]
                QD F (QuadraticAlgebra F d.1 0)) at hij
              have hcd : Quotient.mk (Counting.sameSquareClassSetoid F) c =
                  Quotient.mk (Counting.sameSquareClassSetoid F) d :=
                Quotient.sound ((qd_quadraticAlgebra_algEquiv_iff c.1 d.1).mp hij)
              exact congrArg some hcd)

/-- The inverse map sends a square class to the class of its normalized `Q_c`
model.  The quadratic-model isomorphism criterion proves well-definedness. -/
def optionToExceptionalClass (F : Type u) [Field F] [CharP F 2] :
    Option (Counting.PIExtIso F) → ExceptionalClass F
  | none => Quotient.mk (exceptionalModelSetoid F) none
  | some q =>
      Quotient.lift
        (fun c => Quotient.mk (exceptionalModelSetoid F) (some c))
        (by
          intro c d hcd
          apply Quotient.sound
          change Nonempty (QD F (QuadraticAlgebra F c.1 0) ≃ₐ[F]
            QD F (QuadraticAlgebra F d.1 0))
          exact (qd_quadraticAlgebra_algEquiv_iff c.1 d.1).mpr hcd) q

/-- The normalized exceptional model classes are equivalent to an optional
square class: the extra `none` value is precisely the `D₈` class. -/
def exceptionalClassEquivOption (F : Type u) [Field F] [CharP F 2] :
    ExceptionalClass F ≃ Option (Counting.PIExtIso F) where
  toFun := exceptionalClassToOption F
  invFun := optionToExceptionalClass F
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h i =>
        cases i with
        | none => rfl
        | some c => rfl
  right_inv q := by
    cases q with
    | none => rfl
    | some q =>
        induction q using Quotient.inductionOn with
        | h c => rfl

/-- The number of normalized exceptional model isomorphism classes is
`1 + N_F` in characteristic two. -/
theorem card_exceptionalClass (F : Type u) [Field F] [CharP F 2] :
    Cardinal.mk (ExceptionalClass F) = 1 + Counting.NF F := by
  calc
    Cardinal.mk (ExceptionalClass F) = Cardinal.mk (Option (Counting.PIExtIso F)) :=
      Cardinal.mk_congr (exceptionalClassEquivOption F)
    _ = Cardinal.mk (Counting.PIExtIso F) + 1 := Cardinal.mk_option
    _ = Counting.NF F + 1 := rfl
    _ = 1 + Counting.NF F := add_comm _ _

/-- Normalized exceptional classes over an arbitrary field.  Outside
characteristic two there are no quadratic models, so this is just `Unit`. -/
noncomputable def ExceptionalClassAll (F : Type u) [Field F] : Type u := by
  classical
  exact if h : CharP F 2 then @ExceptionalClass F _ h else ULift.{u} Unit

/-- Over every field, the normalized exceptional model classes have cardinality
`1 + N_F`; the characteristic-two case is the quotient computation above, and
the other case is the single `D₈` class. -/
theorem card_exceptionalClassAll (F : Type u) [Field F] :
    Cardinal.mk (ExceptionalClassAll F) = 1 + Counting.NFAll F := by
  classical
  by_cases h : CharP F 2
  · letI : CharP F 2 := h
    unfold ExceptionalClassAll
    rw [dite_eq_left h, Counting.NFAll_eq_NF F]
    exact card_exceptionalClass F
  · unfold ExceptionalClassAll
    rw [dite_eq_right h, Counting.NFAll_eq_zero_of_not_charP_two F h]
    rw [Cardinal.mk_eq_one (ULift.{u} Unit), add_zero]

/-- A bundled eight-dimensional unital associative `F`-algebra satisfying all
the hypotheses of a failure counted by `cor:counts`.  The carrier is in the
same universe as `F`. -/
structure FailureAlgebra (F : Type u) [Field F] where
  carrier : Type u
  [ring : Ring carrier]
  [algebra : Algebra F carrier]
  [finite : FiniteDimensional F carrier]
  finrank_eq : Module.finrank F carrier = 8
  hzpd : IsZPDAlgebra (K := F) (A := carrier)
  hnot2 : ¬ IsTwoSidedZPDAlgebra (K := F) (A := carrier)
  hnonsplit : ∀ k : ℕ, ¬ Nonempty ((carrier ⧸ Ring.jacobson carrier) ≃ₐ[F] (Fin k → F))

/- The structure projections supply the carrier's typeclass instances. -/
attribute [instance] FailureAlgebra.ring FailureAlgebra.algebra FailureAlgebra.finite

/-- Bundled failures are related when their carriers are `F`-algebra
isomorphic. -/
def failureAlgebraSetoid (F : Type u) [Field F] : Setoid (FailureAlgebra F) where
  r x y := Nonempty (x.carrier ≃ₐ[F] y.carrier)
  iseqv := by
    constructor
    · intro x
      exact ⟨AlgEquiv.refl⟩
    · rintro x y ⟨e⟩
      exact ⟨e.symm⟩
    · rintro x y z ⟨e⟩ ⟨f⟩
      exact ⟨e.trans f⟩

/-- Isomorphism classes of bundled eight-dimensional failures. -/
abbrev FailureClass (F : Type u) [Field F] := Quotient (failureAlgebraSetoid F)

/-- Package the proved census data for a concrete algebra as a bundled
failure.  Finite dimensionality follows from the positive finrank hypothesis. -/
def failureAlgebraOfData (F : Type u) [Field F] (A : Type u) [Ring A] [Algebra F A]
    (hdim : Module.finrank F A = 8)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hnot2 : ¬ IsTwoSidedZPDAlgebra (K := F) (A := A))
    (hns : ∀ k : ℕ, ¬ Nonempty ((A ⧸ Ring.jacobson A) ≃ₐ[F] (Fin k → F))) :
    FailureAlgebra F where
  carrier := A
  ring := inferInstance
  algebra := inferInstance
  finite := FiniteDimensional.of_finrank_pos (K := F) (V := A) (by rw [hdim]; norm_num)
  finrank_eq := hdim
  hzpd := hzpd
  hnot2 := hnot2
  hnonsplit := hns

/-- Package the proved census data for `D₈` as a bundled failure over an
arbitrary field. -/
noncomputable def d8FailureAlgebra (F : Type u) [Field F] : FailureAlgebra F := by
  obtain ⟨hdim, hzpd, hnot2, hns⟩ := D8_census_data F
  exact failureAlgebraOfData F (D8 F) hdim hzpd hnot2 hns

/-- View each normalized exceptional model as a bundled failure using the
already proved `D8_census_data` and `QD_census_data`. -/
noncomputable def normalizedFailureAlgebra (F : Type u) [Field F] [CharP F 2]
    (i : ExceptionalIndex F) : FailureAlgebra F := by
  cases i with
  | none => exact d8FailureAlgebra F
  | some c =>
      letI : Algebra.IsQuadraticExtension F (QuadraticAlgebra F c.1 0) := inferInstance
      letI : IsPurelyInseparable F (QuadraticAlgebra F c.1 0) :=
        Counting.qa_isPurelyInseparable c.1 c.2
      obtain ⟨hdim, hzpd, hnot2, hns⟩ :=
        QD_census_data (F := F) (D := QuadraticAlgebra F c.1 0)
      exact failureAlgebraOfData F (QD F (QuadraticAlgebra F c.1 0))
        hdim hzpd hnot2 hns

/-- The carrier of a normalized bundled failure is definitionally the
corresponding normalized model, witnessed by the identity algebra equivalence. -/
noncomputable def normalizedFailureAlgebraAlgEquiv (F : Type u) [Field F] [CharP F 2]
    (i : ExceptionalIndex F) :
    (normalizedFailureAlgebra F i).carrier ≃ₐ[F] ExceptionalModel F i := by
  cases i with
  | none => exact AlgEquiv.refl
  | some c => exact AlgEquiv.refl

/-- The forward classification needed for `cor:counts`: every bundled failure
is isomorphic to one of the normalized exceptional models.  This is precisely
the remaining input from `thm:main-census`, including its `prop:blocks` branch. -/
def CensusNormalization (F : Type u) [Field F] [CharP F 2] : Prop :=
  ∀ x : FailureAlgebra F, ∃ i : ExceptionalIndex F,
    Nonempty (x.carrier ≃ₐ[F] ExceptionalModel F i)

/-- Choose the normalized model index supplied by a census normalization. -/
noncomputable def normalizationIndex {F : Type u} [Field F] [CharP F 2]
    (h : CensusNormalization F) (x : FailureAlgebra F) : ExceptionalIndex F :=
  (h x).choose

/-- Choose the algebra isomorphism to the selected normalized model. -/
noncomputable def normalizationAlgEquiv {F : Type u} [Field F] [CharP F 2]
    (h : CensusNormalization F) (x : FailureAlgebra F) :
    x.carrier ≃ₐ[F] ExceptionalModel F (normalizationIndex h x) :=
  Classical.choice (h x).choose_spec

/-- Map an arbitrary failure class to its chosen normalized model class.  If
two bundled failures are isomorphic, composition with the chosen normalization
isomorphisms shows that their normalized indices are related. -/
noncomputable def failureClassToExceptional {F : Type u} [Field F] [CharP F 2]
    (h : CensusNormalization F) :
    FailureClass F → ULift.{u + 1} (ExceptionalClass F) :=
  Quotient.lift
    (fun x => ULift.up (Quotient.mk (exceptionalModelSetoid F) (normalizationIndex h x)))
    (by
      intro x y hxy
      apply ULift.ext
      apply Quotient.sound
      change Nonempty (ExceptionalModel F (normalizationIndex h x) ≃ₐ[F]
        ExceptionalModel F (normalizationIndex h y))
      obtain ⟨e⟩ := hxy
      exact ⟨(normalizationAlgEquiv h x).symm.trans
        (e.trans (normalizationAlgEquiv h y))⟩)

/-- The normalization map is injective: equality of normalized quotient classes
composes with the two chosen isomorphisms to give an isomorphism of the
original carriers. -/
lemma failureClassToExceptional_injective {F : Type u} [Field F] [CharP F 2]
    (h : CensusNormalization F) : Function.Injective (failureClassToExceptional h) := by
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
          intro hxy
          apply Quotient.sound
          have hq : Quotient.mk (exceptionalModelSetoid F) (normalizationIndex h x) =
              Quotient.mk (exceptionalModelSetoid F) (normalizationIndex h y) :=
            congrArg ULift.down hxy
          have hrel := Quotient.exact hq
          change Nonempty (x.carrier ≃ₐ[F] y.carrier)
          obtain ⟨e⟩ := hrel
          exact ⟨(normalizationAlgEquiv h x).trans
            (e.trans (normalizationAlgEquiv h y).symm)⟩

/-- Every normalized class is hit by the bundled failure constructed from that
same normalized model.  The chosen normalization of this model may have a
different index, but the chosen isomorphism proves the two indices related. -/
lemma failureClassToExceptional_surjective {F : Type u} [Field F] [CharP F 2]
    (h : CensusNormalization F) : Function.Surjective (failureClassToExceptional h) := by
  rintro ⟨q⟩
  induction q using Quotient.inductionOn with
  | h i =>
      let x := normalizedFailureAlgebra F i
      refine ⟨Quotient.mk (failureAlgebraSetoid F) x, ?_⟩
      apply ULift.ext
      apply Quotient.sound
      change Nonempty (ExceptionalModel F (normalizationIndex h x) ≃ₐ[F]
        ExceptionalModel F i)
      exact ⟨(normalizationAlgEquiv h x).symm.trans
        (normalizedFailureAlgebraAlgEquiv F i)⟩

/-- A census normalization induces an equivalence between arbitrary bundled
failure classes and normalized exceptional model classes. -/
noncomputable def failureClassEquivExceptionalOfCensus {F : Type u} [Field F] [CharP F 2]
    (h : CensusNormalization F) :
    FailureClass F ≃ ULift.{u + 1} (ExceptionalClass F) :=
  Equiv.ofBijective (failureClassToExceptional h)
    ⟨failureClassToExceptional_injective h, failureClassToExceptional_surjective h⟩

/-- **Interface form of `cor:counts` in characteristic two.**  Once the main
census supplies `CensusNormalization F`, the literal number of arbitrary
isomorphism classes of failures is `1 + N_F`, with the universe lift required
by bundling carriers from `Type u`. -/
theorem card_failureClass_of_census {F : Type u} [Field F] [CharP F 2]
    (h : CensusNormalization F) :
    Cardinal.mk (FailureClass F) = 1 + Cardinal.lift.{u + 1} (Counting.NF F) := by
  calc
    Cardinal.mk (FailureClass F) = Cardinal.mk (ULift.{u + 1} (ExceptionalClass F)) :=
      Cardinal.mk_congr (failureClassEquivExceptionalOfCensus h)
    _ = Cardinal.lift.{u + 1} (Cardinal.mk (ExceptionalClass F)) :=
      Cardinal.mk_uLift _
    _ = Cardinal.lift.{u + 1} (1 + Counting.NF F) := by
      rw [card_exceptionalClass]
    _ = 1 + Cardinal.lift.{u + 1} (Counting.NF F) := by
      rw [Cardinal.lift_add, Cardinal.lift_one]

/-- Outside characteristic two, the forward main census says that every
bundled failure is isomorphic to `D₈`. -/
def D8Normalization (F : Type u) [Field F] : Prop :=
  ∀ x : FailureAlgebra F, Nonempty (x.carrier ≃ₐ[F] D8 F)

/-- **Interface form of `cor:counts` outside characteristic two.**  If every
failure normalizes to `D₈`, there is exactly one isomorphism class, in
agreement with `N_F = 0`. -/
theorem card_failureClass_of_not_charP_two_of_census {F : Type u} [Field F]
    (hchar : ¬ CharP F 2) (h : D8Normalization F) :
    Cardinal.mk (FailureClass F) = 1 + Cardinal.lift.{u + 1} (Counting.NFAll F) := by
  letI : Nonempty (FailureClass F) :=
    ⟨Quotient.mk (failureAlgebraSetoid F) (d8FailureAlgebra F)⟩
  letI : Subsingleton (FailureClass F) := by
    constructor
    intro x y
    induction x using Quotient.inductionOn with
    | h x =>
        induction y using Quotient.inductionOn with
        | h y =>
            apply Quotient.sound
            obtain ⟨ex⟩ := h x
            obtain ⟨ey⟩ := h y
            exact ⟨ex.trans ey.symm⟩
  rw [Cardinal.mk_eq_one (FailureClass F),
    Counting.NFAll_eq_zero_of_not_charP_two F hchar, Cardinal.lift_zero, add_zero]

/-- The complete forward classification input for `cor:counts`, split according
to whether the field has characteristic two. -/
def CensusNormalizationAll (F : Type u) [Field F] : Prop :=
  (∀ h : CharP F 2, @CensusNormalization F _ h) ∧
    (¬ CharP F 2 → D8Normalization F)

/-- **Interface form of `cor:counts` over every field.**  The two branches of
`CensusNormalizationAll` are exactly the forward assertions still needed from
`thm:main-census`; the converse for the exceptional models is already proved
in `Dim8CensusExistence`. -/
theorem card_failureClass_of_censusAll {F : Type u} [Field F]
    (h : CensusNormalizationAll F) :
    Cardinal.mk (FailureClass F) = 1 + Cardinal.lift.{u + 1} (Counting.NFAll F) := by
  by_cases hchar : CharP F 2
  · letI : CharP F 2 := hchar
    rw [Counting.NFAll_eq_NF F]
    exact card_failureClass_of_census (h.1 hchar)
  · exact card_failureClass_of_not_charP_two_of_census hchar (h.2 hchar)

/-- One of the two exceptional forms in the forward main census, with the
coefficient field and algebra structure bundled explicitly as in the existing
census declarations. -/
def MainCensusException (F A : Type u) [Field F] [Ring A] [Algebra F A] : Prop :=
  Nonempty (A ≃ₐ[F] D8 F) ∨
    ∃ (D : Type u) (hD : Field D) (hA : Algebra F D),
      letI := hD
      letI := hA
      IsPurelyInseparableQuadratic F D ∧ Nonempty (A ≃ₐ[F] QD F D)

/-- The direct forward assertion of `thm:main-census` for every bundled
failure.  No normalization of the quadratic coefficient field is assumed. -/
def MainCensusForward (F : Type u) [Field F] : Prop :=
  ∀ x : FailureAlgebra F, MainCensusException F x.carrier

/-- Convert the direct main-census forward assertion to normalized model
indices.  In characteristic two, the existing quadratic normal-form theorem
writes an arbitrary purely inseparable quadratic `D` as `QuadraticAlgebra F c 0`;
`AlgEquiv.mapMatrix` transports the given isomorphism of matrix algebras.
Outside characteristic two, the quadratic branch contradicts the characteristic
lemma for purely inseparable quadratic extensions. -/
theorem censusNormalizationAll_of_mainCensusForward {F : Type u} [Field F]
    (h : MainCensusForward F) : CensusNormalizationAll F := by
  constructor
  · intro hchar x
    letI : CharP F 2 := hchar
    rcases h x with hD8 | ⟨D, hD, hA, hPQ, eQD⟩
    · exact ⟨none, hD8⟩
    · letI : Field D := hD
      letI : Algebra F D := hA
      haveI : Module.Free F D := Module.Free.of_divisionRing F D
      haveI : Algebra.IsQuadraticExtension F D := ⟨hPQ.1⟩
      haveI : IsPurelyInseparable F D := hPQ.2
      obtain ⟨c, hc, ⟨eD⟩⟩ :=
        Counting.exists_algEquiv_quadraticAlgebra_of_isPurelyInseparable (F := F) (D := D)
      refine ⟨some ⟨c, hc⟩, ?_⟩
      obtain ⟨e⟩ := eQD
      exact ⟨e.trans eD.mapMatrix⟩
  · intro hchar x
    rcases h x with hD8 | ⟨D, hD, hA, hPQ, eQD⟩
    · exact hD8
    · letI : Field D := hD
      letI : Algebra F D := hA
      haveI : Module.Free F D := Module.Free.of_divisionRing F D
      haveI : Algebra.IsQuadraticExtension F D := ⟨hPQ.1⟩
      haveI : IsPurelyInseparable F D := hPQ.2
      exact absurd (charP_two_of_isPurelyInseparableQuadratic (F := F) (D := D)) hchar

/-- **Final reduction of `cor:counts`.**  The direct forward main census is the
only missing hypothesis; all non-isomorphism, normalization, quotient, and
cardinality arguments are discharged here. -/
theorem card_failureClass_of_mainCensusForward {F : Type u} [Field F]
    (h : MainCensusForward F) :
    Cardinal.mk (FailureClass F) = 1 + Cardinal.lift.{u + 1} (Counting.NFAll F) :=
  card_failureClass_of_censusAll (censusNormalizationAll_of_mainCensusForward h)

end

end ZpdPaper.CensusCounting
