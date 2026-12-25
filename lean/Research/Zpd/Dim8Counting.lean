import Mathlib
import Research.Zpd.Dim8NonSplit
import Research.Zpd.Dim8Quadratic

/-!
# Counting purely inseparable quadratic extensions via lines in `F / F²`

Combined formalization for Corollaries `cor:counts` and `cor:examples` of
`papers/zpd-dim8-nonsplit.tex`, by member m4 of swarm smy2l73kv.
-/

open scoped LinearAlgebra.Projectivization
open Module

set_option linter.unusedVariables false
set_option linter.style.haveILetI false

universe u v

namespace ZpdPaper
namespace Counting

noncomputable section

/-!
# Counting purely inseparable quadratic extensions via lines in `F / F²`

This file develops the elementary field-theoretic counting underlying
Corollary `cor:counts` and Corollary `cor:examples` of
`papers/zpd-dim8-nonsplit.tex`.

In characteristic two, the subfield `F²` of squares is the image of the
Frobenius endomorphism.  The quotient `F / F²` is a vector space over `F²`,
and purely inseparable quadratic extensions of `F` are classified, up to
`F`-algebra isomorphism, by one-dimensional `F²`-subspaces (lines) of
`F / F²`.  We formalize this bijection and derive the basic vanishing and
nonvanishing statements for the number `N_F` of such extensions.
-/





/-- In characteristic two, the subfield `F²` of squares of `F`
(the image of the Frobenius endomorphism `x ↦ x²`). -/
def sqSubfield (F : Type*) [Field F] [CharP F 2] : Subfield F :=
  (frobenius F 2).fieldRange

lemma mem_sqSubfield {F : Type*} [Field F] [CharP F 2] {x : F} :
    x ∈ sqSubfield F ↔ IsSquare x := by
  rw [sqSubfield, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    rw [frobenius_def, sq]
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    rw [frobenius_def, sq]

/-- `F` becomes an algebra over `F²` via the inclusion `F² → F`. -/
instance sqSubfieldAlgebra (F : Type*) [Field F] [CharP F 2] :
    Algebra (sqSubfield F) F :=
  (sqSubfield F).subtype.toAlgebra

/-- `F²` as an `F²`-submodule of `F`. -/
def sqSubmodule (F : Type*) [Field F] [CharP F 2] : Submodule (sqSubfield F) F where
  carrier := (sqSubfield F : Set F)
  add_mem' := fun {x y} hx hy => (sqSubfield F).add_mem hx hy
  zero_mem' := (sqSubfield F).zero_mem
  smul_mem' := fun c x hx => (sqSubfield F).mul_mem c.2 hx

/-- The `F²`-vector space `F / F²`. -/
abbrev squareQuotient (F : Type*) [Field F] [CharP F 2] : Type _ :=
  F ⧸ sqSubmodule F

/-- The projective space of one-dimensional `F²`-subspaces (lines) of `F / F²`. -/
abbrev lineSpace (F : Type*) [Field F] [CharP F 2] : Type _ :=
  ℙ (sqSubfield F) (squareQuotient F)

/-- The class of `x` in `F / F²`. -/
def coset (F : Type*) [Field F] [CharP F 2] (x : F) : squareQuotient F :=
  Submodule.Quotient.mk x

lemma coset_eq_zero_iff {F : Type*} [Field F] [CharP F 2] {x : F} :
    coset F x = 0 ↔ IsSquare x := by
  rw [coset, Submodule.Quotient.mk_eq_zero]
  exact mem_sqSubfield

lemma coset_ne_zero_iff {F : Type*} [Field F] [CharP F 2] {x : F} :
    coset F x ≠ 0 ↔ ¬ IsSquare x := by
  rw [Ne, coset_eq_zero_iff]

/-- The line in `F / F²` spanned by the class of a nonsquare `c`. -/
def lineOfNonsquare {F : Type*} [Field F] [CharP F 2]
    (c : {c : F // ¬ IsSquare c}) : lineSpace F :=
  Projectivization.mk (sqSubfield F) (coset F c.1) (coset_ne_zero_iff.mpr c.2)

/-- Element of `F²` represented by a square. -/
def sqSubfieldOfSquare {F : Type*} [Field F] [CharP F 2] (a : F) : sqSubfield F :=
  ⟨a ^ 2, mem_sqSubfield.mpr ⟨a, by rw [sq]⟩⟩

lemma sqSubfieldOfSquare_ne_zero {F : Type*} [Field F] [CharP F 2] {a : F} (ha : a ≠ 0) :
    sqSubfieldOfSquare a ≠ 0 := by
  intro h
  have h' : a ^ 2 = 0 := by
    have hval := congrArg (fun z : sqSubfield F => (z : F)) h
    simpa [sqSubfieldOfSquare] using hval
  have h'' : a * a = 0 := by simpa [sq] using h'
  rcases mul_eq_zero.mp h'' with h0 | h0
  · exact ha h0
  · exact ha h0

lemma smul_coset_eq {F : Type*} [Field F] [CharP F 2] (s : sqSubfield F) (x : F) :
    s • coset F x = coset F (s.1 * x) := by
  exact Submodule.Quotient.mk_smul (sqSubmodule F) s x

/-- Two nonsquares `c, d` span the same line in `F / F²` iff
`c = a² + s² d` for some `a, s ∈ F` with `s ≠ 0`. -/
theorem lineOfNonsquare_eq_iff {F : Type*} [Field F] [CharP F 2]
    (c d : {c : F // ¬ IsSquare c}) :
    lineOfNonsquare c = lineOfNonsquare d ↔
      ∃ a s : F, s ≠ 0 ∧ c.1 = a ^ 2 + s ^ 2 * d.1 := by
  classical
  constructor
  · intro h
    rw [lineOfNonsquare, lineOfNonsquare, Projectivization.mk_eq_mk_iff] at h
    obtain ⟨u, hu⟩ := h
    rw [Units.smul_def] at hu
    have hu' : coset F (u.1.1 * d.1) = coset F c.1 := by
      rw [← smul_coset_eq, hu]
    change Submodule.Quotient.mk (u.1.1 * d.1) = Submodule.Quotient.mk c.1 at hu'
    rw [Submodule.Quotient.eq] at hu'
    have hmem : u.1.1 * d.1 - c.1 ∈ sqSubmodule F := hu'
    change u.1.1 * d.1 - c.1 ∈ (sqSubfield F : Set F) at hmem
    obtain ⟨a, ha⟩ := mem_sqSubfield.mp hmem
    obtain ⟨s, hs⟩ := mem_sqSubfield.mp u.1.2
    have hs0 : s ≠ 0 := by
      intro h0
      have hu0 : (u : sqSubfield F) = 0 := by
        apply Subtype.ext
        show u.1.1 = 0
        rw [hs, h0]
        ring
      exact Units.ne_zero u hu0
    refine ⟨a, s, hs0, ?_⟩
    have hu : u.1.1 = s ^ 2 := by rw [hs, sq]
    have h1 : s ^ 2 * d.1 + c.1 = a ^ 2 := by
      have h := ha
      rw [hu, CharTwo.sub_eq_add] at h
      simpa [sq] using h
    rw [CharTwo.add_eq_iff_eq_add] at h1
    rw [h1, CharTwo.add_cancel_left]
  · rintro ⟨a, s, hs, hcd⟩
    set us : sqSubfield F := sqSubfieldOfSquare s
    have hus : us ≠ 0 := sqSubfieldOfSquare_ne_zero hs
    let u : (sqSubfield F)ˣ := Units.mk0 us hus
    rw [lineOfNonsquare, lineOfNonsquare, Projectivization.mk_eq_mk_iff]
    refine ⟨u, ?_⟩
    rw [Units.smul_def]
    change (us : sqSubfield F) • coset F d.1 = coset F c.1
    rw [smul_coset_eq]
    have huval : us.1 = s ^ 2 := rfl
    rw [huval]
    have hcd' : s ^ 2 * d.1 = c.1 - a ^ 2 := by
      rw [hcd]; ring
    rw [hcd']
    have hmem : c.1 - a ^ 2 - c.1 ∈ sqSubfield F := by
      have heq : c.1 - a ^ 2 - c.1 = -(a ^ 2) := by ring
      rw [heq]
      exact (sqSubfield F).neg_mem (mem_sqSubfield.mpr ⟨a, by rw [sq]⟩)
    exact (Submodule.Quotient.eq (sqSubmodule F)).mpr hmem

/-- The setoid on nonsquares identifying elements that differ by a nonzero square. -/
def sameSquareClassSetoid (F : Type*) [Field F] [CharP F 2] :
    Setoid {c : F // ¬ IsSquare c} where
  r c d := ∃ a s : F, s ≠ 0 ∧ c.1 = a ^ 2 + s ^ 2 * d.1
  iseqv := by
    constructor
    · intro c
      refine ⟨0, 1, one_ne_zero, ?_⟩
      ring
    · intro c d hcd
      obtain ⟨a, s, hs, h⟩ := hcd
      refine ⟨a * s⁻¹, s⁻¹, inv_ne_zero hs, ?_⟩
      have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
      rw [h]
      field_simp [hs]
      ring_nf
      rw [hchar]
      ring
    · intro c d e hcd hde
      obtain ⟨a, s, hs, h1⟩ := hcd
      obtain ⟨b, t, ht, h2⟩ := hde
      refine ⟨a + s * b, s * t, mul_ne_zero hs ht, ?_⟩
      have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
      rw [h1, h2]
      ring_nf
      rw [hchar]
      ring

/-- The type of isomorphism classes of purely inseparable quadratic extensions of `F`,
represented by the quadratic algebras `F[X]/(X² - c)` with `c` a nonsquare. -/
abbrev PIExtIso (F : Type*) [Field F] [CharP F 2] : Type _ :=
  Quotient (sameSquareClassSetoid F)

/-- The map from isomorphism classes of purely inseparable quadratic extensions
to lines in `F / F²`, sending the class of `c` to the line spanned by `c + F²`. -/
def piExtIsoToLines (F : Type*) [Field F] [CharP F 2] :
    PIExtIso F → lineSpace F :=
  Quotient.lift lineOfNonsquare (by
    intro c d h
    exact (lineOfNonsquare_eq_iff c d).mpr h)

lemma piExtIsoToLines_mk (F : Type*) [Field F] [CharP F 2]
    (c : {c : F // ¬ IsSquare c}) :
    piExtIsoToLines F (Quotient.mk (sameSquareClassSetoid F) c) = lineOfNonsquare c := rfl

/-- Bijection between isomorphism classes of purely inseparable quadratic extensions
and lines in `F / F²`. -/
def piExtIsoEquivLines (F : Type*) [Field F] [CharP F 2] :
    PIExtIso F ≃ lineSpace F := by
  classical
  refine Equiv.ofBijective (piExtIsoToLines F) ⟨?_, ?_⟩
  · -- injectivity
    intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | h c =>
      induction q₂ using Quotient.inductionOn with
      | h d =>
        apply Quotient.sound
        have h' : lineOfNonsquare c = lineOfNonsquare d := h
        exact (lineOfNonsquare_eq_iff c d).mp h'
  · -- surjectivity
    intro L
    let v : squareQuotient F := L.rep
    have hv : v ≠ 0 := L.rep_ne_zero
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (sqSubmodule F) v
    have hxns : ¬ IsSquare x := by
      intro hs
      apply hv
      rw [← hx, Submodule.Quotient.mk_eq_zero]
      exact mem_sqSubfield.mpr hs
    refine ⟨Quotient.mk (sameSquareClassSetoid F) ⟨x, hxns⟩, ?_⟩
    change lineOfNonsquare ⟨x, hxns⟩ = L
    rw [lineOfNonsquare]
    have hv' : coset F x = L.rep := hx
    -- replace `L` by `mk L.rep`
    conv_rhs => rw [← Projectivization.mk_rep L]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    simp [hv']



/-!
# Classification of purely inseparable quadratic extensions

We prove that every purely inseparable quadratic field extension `D/F` is
`F`-isomorphic to `QuadraticAlgebra F c 0 = F[X]/(X² - c)` for some nonsquare
`c ∈ F`, and that two such quadratic algebras are isomorphic exactly when
their parameters represent the same line in `F/F²`.  Together with
`Core.lean`, this identifies the isomorphism classes of purely inseparable
quadratic extensions of `F` with the projective space `ℙ F² (F/F²)`.
-/





/-- In `QuadraticAlgebra F c 0`, the square of the generator `ω` is `c`. -/
lemma qa_omega_sq {F : Type*} [Field F] (c : F) :
    (QuadraticAlgebra.omega : QuadraticAlgebra F c 0) ^ 2 =
      algebraMap F (QuadraticAlgebra F c 0) c := by
  rw [QuadraticAlgebra.omega_pow_two_eq_add]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Every element of `QuadraticAlgebra F c 0` is `r + s ω`. -/
lemma qa_exists_coords {F : Type*} [Field F] (c : F)
    (z : QuadraticAlgebra F c 0) :
    ∃ r s : F, z = algebraMap F (QuadraticAlgebra F c 0) r +
      algebraMap F (QuadraticAlgebra F c 0) s * QuadraticAlgebra.omega := by
  refine ⟨z.re, z.im, ?_⟩
  have h := (QuadraticAlgebra.re_smul_add_im_smul z).symm
  simpa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using h

/-- The square of `r + s ω` in `QuadraticAlgebra F c 0` in characteristic two. -/
lemma qa_add_sq {F : Type*} [Field F] [CharP F 2] (c : F) (r s : F) :
    (algebraMap F (QuadraticAlgebra F c 0) r +
        algebraMap F (QuadraticAlgebra F c 0) s * QuadraticAlgebra.omega) ^ 2 =
      algebraMap F (QuadraticAlgebra F c 0) (r ^ 2 + s ^ 2 * c) := by
  rw [pow_two]
  ext
  · simp [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im]
    ring
  · simp [pow_two, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im]
    rw [mul_comm s r]
    exact CharTwo.add_self_eq_zero (r * s)

/-- `QuadraticAlgebra F c 0` is a purely inseparable quadratic extension of `F`
when `c` is not a square in characteristic two. -/
lemma qa_isPurelyInseparable {F : Type*} [Field F] [CharP F 2]
    (c : F) (hc : ¬ IsSquare c) :
    IsPurelyInseparable F (QuadraticAlgebra F c 0) := by
  haveI : Fact (¬ IsSquare c) := ⟨hc⟩
  have hαsq : (QuadraticAlgebra.omega : QuadraticAlgebra F c 0) ^ 2 =
      algebraMap F (QuadraticAlgebra F c 0) c +
        algebraMap F (QuadraticAlgebra F c 0) 0 * QuadraticAlgebra.omega := by
    rw [map_zero, zero_mul, add_zero]
    exact qa_omega_sq c
  exact Zpd.isPurelyInseparable_of_charP_two_of_b_eq_zero (F := F)
    (L := QuadraticAlgebra F c 0) (α := QuadraticAlgebra.omega) (a := c) (b := 0)
    hαsq (qa_exists_coords c) inferInstance rfl

/-- `QuadraticAlgebra F c 0` is a field when `c` is not a square. -/
@[instance_reducible]
def qa_field {F : Type*} [Field F] (c : F) (hc : ¬ IsSquare c) :
    Field (QuadraticAlgebra F c 0) := by
  haveI : Fact (¬ IsSquare c) := ⟨hc⟩
  infer_instance

/-- `QuadraticAlgebra F c 0` has `F`-dimension two. -/
lemma qa_finrank {F : Type*} [Field F] (c : F) :
    Module.finrank F (QuadraticAlgebra F c 0) = 2 :=
  QuadraticAlgebra.finrank_eq_two c 0

/-- **Classification of purely inseparable quadratic extensions.**
Every purely inseparable quadratic field extension of `F` is isomorphic to
`QuadraticAlgebra F c 0` for some nonsquare `c : F`. -/
theorem exists_algEquiv_quadraticAlgebra_of_isPurelyInseparable
    {F D : Type*} [Field F] [Field D] [Algebra F D]
    [Algebra.IsQuadraticExtension F D] [IsPurelyInseparable F D] :
    ∃ (c : F), ¬ IsSquare c ∧ Nonempty (D ≃ₐ[F] QuadraticAlgebra F c 0) := by
  classical
  have hns : ¬ Algebra.IsSeparable F D :=
    Zpd.not_isSeparable_of_isPurelyInseparable (F := F) (L := D)
  obtain ⟨α, a, b, hαsq, hspan, hαnot⟩ := Zpd.exists_generator (F := F) (L := D)
  have h2 : CharP F 2 := by
    rcases Zpd.quadratic_dichotomy (F := F) (L := D) with hsep | h
    · exact absurd hsep hns
    · exact h.1
  have hb : b = 0 := by
    by_contra hb
    exact hns (Zpd.sep_of_charP_two_of_b_ne_zero hαsq hspan h2 hb)
  have ha : ¬ IsSquare a :=
    Zpd.not_isSquare_a_of_charP_two_of_b_eq_zero hαsq hαnot h2 hb
  -- build the isomorphism `QuadraticAlgebra F a 0 →ₐ[F] D`
  have hα2 : α ^ 2 = algebraMap F D a := by
    rw [hαsq, hb, map_zero, zero_mul, add_zero]
  have hαrel : α * α = a • (1 : D) + (0 : F) • α := by
    rw [zero_smul, add_zero, ← sq, hα2, Algebra.algebraMap_eq_smul_one]
  let φ : QuadraticAlgebra F a 0 →ₐ[F] D := QuadraticAlgebra.lift ⟨α, hαrel⟩
  have hinj : Function.Injective φ := by
    rw [QuadraticAlgebra.lift_injective_iff]
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hst' : algebraMap F D s + algebraMap F D t * α = 0 := by
      simpa [Algebra.smul_def] using hst
    have ht : t = 0 := by
      by_contra htne
      have htD : algebraMap F D t ≠ 0 := by
        intro h0
        exact htne (FaithfulSMul.algebraMap_injective F D (by simpa using h0))
      have hαeq : α = algebraMap F D (-(t⁻¹ * s)) := by
        have h1 : algebraMap F D t * α = -algebraMap F D s := by linear_combination hst'
        calc α = (algebraMap F D t)⁻¹ * (algebraMap F D t * α) := by
              rw [← mul_assoc, inv_mul_cancel₀ htD, one_mul]
          _ = (algebraMap F D t)⁻¹ * (-algebraMap F D s) := by rw [h1]
          _ = algebraMap F D (-(t⁻¹ * s)) := by
              rw [map_neg, map_mul, map_inv₀]
              ring
      exact hαnot ⟨_, hαeq.symm⟩
    refine ⟨?_, ht⟩
    have hs0 : algebraMap F D s = 0 := by
      rw [ht] at hst'
      simpa using hst'
    exact FaithfulSMul.algebraMap_injective F D (by simpa using hs0)
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨r, s, hx⟩ := hspan x
    refine ⟨QuadraticAlgebra.mk r s, ?_⟩
    rw [hx]
    simp [φ, Algebra.smul_def]
  have e : QuadraticAlgebra F a 0 ≃ₐ[F] D := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact ⟨a, ha, ⟨e.symm⟩⟩

/-- Two quadratic algebras `QuadraticAlgebra F c 0` and `QuadraticAlgebra F d 0`
are isomorphic over `F` iff `c = a² + s² d` for some `a` and some nonzero `s`. -/
theorem qa_algEquiv_iff {F : Type*} [Field F] [CharP F 2]
    (c d : F) (hc : ¬ IsSquare c) (hd : ¬ IsSquare d) :
    Nonempty (QuadraticAlgebra F c 0 ≃ₐ[F] QuadraticAlgebra F d 0) ↔
      ∃ a s : F, s ≠ 0 ∧ c = a ^ 2 + s ^ 2 * d := by
  classical
  haveI hcf : Fact (¬ IsSquare c) := ⟨hc⟩
  haveI hdf : Fact (¬ IsSquare d) := ⟨hd⟩
  constructor
  · rintro ⟨e⟩
    let x : QuadraticAlgebra F d 0 := e QuadraticAlgebra.omega
    set r : F := x.re
    set s : F := x.im
    have hx : x = algebraMap F (QuadraticAlgebra F d 0) r +
        algebraMap F (QuadraticAlgebra F d 0) s * QuadraticAlgebra.omega := by
      have h := (QuadraticAlgebra.re_smul_add_im_smul x).symm
      simpa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using h
    have hx2 := congrArg (fun z => z ^ 2) hx
    -- `x² = e(ω²) = algebraMap c`
    have hxc : x ^ 2 = algebraMap F (QuadraticAlgebra F d 0) c := by
      change (e QuadraticAlgebra.omega) ^ 2 = algebraMap F (QuadraticAlgebra F d 0) c
      rw [← map_pow, qa_omega_sq c, e.commutes]
    rw [qa_add_sq d r s] at hx2
    have hceq : c = r ^ 2 + s ^ 2 * d := by
      have h' : algebraMap F (QuadraticAlgebra F d 0) c =
          algebraMap F (QuadraticAlgebra F d 0) (r ^ 2 + s ^ 2 * d) := by
        rw [← hxc, hx2]
      exact FaithfulSMul.algebraMap_injective F (QuadraticAlgebra F d 0) h'
    have hs : s ≠ 0 := by
      intro hs0
      apply hc
      refine ⟨r, ?_⟩
      rw [hceq, hs0]
      ring
    exact ⟨r, s, hs, hceq⟩
  · rintro ⟨a, s, hs, hcd⟩
    -- define the map `ω_c ↦ a + s ω_d`
    let y : QuadraticAlgebra F d 0 := algebraMap F (QuadraticAlgebra F d 0) a +
      algebraMap F (QuadraticAlgebra F d 0) s * QuadraticAlgebra.omega
    have hy2 : y ^ 2 = algebraMap F (QuadraticAlgebra F d 0) c := by
      rw [qa_add_sq d a s, hcd]
    have hyrel : y * y = c • (1 : QuadraticAlgebra F d 0) + (0 : F) • y := by
      rw [zero_smul, add_zero, ← sq, hy2, Algebra.algebraMap_eq_smul_one]
    let φ : QuadraticAlgebra F c 0 →ₐ[F] QuadraticAlgebra F d 0 :=
      QuadraticAlgebra.lift ⟨y, hyrel⟩
    have hinj : Function.Injective φ := RingHom.injective φ.toRingHom
    have hfin : Module.finrank F (QuadraticAlgebra F c 0) =
        Module.finrank F (QuadraticAlgebra F d 0) := by
      rw [qa_finrank c, qa_finrank d]
    have hsurj : Function.Surjective φ := by
      have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := φ.toLinearMap) hfin).mp hinj
      simpa using h
    exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩


/-
Draft count theorems, to be merged after Core.lean and Classify.lean.
-/





/-! ## Nonexistence in characteristic different from two and over perfect fields -/

/-- A purely inseparable quadratic field extension can only exist in
characteristic two. -/
theorem charP_two_of_isPurelyInseparable_quadratic
    {F D : Type*} [Field F] [Field D] [Algebra F D]
    [Algebra.IsQuadraticExtension F D] [IsPurelyInseparable F D] :
    CharP F 2 := by
  rcases Zpd.quadratic_dichotomy (F := F) (L := D) with hsep | h
  · exact absurd hsep (Zpd.not_isSeparable_of_isPurelyInseparable (F := F) (L := D))
  · exact h.1

/-- In characteristic different from two there is no purely inseparable
quadratic field extension. -/
theorem not_isPurelyInseparable_of_isQuadratic_of_not_charP_two
    {F D : Type*} [Field F] [Field D] [Algebra F D]
    [Algebra.IsQuadraticExtension F D] (h2 : ¬ CharP F 2) :
    ¬ IsPurelyInseparable F D := by
  intro hp
  haveI : IsPurelyInseparable F D := hp
  exact h2 (charP_two_of_isPurelyInseparable_quadratic (F := F) (D := D))

/-- Over a perfect field there is no purely inseparable quadratic field extension. -/
theorem not_isPurelyInseparable_quadratic_of_perfectField
    {F D : Type*} [Field F] [Field D] [Algebra F D]
    [Algebra.IsQuadraticExtension F D] [PerfectField F] :
    ¬ IsPurelyInseparable F D := by
  intro hp
  haveI : IsPurelyInseparable F D := hp
  haveI halg : Algebra.IsAlgebraic F D := IsPurelyInseparable.isAlgebraic (F := F) (E := D)
  have hsep : Algebra.IsSeparable F D := inferInstance
  have hbij : Function.Bijective (algebraMap F D) :=
    IsPurelyInseparable.bijective_algebraMap_of_isSeparable F D
  have hlin : Function.Bijective (Algebra.linearMap F D) := by
    constructor
    · intro x y hxy
      exact hbij.1 hxy
    · intro y
      obtain ⟨x, hx⟩ := hbij.2 y
      exact ⟨x, hx⟩
  let e : F ≃ₗ[F] D := LinearEquiv.ofBijective (Algebra.linearMap F D) hlin
  have hrank : Module.finrank F D = 1 := by
    calc Module.finrank F D = Module.finrank F F := e.finrank_eq.symm
      _ = 1 := Module.finrank_self F
  have h2 := Algebra.IsQuadraticExtension.finrank_eq_two F D
  rw [hrank] at h2
  exact (by norm_num : (1 : ℕ) ≠ 2) h2

/-! ## The number `N_F` and its identification with lines -/

/-- `N_F`, the number of purely inseparable quadratic field extensions of `F`
in characteristic two, as a cardinal.  It is represented by isomorphism classes
of the quadratic algebras `F[X]/(X² - c)` for nonsquare `c ∈ F`. -/
def NF (F : Type u) [Field F] [CharP F 2] : Cardinal.{u} :=
  Cardinal.mk (PIExtIso F)

/-- `N_F` equals the number of lines in `F / F²`. -/
theorem NF_eq_card_lines (F : Type u) [Field F] [CharP F 2] :
    NF F = Cardinal.mk (lineSpace F) := by
  exact Cardinal.mk_congr (piExtIsoEquivLines F)

/-- `N_F = 0` iff every element of `F` is a square, i.e. `F = F²`. -/
theorem NF_eq_zero_iff (F : Type u) [Field F] [CharP F 2] :
    NF F = 0 ↔ sqSubfield F = ⊤ := by
  classical
  rw [NF, Cardinal.mk_eq_zero_iff]
  constructor
  · intro hempty
    by_contra hne
    have hnot : ∃ x : F, x ∉ sqSubfield F := by
      by_contra h
      push Not at h
      exact hne (Subfield.ext fun x => ⟨fun _ => trivial, fun _ => h x⟩)
    obtain ⟨x, hx⟩ := hnot
    have hxns : ¬ IsSquare x := fun hs => hx (mem_sqSubfield.mpr hs)
    exact isEmptyElim (Quotient.mk (sameSquareClassSetoid F) ⟨x, hxns⟩ : PIExtIso F)
  · intro htop
    constructor
    intro q
    induction q using Quotient.inductionOn with
    | h c =>
      apply c.2
      have hc : c.1 ∈ sqSubfield F := by rw [htop]; trivial
      exact mem_sqSubfield.mp hc

/-- `N_F ≠ 0` iff `F ≠ F²` in characteristic two. -/
theorem NF_ne_zero_iff (F : Type u) [Field F] [CharP F 2] :
    NF F ≠ 0 ↔ sqSubfield F ≠ ⊤ := by
  rw [Ne, NF_eq_zero_iff]

/-- In characteristic two, `N_F ≥ 1` exactly when `F` is not square closed. -/
theorem NF_pos_iff_notSquareClosed (F : Type u) [Field F] [CharP F 2] :
    NF F ≠ 0 ↔ NotSquareClosed F := by
  rw [NF_ne_zero_iff]
  constructor
  · intro hne
    by_contra hns
    apply hne
    apply Subfield.ext
    intro x
    constructor
    · intro _; trivial
    · intro _
      rw [mem_sqSubfield, isSquare_iff_exists_sq]
      by_contra hx
      apply hns
      refine ⟨x, fun a ha => hx ⟨a, ha.symm⟩⟩
  · rintro ⟨c, hc⟩ htop
    have hmem : c ∈ sqSubfield F := by rw [htop]; trivial
    obtain ⟨a, ha⟩ := mem_sqSubfield.mp hmem
    exact hc a (by rw [sq]; exact ha.symm)

/-- Over a perfect field, `N_F = 0`. -/
theorem NF_eq_zero_of_perfectField (F : Type u) [Field F] [CharP F 2]
    [PerfectField F] : NF F = 0 := by
  apply (NF_eq_zero_iff F).mpr
  haveI : PerfectRing F 2 := PerfectField.toPerfectRing (K := F) 2
  apply Subfield.ext
  intro x
  constructor
  · intro _; trivial
  · intro _
    rw [mem_sqSubfield, isSquare_iff_exists_sq]
    obtain ⟨a, ha⟩ := (PerfectRing.bijective_frobenius (R := F) (p := 2)).2 x
    exact ⟨a, ha.symm⟩

/-- Finite fields have `N_F = 0`. -/
theorem NF_eq_zero_of_finite (F : Type u) [Field F] [CharP F 2] [Finite F] :
    NF F = 0 :=
  NF_eq_zero_of_perfectField F

/-- Algebraically closed fields have `N_F = 0`. -/
theorem NF_eq_zero_of_isAlgClosed (F : Type u) [Field F] [CharP F 2] [IsAlgClosed F] :
    NF F = 0 :=
  NF_eq_zero_of_perfectField F

/-- There is no purely inseparable quadratic extension of `ℚ` (which is perfect). -/
theorem no_PIExt_rat (D : Type*) [Field D] [Algebra ℚ D]
    [Algebra.IsQuadraticExtension ℚ D] :
    ¬ IsPurelyInseparable ℚ D :=
  not_isPurelyInseparable_quadratic_of_perfectField (F := ℚ) (D := D)

/-- There is no purely inseparable quadratic extension of `ℝ` (which is perfect). -/
theorem no_PIExt_real (D : Type*) [Field D] [Algebra ℝ D]
    [Algebra.IsQuadraticExtension ℝ D] :
    ¬ IsPurelyInseparable ℝ D :=
  not_isPurelyInseparable_quadratic_of_perfectField (F := ℝ) (D := D)

/-! ## Dimensions over the square subfield -/

/-- `F²` is the `F²`-span of `1`, hence has `F²`-dimension one. -/
lemma finrank_sqSubmodule (F : Type*) [Field F] [CharP F 2] :
    Module.finrank (sqSubfield F) (sqSubmodule F) = 1 := by
  have hspan : sqSubmodule F = (sqSubfield F) ∙ (1 : F) := by
    ext x
    constructor
    · intro hx
      rw [Submodule.mem_span_singleton]
      refine ⟨⟨x, hx⟩, ?_⟩
      change (⟨x, hx⟩ : sqSubfield F).1 * 1 = x
      rw [mul_one]
    · intro hx
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      change c.1 * 1 ∈ (sqSubfield F : Set F)
      rw [mul_one]
      exact c.2
  rw [hspan]
  exact finrank_span_singleton (K := sqSubfield F) (V := F) (v := (1 : F)) one_ne_zero

/-- The `F²`-dimension of `F / F²` is one less than that of `F`. -/
lemma finrank_squareQuotient_add_one (F : Type*) [Field F] [CharP F 2]
    [Module.Finite (sqSubfield F) F] :
    Module.finrank (sqSubfield F) (squareQuotient F) + 1 =
      Module.finrank (sqSubfield F) F := by
  have h := Submodule.finrank_quotient_add_finrank (sqSubmodule F)
  rw [finrank_sqSubmodule] at h
  exact h

/-- The projective space of a one-dimensional vector space is a subsingleton. -/
lemma subsingleton_projectivization_of_finrank_eq_one
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h : Module.finrank K V = 1) :
    Subsingleton (ℙ K V) := by
  refine ⟨fun a b => ?_⟩
  have ha : Module.finrank K ↥((Projectivization.equivSubmodule K V) a).1 = 1 :=
    ((Projectivization.equivSubmodule K V) a).2
  have hb : Module.finrank K ↥((Projectivization.equivSubmodule K V) b).1 = 1 :=
    ((Projectivization.equivSubmodule K V) b).2
  have htop1 : ((Projectivization.equivSubmodule K V) a).1 = ⊤ := by
    by_contra hne
    have hlt := Submodule.finrank_lt (K := K) (V := V) hne
    rw [ha, h] at hlt
    exact lt_irrefl 1 hlt
  have htop2 : ((Projectivization.equivSubmodule K V) b).1 = ⊤ := by
    by_contra hne
    have hlt := Submodule.finrank_lt (K := K) (V := V) hne
    rw [hb, h] at hlt
    exact lt_irrefl 1 hlt
  have heq : (Projectivization.equivSubmodule K V) a =
      (Projectivization.equivSubmodule K V) b := by
    apply Subtype.ext
    rw [htop1, htop2]
  exact (Projectivization.equivSubmodule K V).injective heq

/-- If `F / F²` has dimension one (i.e. `[F : F²] = 2`), then `N_F = 1`. -/
theorem NF_eq_one_of_finrank_eq_two (F : Type u) [Field F] [CharP F 2]
    (h : Module.finrank (sqSubfield F) F = 2) :
    NF F = 1 := by
  haveI : Module.Finite (sqSubfield F) F :=
    FiniteDimensional.of_finrank_eq_succ (K := sqSubfield F) (V := F) (n := 1) (by rw [h])
  have hquot : Module.finrank (sqSubfield F) (squareQuotient F) = 1 := by
    have hq := finrank_squareQuotient_add_one F
    rw [h] at hq
    exact Nat.succ.inj hq
  haveI : Subsingleton (lineSpace F) :=
    subsingleton_projectivization_of_finrank_eq_one hquot
  haveI : Nontrivial (squareQuotient F) :=
    Module.nontrivial_of_finrank_pos (by rw [hquot]; norm_num)
  haveI : Nonempty (lineSpace F) := inferInstance
  rw [NF_eq_card_lines F]
  exact Cardinal.mk_eq_one (lineSpace F)

/-- Cardinality of projective space over an infinite field in dimension at least two. -/
theorem cardinal_mk_projectivization_eq_of_infinite
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hV : 2 ≤ Module.finrank K V) [Infinite K] :
    Cardinal.mk (ℙ K V) = Cardinal.mk K := by
  classical
  -- upper bound: `ℙ K V` injects into `V` via `rep`
  have hrep : Function.Injective (Projectivization.rep (K := K) (V := V)) := by
    intro a b hab
    rw [← Projectivization.mk_rep a, ← Projectivization.mk_rep b]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    simp only [one_smul]
    exact hab.symm
  -- lower bound: an injection `K → ℙ K V` from a two-element linearly independent family
  let n := Module.finrank K V
  let b : Module.Basis (Fin n) K V := Module.finBasis K V
  have hn : 2 ≤ n := hV
  have h0 : 0 < n := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hn
  have h1 : 1 < n := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hn
  let u : V := b ⟨0, h0⟩
  let v : V := b ⟨1, h1⟩
  have hli : LinearIndependent K ![u, v] := by
    have hb := b.linearIndependent
    have hcast := hb.comp (Fin.castLE hn) (Fin.castLE_injective hn)
    convert hcast using 1
    ext i
    fin_cases i <;> rfl
  have hne : ∀ t : K, u + t • v ≠ 0 := by
    intro t hzero
    have hz : (1 : K) • u + t • v = 0 := by simpa using hzero
    have h := (LinearIndependent.pair_iff.mp hli) 1 t hz
    exact one_ne_zero h.1
  let f : K → ℙ K V := fun t => Projectivization.mk K (u + t • v) (hne t)
  have hmap_inj : Function.Injective f := by
    intro a c hac
    change Projectivization.mk K (u + a • v) (hne a) =
      Projectivization.mk K (u + c • v) (hne c) at hac
    rw [Projectivization.mk_eq_mk_iff] at hac
    obtain ⟨t, ht⟩ := hac
    rw [Units.smul_def] at ht
    have hlin : ((t : K) - 1) • u + ((t : K) * c - a) • v = 0 := by
      have h' : (t : K) • u + ((t : K) * c) • v = (1 : K) • u + a • v := by
        simpa [smul_add, smul_smul] using ht
      calc ((t : K) - 1) • u + ((t : K) * c - a) • v
          = ((t : K) • u + ((t : K) * c) • v) - ((1 : K) • u + a • v) := by
            rw [sub_smul, sub_smul, one_smul]
            abel
        _ = 0 := by rw [h', sub_self]
    have hc := (LinearIndependent.pair_iff.mp hli) ((t : K) - 1) ((t : K) * c - a) hlin
    have ht1 : (t : K) = 1 := sub_eq_zero.mp hc.1
    have h2 : (t : K) * c = a := sub_eq_zero.mp hc.2
    rw [ht1, one_mul] at h2
    exact h2.symm
  have hlower : Cardinal.mk K ≤ Cardinal.mk (ℙ K V) :=
    Cardinal.mk_le_of_injective hmap_inj
  -- upper bound via cardinality of V
  have hVcard : Cardinal.mk V = Cardinal.mk K := by
    have e : V ≃ₗ[K] (Fin n → K) := b.equivFun
    have h1' : Cardinal.mk V = Cardinal.mk (Fin n → K) := e.toEquiv.cardinal_eq
    rw [h1', Cardinal.mk_pi]
    have hκ : Cardinal.aleph0 ≤ Cardinal.mk K := Cardinal.aleph0_le_mk K
    have hprod : Cardinal.prod (fun _ : Fin n => Cardinal.mk K) = Cardinal.mk K := by
      rw [Cardinal.prod_const (Fin n) (Cardinal.mk K)]
      rw [Cardinal.lift_uzero (Cardinal.mk K), Cardinal.lift_mk_fin n]
      have hpos : (1 : Cardinal) ≤ (n : Cardinal) := by
        exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2) hn)
      have hfin : (n : Cardinal) < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
      exact Cardinal.pow_eq hκ hpos hfin
    exact hprod
  have hupper : Cardinal.mk (ℙ K V) ≤ Cardinal.mk V :=
    Cardinal.mk_le_of_injective hrep
  exact le_antisymm (hupper.trans_eq hVcard) hlower

/-- If `[F : F²] ≥ 3` and `F²` is infinite, then `N_F = |F²|`. -/
theorem NF_eq_card_sqSubfield_of_three_le_finrank (F : Type u) [Field F] [CharP F 2]
    [Infinite (sqSubfield F)]
    (h : 3 ≤ Module.finrank (sqSubfield F) F) :
    NF F = Cardinal.mk (sqSubfield F) := by
  haveI : Module.Finite (sqSubfield F) F :=
    FiniteDimensional.of_finrank_pos (K := sqSubfield F) (V := F)
      (lt_of_lt_of_le (by norm_num) h)
  have hquot : 2 ≤ Module.finrank (sqSubfield F) (squareQuotient F) := by
    have hq := finrank_squareQuotient_add_one F
    rw [hq.symm] at h
    exact Nat.succ_le_succ_iff.mp h
  rw [NF_eq_card_lines F]
  exact cardinal_mk_projectivization_eq_of_infinite hquot







/-! ## The field `F₂(t) = RatFunc (ZMod 2)` and its square subfield -/

/-- In `ZMod 2`, every element is a square. -/
lemma zmod2_sq (a : ZMod 2) : a ^ 2 = a := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ZMod.pow_card (p := 2) a

/-- The `F₂(t)`-element `X` is not a square in `RatFunc (ZMod 2)`. -/
lemma ratFunc_X_not_square :
    ¬ IsSquare (RatFunc.X : RatFunc (ZMod 2)) := by
  intro hsq
  rw [isSquare_iff_exists_sq] at hsq
  obtain ⟨z, hz⟩ := hsq
  let α := algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
  let P := z.num
  let Q := z.denom
  have hQ : Q ≠ 0 := RatFunc.denom_ne_zero z
  have hαQ : α Q ≠ 0 := by
    intro h0
    exact hQ (RatFunc.algebraMap_injective (ZMod 2) (by simpa [α] using h0))
  have hz_eq : z = α P / α Q := (RatFunc.num_div_denom z).symm
  -- compare with polynomials: `X * Q ^ 2 = P ^ 2`
  have hpoly : Polynomial.X * Q ^ 2 = P ^ 2 := by
    apply RatFunc.algebraMap_injective (ZMod 2)
    change α (Polynomial.X * Q ^ 2) = α (P ^ 2)
    rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
    have hz2 : RatFunc.X = (α P / α Q) ^ 2 := by rw [← hz_eq]; exact hz
    rw [hz2]
    field_simp [hαQ]
  have hQ2 : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ
  -- degree contradiction
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_X_mul hQ2, Polynomial.natDegree_pow,
    Polynomial.natDegree_pow] at hdeg
  have hodd : Odd (2 * Q.natDegree + 1) := by
    refine ⟨Q.natDegree, ?_⟩
    ring
  have heven : Even (2 * P.natDegree) :=
    ⟨P.natDegree, by ring⟩
  rw [← hdeg] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- The `F²`-span of `{1, X}` in `RatFunc (ZMod 2)` is all of `RatFunc (ZMod 2)`:
every rational function is `a + b X` with `a, b` squares. -/
lemma ratFunc_eq_sq_add_X_mul_sq (z : RatFunc (ZMod 2)) :
    ∃ a b : sqSubfield (RatFunc (ZMod 2)),
      z = a.1 + b.1 * RatFunc.X := by
  classical
  let F := RatFunc (ZMod 2)
  let K := sqSubfield F
  let α : Polynomial (ZMod 2) →+* F := algebraMap (Polynomial (ZMod 2)) F
  -- auxiliary predicate: membership in `K + K X`
  let InSpan : F → Prop := fun w => ∃ a b : K, w = a.1 + b.1 * RatFunc.X
  have hIn_add : ∀ w₁ w₂ : F, InSpan w₁ → InSpan w₂ → InSpan (w₁ + w₂) := by
    rintro w₁ w₂ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    simp only [Subfield.coe_add]
    ring
  have hIn_mul_X : ∀ w : F, InSpan w → InSpan (w * RatFunc.X) := by
    rintro w ⟨a, b, rfl⟩
    let c : K := ⟨RatFunc.X ^ 2, mem_sqSubfield.mpr ⟨RatFunc.X, by rw [sq]⟩⟩
    refine ⟨b * c, a, ?_⟩
    have hc : c.1 = RatFunc.X ^ 2 := rfl
    rw [Subfield.coe_mul, hc]
    ring
  have hpoly : ∀ P : Polynomial (ZMod 2), InSpan (α P) := by
    intro P
    induction P using Polynomial.induction_on with
    | C a =>
        have hsq : (α (Polynomial.C a)) ^ 2 = α (Polynomial.C a) := by
          rw [← map_pow, ← Polynomial.C_pow, zmod2_sq a]
        have hmem : α (Polynomial.C a) ∈ sqSubfield F := by
          rw [mem_sqSubfield, isSquare_iff_exists_sq]
          exact ⟨α (Polynomial.C a), hsq.symm⟩
        let c : K := ⟨α (Polynomial.C a), hmem⟩
        refine ⟨c, 0, ?_⟩
        rw [ZeroMemClass.coe_zero, zero_mul, add_zero]
    | add p q hp hq =>
        have h := hIn_add (α p) (α q) hp hq
        simpa only [map_add] using h
    | monomial n a ih =>
        have hpow : α (Polynomial.C a * Polynomial.X ^ (n + 1)) =
            α (Polynomial.C a * Polynomial.X ^ n) * RatFunc.X := by
          rw [pow_succ, ← mul_assoc, map_mul, map_mul, RatFunc.algebraMap_X]
        rw [hpow]
        exact hIn_mul_X _ ih
  -- write `z = P / Q = α (P * Q) / (α Q)^2`
  let P := z.num
  let Q := z.denom
  have hQ : Q ≠ 0 := RatFunc.denom_ne_zero z
  have hαQ : α Q ≠ 0 := by
    intro h0
    exact hQ (RatFunc.algebraMap_injective (ZMod 2) (by simpa [α] using h0))
  have hz : z = α (P * Q) / (α Q) ^ 2 := by
    have hnum : α P / α Q = z := RatFunc.num_div_denom z
    rw [← hnum, map_mul]
    field_simp [hαQ]
  obtain ⟨A, B, hAB⟩ := hpoly (P * Q)
  -- the scalar `cQ = (α Q)² ∈ K`
  let cQ : K := ⟨(α Q) ^ 2, mem_sqSubfield.mpr ⟨α Q, by rw [sq]⟩⟩
  have hcQval : cQ.1 = (α Q) ^ 2 := rfl
  have hcQne : cQ ≠ 0 := by
    intro h0
    have hval : (α Q) ^ 2 = 0 := by
      rw [← hcQval, h0]
      rfl
    exact pow_ne_zero 2 hαQ hval
  refine ⟨A * cQ⁻¹, B * cQ⁻¹, ?_⟩
  rw [hz, hAB, Subfield.coe_mul, Subfield.coe_mul, Subfield.coe_inv, hcQval]
  field_simp [pow_ne_zero 2 hαQ]

/-- `1` and `X` are linearly independent over the square subfield of
`RatFunc (ZMod 2)`. -/
lemma ratFunc_X_linearIndependent :
    LinearIndependent (sqSubfield (RatFunc (ZMod 2)))
      ![(1 : RatFunc (ZMod 2)), RatFunc.X] := by
  classical
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hval : a.1 + b.1 * RatFunc.X = 0 := by
    have ha1 : a • (1 : RatFunc (ZMod 2)) = a.1 := by
      change a.1 * 1 = a.1
      rw [mul_one]
    have hbX : b • RatFunc.X = b.1 * RatFunc.X := by
      change b.1 * RatFunc.X = b.1 * RatFunc.X
      rfl
    rw [ha1, hbX] at hab
    exact hab
  have hb : b = 0 := by
    by_contra hbne
    have hbval : b.1 ≠ 0 := by
      intro h0
      exact hbne (Subtype.ext h0)
    have hXeq : RatFunc.X = -a.1 / b.1 := by
      field_simp [hbval]
      linear_combination hval
    have hmem : -a.1 / b.1 ∈ (sqSubfield (RatFunc (ZMod 2)) : Set _) := by
      exact (sqSubfield (RatFunc (ZMod 2))).div_mem
        ((sqSubfield (RatFunc (ZMod 2))).neg_mem a.2) b.2
    have hXmem : RatFunc.X ∈ sqSubfield (RatFunc (ZMod 2)) := by
      rw [hXeq]
      exact hmem
    exact ratFunc_X_not_square (mem_sqSubfield.mp hXmem)
  have ha : a = 0 := by
    have haval : a.1 = 0 := by
      rw [hb] at hval
      simpa using hval
    exact Subtype.ext haval
  exact ⟨ha, hb⟩

/-- `RatFunc (ZMod 2)` has `F²`-dimension two. -/
theorem finrank_sqSubfield_ratFunc_zmod2 :
    Module.finrank (sqSubfield (RatFunc (ZMod 2))) (RatFunc (ZMod 2)) = 2 := by
  classical
  let F := RatFunc (ZMod 2)
  let K := sqSubfield F
  let lin : (Fin 2 → K) →ₗ[K] F :=
  { toFun := fun c => (c 0).1 + (c 1).1 * RatFunc.X
    map_add' := by
      intro c d
      change ((c 0).1 + (d 0).1) + ((c 1).1 + (d 1).1) * RatFunc.X =
        ((c 0).1 + (c 1).1 * RatFunc.X) + ((d 0).1 + (d 1).1 * RatFunc.X)
      ring
    map_smul' := by
      intro t c
      change (t * c 0).1 + (t * c 1).1 * RatFunc.X =
        t.1 * ((c 0).1 + (c 1).1 * RatFunc.X)
      simp only [Subfield.coe_mul]
      ring }
  have hlinj : Function.Injective lin := by
    intro c d hcd
    have hdiff : lin (c - d) = 0 := by
      rw [map_sub, hcd, sub_self]
    have hval : ((c - d) 0).1 + ((c - d) 1).1 * RatFunc.X = 0 := hdiff
    have hsmul : ((c - d) 0) • (1 : F) + ((c - d) 1) • RatFunc.X = 0 := by
      change ((c - d) 0).1 * 1 + ((c - d) 1).1 * RatFunc.X = 0
      rw [mul_one]
      exact hval
    have hpair := (LinearIndependent.pair_iff.mp ratFunc_X_linearIndependent)
      ((c - d) 0) ((c - d) 1) hsmul
    funext i
    fin_cases i
    · have h0 : (c - d) 0 = 0 := hpair.1
      have h0' : c 0 - d 0 = 0 := by
        simpa only [Pi.sub_apply] using h0
      exact sub_eq_zero.mp h0'
    · have h1 : (c - d) 1 = 0 := hpair.2
      have h1' : c 1 - d 1 = 0 := by
        simpa only [Pi.sub_apply] using h1
      exact sub_eq_zero.mp h1' 
  have hsurj : Function.Surjective lin := by
    intro z
    obtain ⟨a, b, hz⟩ := ratFunc_eq_sq_add_X_mul_sq z
    refine ⟨![a, b], ?_⟩
    change a.1 + b.1 * RatFunc.X = z
    exact hz.symm
  let e : (Fin 2 → K) ≃ₗ[K] F := LinearEquiv.ofBijective lin ⟨hlinj, hsurj⟩
  have hrank := e.finrank_eq
  have hKrank : Module.finrank K (Fin 2 → K) = 2 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hKrank] at hrank
  exact hrank.symm

/-- Consequently `N_{F₂(t)} = 1`. -/
theorem NF_ratFunc_zmod2 : NF (RatFunc (ZMod 2)) = 1 :=
  NF_eq_one_of_finrank_eq_two (RatFunc (ZMod 2)) finrank_sqSubfield_ratFunc_zmod2







/-! ## Polynomial decomposition into even and odd parts -/

/-- Every polynomial `P` over a commutative semiring is of the form
`expand 2 A + X * expand 2 B`, i.e. a polynomial in `X²` plus `X` times another
polynomial in `X²`. -/
lemma exists_expand_two_add_X_mul_expand_two (R : Type*) [CommSemiring R]
    (P : Polynomial R) :
    ∃ A B : Polynomial R,
      P = Polynomial.expand R 2 A + Polynomial.X * Polynomial.expand R 2 B := by
  induction P using Polynomial.induction_on with
  | C a =>
      exact ⟨Polynomial.C a, 0, by
        rw [Polynomial.expand_C, map_zero, mul_zero, add_zero]⟩
  | add p q hp hq =>
      obtain ⟨A₁, B₁, h₁⟩ := hp
      obtain ⟨A₂, B₂, h₂⟩ := hq
      refine ⟨A₁ + A₂, B₁ + B₂, ?_⟩
      rw [h₁, h₂, map_add, map_add]
      ring
  | monomial n a ih =>
      obtain ⟨A, B, h⟩ := ih
      refine ⟨Polynomial.X * B, A, ?_⟩
      calc Polynomial.C a * Polynomial.X ^ (n + 1)
          = (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
              rw [pow_succ]
              ring
        _ = (Polynomial.expand R 2 A + Polynomial.X * Polynomial.expand R 2 B) *
              Polynomial.X := by rw [h]
        _ = Polynomial.expand R 2 (Polynomial.X * B) +
              Polynomial.X * Polynomial.expand R 2 A := by
              rw [add_mul, mul_assoc, map_mul, Polynomial.expand_X]
              ring

/-! ## Countability and infinitude of rational function fields -/

/-- The fraction field of a countable polynomial ring is countable. -/
lemma countable_ratFunc {K : Type*} [Field K] [Countable K] :
    Countable (RatFunc K) := by
  classical
  let f : Polynomial K × Polynomial K → RatFunc K := fun p =>
    if h : p.2 ∈ nonZeroDivisors (Polynomial K) then
      IsLocalization.mk' (RatFunc K) p.1 ⟨p.2, h⟩
    else 0
  refine Function.Surjective.countable (f := f) ?_
  intro z
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (Polynomial K) z
  refine ⟨(x, y), ?_⟩
  simp only [f]
  rw [dite_eq_left hy, IsFractionRing.mk'_mk_eq_div hy]
  exact hxy

/-- The rational function field over a nontrivial field is infinite. -/
lemma infinite_ratFunc (K : Type*) [Field K] : Infinite (RatFunc K) :=
  Infinite.of_injective (algebraMap (Polynomial K) (RatFunc K))
    (RatFunc.algebraMap_injective K)

/-- The square subfield is in bijection with `F` via the Frobenius map. -/
lemma countable_sqSubfield (F : Type*) [Field F] [CharP F 2] [Countable F] :
    Countable (sqSubfield F) := by
  let e : F ≃+* sqSubfield F := by
    change F ≃+* (frobenius F 2).fieldRange
    exact (frobenius F 2).rangeRestrictFieldEquiv
  exact Countable.of_equiv F e.toEquiv

/-- The square subfield is infinite if `F` is infinite. -/
lemma infinite_sqSubfield (F : Type*) [Field F] [CharP F 2] [Infinite F] :
    Infinite (sqSubfield F) := by
  let e : F ≃+* sqSubfield F := by
    change F ≃+* (frobenius F 2).fieldRange
    exact (frobenius F 2).rangeRestrictFieldEquiv
  have hinj : Function.Injective (fun x : F => (e x : sqSubfield F)) := e.injective
  exact Infinite.of_injective (fun x : F => (e x : sqSubfield F)) hinj

/-! ## Conditional forms of the remaining example computations -/

/-- If `[F : F²] = 4` and `F²` is countably infinite, then `N_F` is countably infinite. -/
theorem NF_eq_aleph0_of_finrank_eq_four (F : Type u) [Field F] [CharP F 2]
    [Countable (sqSubfield F)] [Infinite (sqSubfield F)]
    (h : Module.finrank (sqSubfield F) F = 4) :
    NF F = Cardinal.aleph0 := by
  rw [NF_eq_card_sqSubfield_of_three_le_finrank F (by rw [h]; norm_num)]
  exact Cardinal.mk_eq_aleph0 (sqSubfield F)

/-- If `[F : F²] = 4` and `F²` has continuum cardinality, then `N_F` has continuum
cardinality. -/
theorem NF_eq_continuum_of_finrank_eq_four (F : Type u) [Field F] [CharP F 2]
    [Infinite (sqSubfield F)]
    (h : Module.finrank (sqSubfield F) F = 4)
    (hcard : Cardinal.mk (sqSubfield F) = Cardinal.continuum) :
    NF F = Cardinal.continuum := by
  rw [NF_eq_card_sqSubfield_of_three_le_finrank F (by rw [h]; norm_num), hcard]

/-- The square subfield of the two-variable rational function field `F₂(u,v)` is
countably infinite. -/
theorem card_sqSubfield_ratFunc_ratFunc_zmod2 :
    Cardinal.mk (sqSubfield (RatFunc (RatFunc (ZMod 2)))) = Cardinal.aleph0 := by
  haveI hcount1 : Countable (RatFunc (ZMod 2)) := countable_ratFunc (K := ZMod 2)
  haveI hcount2 : Countable (RatFunc (RatFunc (ZMod 2))) :=
    countable_ratFunc (K := RatFunc (ZMod 2))
  haveI hinf : Infinite (RatFunc (RatFunc (ZMod 2))) :=
    infinite_ratFunc (RatFunc (ZMod 2))
  haveI hcountS : Countable (sqSubfield (RatFunc (RatFunc (ZMod 2)))) :=
    countable_sqSubfield (RatFunc (RatFunc (ZMod 2)))
  haveI hinfS : Infinite (sqSubfield (RatFunc (RatFunc (ZMod 2)))) :=
    infinite_sqSubfield (RatFunc (RatFunc (ZMod 2)))
  exact Cardinal.mk_eq_aleph0 (sqSubfield (RatFunc (RatFunc (ZMod 2))))


/-- A purely inseparable quadratic field extension of `F` exists if and only if
`char F = 2` and `F` is not square closed (`F ≠ F²`). -/
theorem exists_purely_inseparable_quadratic_iff (F : Type u) [Field F] :
    (∃ (D : Type u) (hD : Field D) (hA : Algebra F D),
      letI := hD
      letI := hA
      Algebra.IsQuadraticExtension F D ∧ IsPurelyInseparable F D) ↔
    CharP F 2 ∧ NotSquareClosed F := by
  constructor
  · rintro ⟨D, hD, hA, hq, hp⟩
    letI := hD
    letI := hA
    haveI : Algebra.IsQuadraticExtension F D := hq
    haveI : IsPurelyInseparable F D := hp
    refine ⟨charP_two_of_isPurelyInseparable_quadratic (F := F) (D := D), ?_⟩
    obtain ⟨c, hc, -⟩ :=
      exists_algEquiv_quadraticAlgebra_of_isPurelyInseparable (F := F) (D := D)
    refine ⟨c, fun a ha => hc ?_⟩
    refine ⟨a, ?_⟩
    simpa [sq] using ha.symm
  · rintro ⟨h2, c, hc⟩
    have hns : ¬ IsSquare c := by
      rintro ⟨a, ha⟩
      apply hc a
      rw [sq]
      exact ha.symm
    haveI : Fact (¬ IsSquare c) := ⟨hns⟩
    refine ⟨QuadraticAlgebra F c 0, inferInstance, inferInstance, ?_, ?_⟩
    · infer_instance
    · exact qa_isPurelyInseparable c hns

/-! ## The count `N_F` for arbitrary fields and the zero values -/

/-- The number `N_F` of purely inseparable quadratic field extensions of an
arbitrary field `F`, as a cardinal.  In characteristic two this is `NF F`;
in every other characteristic no purely inseparable quadratic extension
exists (Lemma `lem:quadratic` of the paper). -/
noncomputable def NFAll (F : Type u) [Field F] : Cardinal.{u} := by
  classical
  exact if h : CharP F 2 then @NF F _ h else 0

/-- In characteristic two, `NFAll` is `NF`. -/
theorem NFAll_eq_NF (F : Type u) [Field F] [CharP F 2] :
    NFAll F = NF F := by
  classical
  unfold NFAll
  rw [dif_pos (inferInstance : CharP F 2)]

/-- Outside characteristic two, `N_F = 0`. -/
theorem NFAll_eq_zero_of_not_charP_two (F : Type u) [Field F]
    (h : ¬ CharP F 2) : NFAll F = 0 := by
  classical
  unfold NFAll
  rw [dif_neg h]

/-- In characteristic two, `N_F` is the number of lines in `F / F²`. -/
theorem NFAll_eq_card_lines_of_charP_two (F : Type u) [Field F] [CharP F 2] :
    NFAll F = Cardinal.mk (lineSpace F) := by
  rw [NFAll_eq_NF, NF_eq_card_lines]

/-- `N_F` vanishes exactly when `char F ≠ 2` or `F = F²`. -/
theorem NFAll_ne_zero_iff (F : Type u) [Field F] :
    NFAll F ≠ 0 ↔ CharP F 2 ∧ NotSquareClosed F := by
  by_cases h : CharP F 2
  · haveI : CharP F 2 := h
    rw [NFAll_eq_NF, NF_pos_iff_notSquareClosed]
    exact ⟨fun hns => ⟨h, hns⟩, fun hh => hh.2⟩
  · rw [NFAll_eq_zero_of_not_charP_two F h]
    constructor
    · intro hne
      exact absurd rfl hne
    · intro hh
      exact absurd hh.1 h

/-- `N_F ≥ 1` exactly in characteristic two when `F ≠ F²`. -/
theorem NFAll_pos_iff (F : Type u) [Field F] :
    0 < NFAll F ↔ CharP F 2 ∧ NotSquareClosed F := by
  rw [pos_iff_ne_zero, NFAll_ne_zero_iff]

/-- Finite fields have `N_F = 0`. -/
theorem NFAll_eq_zero_of_finite (F : Type u) [Field F] [Finite F] :
    NFAll F = 0 := by
  by_cases h : CharP F 2
  · haveI : CharP F 2 := h
    rw [NFAll_eq_NF]
    exact NF_eq_zero_of_finite F
  · exact NFAll_eq_zero_of_not_charP_two F h

/-- Algebraically closed fields have `N_F = 0`. -/
theorem NFAll_eq_zero_of_isAlgClosed (F : Type u) [Field F] [IsAlgClosed F] :
    NFAll F = 0 := by
  by_cases h : CharP F 2
  · haveI : CharP F 2 := h
    rw [NFAll_eq_NF]
    exact NF_eq_zero_of_isAlgClosed F
  · exact NFAll_eq_zero_of_not_charP_two F h

/-- `ℚ` has characteristic zero, hence not characteristic two. -/
theorem not_charP_rat_two : ¬ CharP ℚ 2 := by
  intro h
  have h2 : (2 : ℚ) = 0 := CharP.cast_eq_zero ℚ 2
  norm_num at h2

/-- `ℝ` has characteristic zero, hence not characteristic two. -/
theorem not_charP_real_two : ¬ CharP ℝ 2 := by
  intro h
  have h2 : (2 : ℝ) = 0 := CharP.cast_eq_zero ℝ 2
  norm_num at h2

/-- `N_ℚ = 0`. -/
theorem NFAll_rat : NFAll ℚ = 0 :=
  NFAll_eq_zero_of_not_charP_two ℚ not_charP_rat_two

/-- `N_ℝ = 0`. -/
theorem NFAll_real : NFAll ℝ = 0 :=
  NFAll_eq_zero_of_not_charP_two ℝ not_charP_real_two

/-- `N_{F₂(t)} = 1` for `F₂(t) = RatFunc (ZMod 2)`. -/
theorem NFAll_ratFunc_zmod2 : NFAll (RatFunc (ZMod 2)) = 1 := by
  rw [NFAll_eq_NF, NF_ratFunc_zmod2]

end

end Counting
end ZpdPaper
