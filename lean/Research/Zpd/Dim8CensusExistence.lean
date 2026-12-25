import Research.Zpd.Dim8SimpleSeparable
import Mathlib

/-!
# Existence and normal form of purely inseparable quadratic extensions

This file closes the existence clause of Theorem `thm:main-census` of
`papers/zpd-dim8-nonsplit.tex`:

* `ZpdPaper.isPurelyInseparableQuadratic_iff_charP_two_notSquareClosed`:
  a purely inseparable quadratic field extension `D/F` exists if and only if
  `char F = 2` and `F ≠ F²` (formulated as `NotSquareClosed F`).
* `ZpdPaper.exists_algEquiv_quadraticAlgebra_of_isPurelyInseparable`:
  every purely inseparable quadratic extension of `F` is isomorphic as an
  `F`-algebra to the explicit model `QuadraticAlgebra F c 0` for some
  non-square `c ∈ F`.

The construction uses Mathlib's `QuadraticAlgebra F c 0` (the algebra `F[ω]`
with `ω² = c`); for `c` a non-square over a field, Mathlib provides the field
instance, and in characteristic two every element of `F[ω]` has square in `F`,
which yields pure inseparability.
-/

open Polynomial
open scoped TensorProduct
open Zpd

namespace ZpdPaper

noncomputable section

/-! ## Elementary reformulation of `NotSquareClosed` -/

/-- `NotSquareClosed F` (there is a non-square in `F`) is equivalent to the
existence of an element that is not a square. -/
lemma notSquareClosed_iff_exists_not_isSquare {F : Type*} [Field F] :
    NotSquareClosed F ↔ ∃ c : F, ¬ IsSquare c := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro ⟨r, hr⟩
    apply hc r
    rw [pow_two, hr]
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro a ha
    apply hc
    exact ⟨a, by rw [← ha, pow_two]⟩

/-- If `c` is not a square, then `c` is a witness for `NotSquareClosed`. -/
lemma notSquareClosed_of_not_isSquare {F : Type*} [Field F] {c : F}
    (hc : ¬ IsSquare c) : NotSquareClosed F :=
  notSquareClosed_iff_exists_not_isSquare.mpr ⟨c, hc⟩

/-! ## A generator of `QuadraticAlgebra F c 0` -/

/-- The element `ω = (0,1)` of `QuadraticAlgebra F c 0` satisfies `ω² = c`. -/
lemma quadraticAlgebra_gen_sq {F : Type*} [Field F] (c : F) :
    (⟨0, 1⟩ : QuadraticAlgebra F c 0) * ⟨0, 1⟩ =
      c • (1 : QuadraticAlgebra F c 0) + (0 : F) • ⟨0, 1⟩ := by
  ext
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add, smul_eq_mul, mul_one,
      zero_mul, add_zero, zero_add, mul_zero]
  · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one,
      QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add, smul_eq_mul, mul_one,
      zero_mul, add_zero, mul_zero]

/-! ## Pure inseparability of the explicit model -/

/-- In characteristic two, `QuadraticAlgebra F c 0` is purely inseparable over
`F` (for any `c : F`). Every element `r + s ω` has square
`r² + s² c = algebraMap F _ (r² + s² c)` in the base field. -/
lemma isPurelyInseparable_quadraticAlgebra_zero {F : Type*} [Field F] [CharP F 2]
    (c : F) [Fact (¬ IsSquare c)] :
    IsPurelyInseparable F (QuadraticAlgebra F c 0) := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [isPurelyInseparable_iff_pow_mem F 2]
  intro x
  obtain ⟨r, s⟩ := x
  have h2 : (2 : F) = 0 := by
    have hcast := CharP.cast_eq_zero F 2
    simpa using hcast
  have hsq : (⟨r, s⟩ : QuadraticAlgebra F c 0) ^ 2 =
      algebraMap F (QuadraticAlgebra F c 0) (r * r + c * s * s) := by
    ext
    · simp only [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_zero]
    · simp only [sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add,
        QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_zero,
        QuadraticAlgebra.algebraMap_re]
      rw [show r * s + s * r = (2 : F) * (r * s) by ring, h2]
      simp only [zero_mul, add_zero]
  refine ⟨1, ?_⟩
  rw [pow_one]
  exact ⟨r * r + c * s * s, hsq.symm⟩

/-- `QuadraticAlgebra F c 0` is a quadratic field extension when `c` is not a
square. -/
lemma isQuadraticExtension_quadraticAlgebra_zero {F : Type*} [Field F] (c : F)
    [Fact (¬ IsSquare c)] :
    Algebra.IsQuadraticExtension F (QuadraticAlgebra F c 0) :=
  inferInstance

/-- The explicit model `QuadraticAlgebra F c 0` for a non-square `c` in
characteristic two is a purely inseparable quadratic extension. -/
lemma isPurelyInseparableQuadratic_quadraticAlgebra_zero {F : Type*} [Field F]
    [CharP F 2] (c : F) [Fact (¬ IsSquare c)] :
    IsPurelyInseparableQuadratic F (QuadraticAlgebra F c 0) :=
  ⟨Algebra.IsQuadraticExtension.finrank_eq_two F (QuadraticAlgebra F c 0),
    isPurelyInseparable_quadraticAlgebra_zero c⟩

/-! ## Existence criterion for purely inseparable quadratic extensions -/

/-- **Existence clause of Theorem `thm:main-census`.**
There exists a purely inseparable quadratic field extension `D/F` if and only
if `char F = 2` and `F ≠ F²` (`NotSquareClosed F`). -/
theorem exists_isPurelyInseparableQuadratic_iff {F : Type u} [Field F] :
    (∃ (D : Type u) (instField : Field D) (instAlg : Algebra F D),
      @IsPurelyInseparableQuadratic F D _ instField instAlg) ↔
      CharP F 2 ∧ NotSquareClosed F := by
  constructor
  · rintro ⟨D, instField, instAlg, hfin, hpure⟩
    letI : Field D := instField
    letI : Algebra F D := instAlg
    haveI : Algebra.IsQuadraticExtension F D := by
      haveI : Module.Free F D := Module.Free.of_divisionRing F D
      exact ⟨hfin⟩
    have hns : ¬ Algebra.IsSeparable F D :=
      Zpd.not_isSeparable_of_isPurelyInseparable (F := F) (L := D)
    rcases Zpd.quadratic_dichotomy (F := F) (L := D) with hsep | hbranch
    · exact (hns hsep).elim
    · obtain ⟨hchar, c, hc, _α, _hαsq, _hspan, _hpure⟩ := hbranch
      exact ⟨hchar, notSquareClosed_of_not_isSquare hc⟩
  · rintro ⟨hchar, hnc⟩
    obtain ⟨c, hc⟩ := notSquareClosed_iff_exists_not_isSquare.mp hnc
    letI : Fact (¬ IsSquare c) := ⟨hc⟩
    refine ⟨QuadraticAlgebra F c 0, inferInstance, inferInstance, ?_⟩
    exact isPurelyInseparableQuadratic_quadraticAlgebra_zero c

/-- Version of `exists_isPurelyInseparableQuadratic_iff` phrased with the
paper's field-extension language: there exists a field `D` which is a
quadratic, purely inseparable extension of `F` iff `char F = 2` and `F ≠ F²`. -/
theorem exists_purelyInseparableQuadraticExtension_iff {F : Type u} [Field F] :
    (∃ (D : Type u) (_ : Field D) (_ : Algebra F D),
      Algebra.IsQuadraticExtension F D ∧ IsPurelyInseparable F D) ↔
      CharP F 2 ∧ NotSquareClosed F := by
  constructor
  · rintro ⟨D, instField, instAlg, hquad, hpure⟩
    have hfin : Module.finrank F D = 2 := hquad.finrank_eq_two
    exact (exists_isPurelyInseparableQuadratic_iff (F := F)).mp
      ⟨D, instField, instAlg, hfin, hpure⟩
  · intro h
    obtain ⟨D, instField, instAlg, hPQ⟩ :=
      (exists_isPurelyInseparableQuadratic_iff (F := F)).mpr h
    letI : Field D := instField
    letI : Algebra F D := instAlg
    haveI : Algebra.IsQuadraticExtension F D := by
      haveI : Module.Free F D := Module.Free.of_divisionRing F D
      exact ⟨hPQ.1⟩
    exact ⟨D, instField, instAlg, inferInstance, hPQ.2⟩

/-! ## Normal form of a purely inseparable quadratic extension -/

/-- **Normal form of purely inseparable quadratic extensions.**
Every purely inseparable quadratic field extension `L/F` is isomorphic as an
`F`-algebra to `QuadraticAlgebra F c 0` for some non-square `c ∈ F`.
This is the effective content of Lemma `lem:quadratic` (ii) together with the
coordinate description `L = F + F α`, `α² = c`. -/
theorem exists_algEquiv_quadraticAlgebra_of_isPurelyInseparable
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Algebra.IsQuadraticExtension F L] [IsPurelyInseparable F L] :
    ∃ c : F, ¬ IsSquare c ∧ Nonempty (L ≃ₐ[F] QuadraticAlgebra F c 0) := by
  have hns : ¬ Algebra.IsSeparable F L :=
    Zpd.not_isSeparable_of_isPurelyInseparable (F := F) (L := L)
  rcases Zpd.quadratic_dichotomy (F := F) (L := L) with hsep | hbranch
  · exact (hns hsep).elim
  · obtain ⟨_hchar, c, hc, α, hαsq, hspan, _hpure⟩ := hbranch
    refine ⟨c, hc, ?_⟩
    -- The algebra homomorphism sending the generator of `QuadraticAlgebra F c 0`
    -- to `α`.
    have hroot : α * α = c • (1 : L) + (0 : F) • α := by
      rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, ← sq, hαsq]
    let φ : QuadraticAlgebra F c 0 →ₐ[F] L :=
      QuadraticAlgebra.lift (R := F) (a := c) (b := 0) (A := L) ⟨α, hroot⟩
    have hφ : ∀ r s : F, φ ⟨r, s⟩ = algebraMap F L r + algebraMap F L s * α := by
      intro r s
      have hval : φ ⟨r, s⟩ = r • (1 : L) + s • α := by
        change (QuadraticAlgebra.lift (R := F) (a := c) (b := 0) (A := L) ⟨α, hroot⟩)
          ⟨r, s⟩ = r • (1 : L) + s • α
        simp only [QuadraticAlgebra.lift_apply_apply]
      rw [hval]
      simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hsurj : Function.Surjective φ := by
      intro x
      obtain ⟨r, s, hx⟩ := hspan x
      exact ⟨⟨r, s⟩, by rw [hφ r s, hx]⟩
    -- `α` does not lie in the image of `F`.
    have hαnot : α ∉ Set.range (algebraMap F L) := by
      rintro ⟨t, ht⟩
      apply hc
      refine ⟨t, ?_⟩
      apply FaithfulSMul.algebraMap_injective F L
      rw [map_mul, ht, ← hαsq, sq]
    -- Injectivity from uniqueness of coordinates in the basis `1, α`.
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨r, s⟩ := x
      rw [hφ r s] at hx
      have hzero : algebraMap F L r + algebraMap F L s * α =
          algebraMap F L 0 + algebraMap F L 0 * α := by
        simpa using hx
      obtain ⟨hr, hs⟩ := Zpd.coord_unique (F := F) (L := L) (α := α) hαnot hzero
      ext
      · exact hr
      · exact hs
    exact ⟨(AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

/-- Every purely inseparable quadratic extension is `F`-isomorphic to the model
`QuadraticAlgebra F c 0` for a non-square `c`. -/
theorem exists_algEquiv_quadraticAlgebra_of_isPurelyInseparableQuadratic
    {F L : Type u} [Field F] [Field L] [Algebra F L]
    [Algebra.IsQuadraticExtension F L] [IsPurelyInseparable F L] :
    ∃ c : F, ¬ IsSquare c ∧ Nonempty (QuadraticAlgebra F c 0 ≃ₐ[F] L) := by
  obtain ⟨c, hc, ⟨e⟩⟩ :=
    exists_algEquiv_quadraticAlgebra_of_isPurelyInseparable (F := F) (L := L)
  exact ⟨c, hc, ⟨e.symm⟩⟩


/-! ## Characteristic two from pure inseparability -/

/-- A purely inseparable quadratic field extension forces `char F = 2`. -/
lemma charP_two_of_isPurelyInseparableQuadratic {F D : Type*} [Field F] [Field D]
    [Algebra F D] [Algebra.IsQuadraticExtension F D] [IsPurelyInseparable F D] :
    CharP F 2 := by
  have hns : ¬ Algebra.IsSeparable F D :=
    Zpd.not_isSeparable_of_isPurelyInseparable (F := F) (L := D)
  rcases Zpd.quadratic_dichotomy (F := F) (L := D) with hsep | hbranch
  · exact (hns hsep).elim
  · exact hbranch.1

/-! ## Transport of the zpd predicates along algebra equivalences -/

/-- Transport of `IsZPDAlgebra` along an `F`-algebra equivalence. -/
lemma isZPDAlgebra_of_algEquiv {F A B : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] (e : A ≃ₐ[F] B)
    (hA : IsZPDAlgebra (K := F) (A := A)) :
    IsZPDAlgebra (K := F) (A := B) := by
  intro φ hφ
  let ψ : A →ₗ[F] A →ₗ[F] F :=
    LinearMap.compl₂ (φ.comp e.toLinearMap) e.toLinearMap
  have hψ : ∀ x y : A, x * y = 0 → ψ x y = 0 := by
    intro x y hxy
    change φ (e x) (e y) = 0
    apply hφ
    show (mulBilin (K := F) (A := B) (e x)) (e y) = 0
    rw [show (mulBilin (K := F) (A := B) (e x)) (e y) = e x * e y from rfl]
    rw [← map_mul, hxy, map_zero]
  obtain ⟨τA, hτA⟩ := hA ψ hψ
  refine ⟨τA.comp e.symm.toLinearMap, ?_⟩
  intro b₁ b₂
  rw [LinearMap.comp_apply,
    show (mulBilin (K := F) (A := B) b₁) b₂ = b₁ * b₂ from rfl]
  have h := hτA (e.symm b₁) (e.symm b₂)
  have hL : ψ (e.symm b₁) (e.symm b₂) = φ b₁ b₂ := by
    change φ (e (e.symm b₁)) (e (e.symm b₂)) = φ b₁ b₂
    rw [e.apply_symm_apply, e.apply_symm_apply]
  rw [hL] at h
  rw [h]
  show τA (e.symm b₁ * e.symm b₂) = τA (e.symm (b₁ * b₂))
  rw [show e.symm b₁ * e.symm b₂ = e.symm (b₁ * b₂) from by rw [map_mul]]

/-- Transport of `IsTwoSidedZPDAlgebra` along an `F`-algebra equivalence. -/
lemma isTwoSidedZPDAlgebra_of_algEquiv {F A B : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] (e : A ≃ₐ[F] B)
    (hA : IsTwoSidedZPDAlgebra (K := F) (A := A)) :
    IsTwoSidedZPDAlgebra (K := F) (A := B) := by
  intro φ hφ
  let ψ : A →ₗ[F] A →ₗ[F] F :=
    LinearMap.compl₂ (φ.comp e.toLinearMap) e.toLinearMap
  have hψ : ∀ x y : A, x * y = 0 → y * x = 0 → ψ x y = 0 := by
    intro x y hxy hyx
    change φ (e x) (e y) = 0
    apply hφ
    · show (mulBilin (K := F) (A := B) (e x)) (e y) = 0
      rw [show (mulBilin (K := F) (A := B) (e x)) (e y) = e x * e y from rfl]
      rw [← map_mul, hxy, map_zero]
    · show (mulBilin (K := F) (A := B) (e y)) (e x) = 0
      rw [show (mulBilin (K := F) (A := B) (e y)) (e x) = e y * e x from rfl]
      rw [← map_mul, hyx, map_zero]
  obtain ⟨τ₁A, τ₂A, hτA⟩ := hA ψ hψ
  refine ⟨τ₁A.comp e.symm.toLinearMap, τ₂A.comp e.symm.toLinearMap, ?_⟩
  intro b₁ b₂
  have h := hτA (e.symm b₁) (e.symm b₂)
  have hL : ψ (e.symm b₁) (e.symm b₂) = φ b₁ b₂ := by
    change φ (e (e.symm b₁)) (e (e.symm b₂)) = φ b₁ b₂
    rw [e.apply_symm_apply, e.apply_symm_apply]
  rw [hL] at h
  show φ b₁ b₂ = τ₁A (e.symm.toLinearMap (b₁ * b₂)) +
    τ₂A (e.symm.toLinearMap (b₂ * b₁))
  rw [h]
  rw [show e.symm b₁ * e.symm b₂ = e.symm (b₁ * b₂) from by rw [map_mul],
      show e.symm b₂ * e.symm b₁ = e.symm (b₂ * b₁) from by rw [map_mul]]
  rfl

/-! ## Simplicity and non-split quotient of `M₂(D)` over a field `D` -/

/-- `M₂(D)` over a field/division ring `D` has trivial Jacobson radical. -/
lemma matrix2_jacobson_eq_bot {D : Type*} [Field D] :
    Ring.jacobson (Matrix (Fin 2) (Fin 2) D) = ⊥ := by
  haveI : IsSimpleRing D := DivisionRing.isSimpleRing D
  haveI : IsSimpleRing (Matrix (Fin 2) (Fin 2) D) := IsSimpleRing.matrix (Fin 2) D
  have hlt := Ring.jacobson_lt_top (R := Matrix (Fin 2) (Fin 2) D)
  have hsimple :=
    (isSimpleRing_iff_isTwoSided_imp (R := Matrix (Fin 2) (Fin 2) D)).mp inferInstance
  rcases hsimple.2 (Ring.jacobson (Matrix (Fin 2) (Fin 2) D)) inferInstance with h | h
  · exact h
  · exact (hlt.ne h).elim

/-- The quotient of `M₂(D)` by its Jacobson radical is isomorphic to `M₂(D)`. -/
lemma matrix2_quotient_jacobson_algEquiv {F D : Type*} [Field F] [Field D] [Algebra F D] :
    Nonempty ((Matrix (Fin 2) (Fin 2) D ⧸
      Ring.jacobson (Matrix (Fin 2) (Fin 2) D)) ≃ₐ[F] Matrix (Fin 2) (Fin 2) D) := by
  have hJ := matrix2_jacobson_eq_bot (D := D)
  refine ⟨?_⟩
  exact (Ideal.quotientEquivAlgOfEq F hJ).trans
    (AlgEquiv.quotientBot F (Matrix (Fin 2) (Fin 2) D))

/-- `M₂(D)` over a field `D` is noncommutative. -/
lemma matrix2_noncomm {D : Type*} [Field D] :
    ∃ x y : Matrix (Fin 2) (Fin 2) D, x * y ≠ y * x := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  norm_num at h00

/-- No matrix algebra `M₂(D)` over a field is isomorphic to a product `F^k`
of copies of `F`: products of copies of `F` are commutative. -/
lemma matrix2_not_algEquiv_pi_field {F D : Type*} [Field F] [Field D] [Algebra F D]
    (k : ℕ) : ¬ Nonempty (Matrix (Fin 2) (Fin 2) D ≃ₐ[F] (Fin k → F)) := by
  rintro ⟨e⟩
  obtain ⟨x, y, hxy⟩ := matrix2_noncomm (D := D)
  apply hxy
  apply e.injective
  rw [map_mul, map_mul]
  exact mul_comm _ _

/-- The semisimple quotient `M₂(D)/J` of `M₂(D)` is not of the form `F^k`. -/
lemma matrix2_quotient_not_algEquiv_pi_field {F D : Type*} [Field F] [Field D] [Algebra F D]
    (k : ℕ) :
    ¬ Nonempty ((Matrix (Fin 2) (Fin 2) D ⧸
      Ring.jacobson (Matrix (Fin 2) (Fin 2) D)) ≃ₐ[F] (Fin k → F)) := by
  rintro ⟨e⟩
  obtain ⟨e2⟩ := matrix2_quotient_jacobson_algEquiv (F := F) (D := D)
  exact matrix2_not_algEquiv_pi_field (F := F) (D := D) k ⟨e2.symm.trans e⟩

/-! ## Semisimple quotient of `D₈ = M₂(F[ε]/(ε²))` -/

/-- Entrywise constant-part (`fst`) map `M₂(F[ε]/(ε²)) →ₐ[F] M₂(F)`. -/
noncomputable def d8ScalarMap (F : Type*) [Field F] :
    D8 F →ₐ[F] Matrix (Fin 2) (Fin 2) F :=
  AlgHom.mapMatrix (TrivSqZeroExt.fstHom F F F)

lemma d8ScalarMap_apply (F : Type*) [Field F] (M : D8 F) :
    d8ScalarMap F M = M.map (TrivSqZeroExt.fstHom F F F) := rfl

/-- The entrywise constant-part map on `D₈` is surjective: lift `N` to
the matrix with entries `TrivSqZeroExt.inl (N i j)`. -/
lemma d8ScalarMap_surjective (F : Type*) [Field F] :
    Function.Surjective (d8ScalarMap F) := by
  intro N
  refine ⟨N.map (TrivSqZeroExt.inl (R := F) (M := F)), ?_⟩
  ext i j
  simp only [d8ScalarMap_apply, Matrix.map_apply, TrivSqZeroExt.fstHom_apply,
    TrivSqZeroExt.fst_inl]

lemma d8_ker_entry_mem (F : Type*) [Field F] {X : D8 F}
    (hX : X ∈ RingHom.ker (d8ScalarMap F).toRingHom) (i j : Fin 2) :
    X i j ∈ TrivSqZeroExt.kerIdeal F F := by
  have h := congrFun (congrFun hX i) j
  change (d8ScalarMap F X) i j = 0 at h
  rw [d8ScalarMap_apply] at h
  change (X.map (TrivSqZeroExt.fstHom F F F)) i j = 0 at h
  rw [Matrix.map_apply] at h
  change TrivSqZeroExt.fstHom F F F (X i j) = 0
  exact h

/-- The kernel of the constant-part map on `D₈` is square-zero: entries lie
in `kerIdeal`, whose square is zero, and matrix multiplication sums products
of two such entries. -/
lemma d8_ker_mul_eq_zero (F : Type*) [Field F] {X Y : D8 F}
    (hX : X ∈ RingHom.ker (d8ScalarMap F).toRingHom)
    (hY : Y ∈ RingHom.ker (d8ScalarMap F).toRingHom) : X * Y = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hx : X i k ∈ TrivSqZeroExt.kerIdeal F F := d8_ker_entry_mem F hX i k
  have hy : Y k j ∈ TrivSqZeroExt.kerIdeal F F := d8_ker_entry_mem F hY k j
  have hmem : X i k * Y k j ∈ (TrivSqZeroExt.kerIdeal F F) ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
    exact Ideal.mul_mem_mul hx hy
  rw [TrivSqZeroExt.kerIdeal_sq, Ideal.mem_bot] at hmem
  exact hmem

lemma d8_ker_sq_eq_bot (F : Type*) [Field F] :
    (RingHom.ker (d8ScalarMap F).toRingHom) ^ 2 = ⊥ := by
  have hsq : (RingHom.ker (d8ScalarMap F).toRingHom) ^ 2 =
      (RingHom.ker (d8ScalarMap F).toRingHom) *
        (RingHom.ker (d8ScalarMap F).toRingHom) := by
    calc (RingHom.ker (d8ScalarMap F).toRingHom) ^ 2
        = (RingHom.ker (d8ScalarMap F).toRingHom) ^ (1 + 1) := rfl
      _ = (RingHom.ker (d8ScalarMap F).toRingHom) ^ 1 *
            (RingHom.ker (d8ScalarMap F).toRingHom) :=
          Submodule.pow_succ (M := RingHom.ker (d8ScalarMap F).toRingHom)
      _ = (RingHom.ker (d8ScalarMap F).toRingHom) *
            (RingHom.ker (d8ScalarMap F).toRingHom) := by
          rw [Submodule.pow_one]
  rw [hsq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  exact d8_ker_mul_eq_zero F hx hy

lemma d8_ker_le_jacobson (F : Type*) [Field F] :
    RingHom.ker (d8ScalarMap F).toRingHom ≤ Ring.jacobson (D8 F) := by
  haveI : Module.Finite F (D8 F) := by
    apply Module.finite_of_finrank_pos
    rw [Zpd.Dim8Defects.finrank_D8]
    norm_num
  exact (thm_radical_nilpotent (F := F) (A := D8 F)).2 _
    ⟨2, d8_ker_sq_eq_bot F⟩

set_option maxHeartbeats 400000 in
lemma d8_ker_algEquiv (F : Type*) [Field F] :
    Nonempty ((D8 F ⧸ RingHom.ker (d8ScalarMap F).toRingHom) ≃ₐ[F]
      Matrix (Fin 2) (Fin 2) F) :=
  ⟨Ideal.quotientKerAlgEquivOfSurjective (f := d8ScalarMap F)
    (d8ScalarMap_surjective F)⟩

lemma d8_quotient_semisimple (F : Type*) [Field F] :
    IsSemisimpleRing (D8 F ⧸ RingHom.ker (d8ScalarMap F).toRingHom) := by
  haveI : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) F) := inferInstance
  obtain ⟨e⟩ := d8_ker_algEquiv F
  exact e.symm.toRingEquiv.isSemisimpleRing

lemma d8_jacobson_le_ker (F : Type*) [Field F] :
    Ring.jacobson (D8 F) ≤ RingHom.ker (d8ScalarMap F).toRingHom := by
  haveI : IsSemisimpleRing (D8 F ⧸ RingHom.ker (d8ScalarMap F).toRingHom) :=
    d8_quotient_semisimple F
  have h : Ring.jacobson (D8 F ⧸ RingHom.ker (d8ScalarMap F).toRingHom) = ⊥ :=
    IsSemisimpleRing.jacobson_eq_bot (R := D8 F ⧸ RingHom.ker (d8ScalarMap F).toRingHom)
  exact Ring.jacobson_le_of_eq_bot (I := RingHom.ker (d8ScalarMap F).toRingHom) h

/-- The Jacobson radical of `D₈ = M₂(F[ε]/(ε²))` is exactly the kernel of the
entrywise constant-part map, i.e. the matrices with all entries divisible by `ε`. -/
lemma d8_jacobson_eq_ker (F : Type*) [Field F] :
    Ring.jacobson (D8 F) = RingHom.ker (d8ScalarMap F).toRingHom :=
  le_antisymm (d8_jacobson_le_ker F) (d8_ker_le_jacobson F)

set_option maxHeartbeats 400000 in
/-- The semisimple quotient `D₈/J` is isomorphic to `M₂(F)`. -/
noncomputable def d8QuotientAlgEquiv (F : Type*) [Field F] :
    (D8 F ⧸ Ring.jacobson (D8 F)) ≃ₐ[F] Matrix (Fin 2) (Fin 2) F :=
  (Ideal.quotientEquivAlgOfEq F (d8_jacobson_eq_ker F)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := d8ScalarMap F)
      (d8ScalarMap_surjective F))

/-- The semisimple quotient of `D₈` is not of the form `F^k` (it is
noncommutative, being isomorphic to `M₂(F)`). -/
lemma d8_quotient_not_algEquiv_pi_field (F : Type*) [Field F] (k : ℕ) :
    ¬ Nonempty ((D8 F ⧸ Ring.jacobson (D8 F)) ≃ₐ[F] (Fin k → F)) := by
  rintro ⟨e⟩
  exact matrix2_not_algEquiv_pi_field (F := F) (D := F) k
    ⟨(d8QuotientAlgEquiv F).symm.trans e⟩

/-! ## The `Q_D` family as census failures -/

/-- For a purely inseparable quadratic extension `D/F` in characteristic two,
`Q_D = M₂(D)` is zpd and not 2-zpd. -/
lemma QD_isZPD_not_twoSided {F D : Type*} [Field F] [Field D] [Algebra F D]
    [Algebra.IsQuadraticExtension F D] [IsPurelyInseparable F D] [CharP F 2] :
    IsZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) ∧
      ¬ IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) :=
  ⟨Zpd.Models.matrix2_isZPDAlgebra, ZpdSep.paper_prop_simple_pure_inseparable_not_twoSided⟩

/-- Full census data for the `Q_D` model: dimension eight, zpd, not 2-zpd,
and non-split semisimple quotient. -/
theorem QD_census_data {F D : Type*} [Field F] [Field D] [Algebra F D]
    [Algebra.IsQuadraticExtension F D] [IsPurelyInseparable F D] [CharP F 2] :
    Module.finrank F (Matrix (Fin 2) (Fin 2) D) = 8 ∧
      IsZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) ∧
      ¬ IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) ∧
      ∀ k : ℕ, ¬ Nonempty ((Matrix (Fin 2) (Fin 2) D ⧸
        Ring.jacobson (Matrix (Fin 2) (Fin 2) D)) ≃ₐ[F] (Fin k → F)) := by
  have hD : Module.finrank F D = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F D
  haveI : Module.Finite F D := Module.finite_of_finrank_pos (by rw [hD]; norm_num)
  have hfin8 : Module.finrank F (Matrix (Fin 2) (Fin 2) D) = 8 := by
    rw [Module.finrank_matrix, hD]
    norm_num
  obtain ⟨hzpd, hnot⟩ := QD_isZPD_not_twoSided (F := F) (D := D)
  exact ⟨hfin8, hzpd, hnot, matrix2_quotient_not_algEquiv_pi_field⟩

/-- Full census data for the `D₈` model: dimension eight, zpd, not 2-zpd,
and non-split semisimple quotient, over every field. -/
theorem D8_census_data (F : Type u) [Field F] :
    Module.finrank F (D8 F) = 8 ∧
      IsZPDAlgebra (K := F) (A := D8 F) ∧
      ¬ IsTwoSidedZPDAlgebra (K := F) (A := D8 F) ∧
      ∀ k : ℕ, ¬ Nonempty ((D8 F ⧸ Ring.jacobson (D8 F)) ≃ₐ[F] (Fin k → F)) := by
  refine ⟨Zpd.Dim8Defects.finrank_D8 (F := F), ?_, ?_,
    d8_quotient_not_algEquiv_pi_field F⟩
  · exact Zpd.Models.D8_isZPDAlgebra F
  · exact Zpd.Models.D8_not_isTwoSidedZPDAlgebra F

/-! ## Converse direction of the main census -/

/-- Every algebra in the two exceptional families of Theorem `thm:main-census`
(`D₈` or `Q_D` with `D/F` purely inseparable quadratic) is zpd and not 2-zpd. -/
theorem isZPD_and_not_twoSided_of_mainCensusExceptions
    {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (h : Nonempty (A ≃ₐ[F] Zpd.Models.D8 F) ∨
      ∃ (D : Type _) (instField : Field D) (instAlg : Algebra F D),
        @IsPurelyInseparableQuadratic F D _ instField instAlg ∧
          Nonempty (A ≃ₐ[F] @QD F D _ instField instAlg)) :
    IsZPDAlgebra (K := F) (A := A) ∧
      ¬ IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  rcases h with hD8eq | ⟨D, instField, instAlg, hPQ, hEq⟩
  · obtain ⟨e⟩ := hD8eq
    have hD8 : IsZPDAlgebra (K := F) (A := Zpd.Models.D8 F) ∧
        ¬ IsTwoSidedZPDAlgebra (K := F) (A := Zpd.Models.D8 F) :=
      ⟨Zpd.Models.D8_isZPDAlgebra F, Zpd.Models.D8_not_isTwoSidedZPDAlgebra F⟩
    refine ⟨isZPDAlgebra_of_algEquiv e.symm hD8.1, ?_⟩
    intro h2
    exact hD8.2 (isTwoSidedZPDAlgebra_of_algEquiv e h2)
  · obtain ⟨e⟩ := hEq
    letI : Field D := instField
    letI : Algebra F D := instAlg
    have hD : Module.finrank F D = 2 := hPQ.1
    haveI : Algebra.IsQuadraticExtension F D := by
      haveI : Module.Free F D := Module.Free.of_divisionRing F D
      exact ⟨hD⟩
    haveI : IsPurelyInseparable F D := hPQ.2
    haveI : CharP F 2 :=
      charP_two_of_isPurelyInseparableQuadratic (F := F) (D := D)
    have hQD : IsZPDAlgebra (K := F) (A := QD F D) ∧
        ¬ IsTwoSidedZPDAlgebra (K := F) (A := QD F D) :=
      QD_isZPD_not_twoSided (F := F) (D := D)
    refine ⟨isZPDAlgebra_of_algEquiv e.symm hQD.1, ?_⟩
    intro h2
    exact hQD.2 (isTwoSidedZPDAlgebra_of_algEquiv e h2)

/-- Existence of a census failure with non-split semisimple quotient whenever
`char F = 2` and `F ≠ F²`: the algebra `Q_D = M₂(D)` for a purely inseparable
quadratic extension `D/F`. -/
theorem exists_censusFailure_of_charP_two_notSquareClosed {F : Type u} [Field F]
    (hchar : CharP F 2) (hnc : NotSquareClosed F) :
    ∃ (D : Type u) (instField : Field D) (instAlg : Algebra F D),
      letI : Field D := instField
      letI : Algebra F D := instAlg
      IsPurelyInseparableQuadratic F D ∧
        Module.finrank F (Matrix (Fin 2) (Fin 2) D) = 8 ∧
        IsZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) ∧
        ¬ IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) ∧
        ∀ k : ℕ, ¬ Nonempty ((Matrix (Fin 2) (Fin 2) D ⧸
          Ring.jacobson (Matrix (Fin 2) (Fin 2) D)) ≃ₐ[F] (Fin k → F)) := by
  obtain ⟨D, instField, instAlg, hPQ⟩ :=
    (exists_isPurelyInseparableQuadratic_iff (F := F)).mpr ⟨hchar, hnc⟩
  refine ⟨D, instField, instAlg, ?_⟩
  letI : Field D := instField
  letI : Algebra F D := instAlg
  haveI : Algebra.IsQuadraticExtension F D := by
    haveI : Module.Free F D := Module.Free.of_divisionRing F D
    exact ⟨hPQ.1⟩
  haveI : IsPurelyInseparable F D := hPQ.2
  haveI : CharP F 2 := hchar
  obtain ⟨hfin, hzpd, hnot, hns⟩ := QD_census_data (F := F) (D := D)
  exact ⟨hPQ, hfin, hzpd, hnot, hns⟩

end

end ZpdPaper
