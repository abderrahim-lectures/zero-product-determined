import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Algebraic lemmas for the regular-zero theorem

This file develops the commutative-algebra part of the Zariski-local implicit
function argument. The main step is that a nontrivial finitely presented flat
algebra over a domain has injective structure map. Geometrically, its spectrum
has nonempty open image, and every nonempty open subset of the spectrum of a
domain contains the generic point.
-/

open scoped TensorProduct

namespace Zpd.FzpdM2.RegularZero

/-- Every nonempty open subset of the prime spectrum of a domain contains the
zero prime ideal. This is the elementary generic-point fact used below. -/
theorem bot_mem_of_isOpen_nonempty {R : Type*} [CommRing R] [IsDomain R]
    {U : Set (PrimeSpectrum R)} (hU : IsOpen U) (hne : U.Nonempty) :
    (⊥ : PrimeSpectrum R) ∈ U := by
  -- Write the closed complement as a zero locus.
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isOpen_iff U).mp hU
  by_contra hbot
  -- If the zero prime is outside `U`, every element of `s` is zero.
  have hmem : (⊥ : PrimeSpectrum R) ∈ PrimeSpectrum.zeroLocus s := by
    rw [← hs]
    exact hbot
  have hs0 : s ⊆ {0} := by
    intro x hx
    have hx' : x ∈ (⊥ : Ideal R) := hmem hx
    exact hx'
  -- Consequently the zero locus, and hence the complement of `U`, is everything.
  have hz : PrimeSpectrum.zeroLocus s = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro p x hx
    have hx0 : x = 0 := hs0 hx
    rw [hx0]
    exact p.asIdeal.zero_mem
  have hcomp : Uᶜ = Set.univ := hs.trans hz
  obtain ⟨p, hp⟩ := hne
  have : p ∈ Uᶜ := by rw [hcomp]; exact Set.mem_univ p
  exact this hp

/-- A nontrivial finitely presented flat algebra over a domain has injective
structure map. Flatness gives going down, so the map on prime spectra is open;
its nonempty open image contains the generic point. -/
theorem algebraMap_injective_of_flat_finitePresentation
    (R S : Type*) [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Algebra.FinitePresentation R S] [Nontrivial S] :
    Function.Injective (algebraMap R S) := by
  let f := PrimeSpectrum.comap (algebraMap R S)
  have hopen : IsOpen (Set.range f) := by
    have hm := PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
      (R := R) (S := S)
    simpa only [Set.image_univ] using hm Set.univ isOpen_univ
  have hne : (Set.range f).Nonempty := by
    obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := S)).mpr inferInstance
    exact ⟨f p, ⟨p, rfl⟩⟩
  have hbot := bot_mem_of_isOpen_nonempty hopen hne
  obtain ⟨q, hq⟩ := hbot
  rw [RingHom.injective_iff_ker_eq_bot]
  have hle : RingHom.ker (algebraMap R S) ≤
      Ideal.comap (algebraMap R S) q.asIdeal := by
    rw [RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le
  have hq' : Ideal.comap (algebraMap R S) q.asIdeal = ⊥ := by
    exact congrArg PrimeSpectrum.asIdeal hq
  rw [hq'] at hle
  exact eq_bot_iff.mpr hle

/-- More elementarily, flatness alone makes a nontrivial algebra over a domain
faithful. If `r` were in the kernel, then `r • 1 = 0`; flatness makes scalar
multiplication by the nonzero `r` injective, forcing `1 = 0`. -/
theorem algebraMap_injective_of_flat
    (R S : Type*) [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Nontrivial S] :
    Function.Injective (algebraMap R S) := by
  intro x y hxy
  by_contra hne
  have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hinj := LinearMap.lsmul_injective (M := S) hxy0
  have hzero : (x - y) • (1 : S) = 0 := by
    rw [Algebra.smul_def, map_sub, hxy, sub_self, zero_mul]
  have hone : (1 : S) = 0 :=
    hinj (by simpa only [LinearMap.lsmul_apply, smul_zero] using hzero)
  exact one_ne_zero hone

/-- A nontrivial finite-type flat algebra over a domain admits an algebra map
into the algebraic closure of the domain's fraction field. We base-change to
that fraction field, take a maximal ideal, apply Zariski's lemma to its residue
field, and embed this algebraic extension into the algebraic closure. -/
noncomputable def algHomAlgebraicClosureFractionRing
    (R S : Type*) [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Algebra.FiniteType R S] [Nontrivial S] :
    S →ₐ[R] AlgebraicClosure (FractionRing R) := by
  let L := FractionRing R
  let T := L ⊗[R] S
  letI : Nontrivial T :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right R L S
      (IsFractionRing.injective R L)
  let m : Ideal T := (Ideal.exists_maximal T).choose
  letI : m.IsMaximal := (Ideal.exists_maximal T).choose_spec
  let E := T ⧸ m
  letI : Field E := Ideal.Quotient.field m
  letI : Algebra.FiniteType L E :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L m)
      Ideal.Quotient.mk_surjective
  letI : Module.Finite L E := finite_of_finite_type_of_isJacobsonRing L E
  letI : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.of_finite L E
  letI : Module.IsTorsionFree L E := Module.Flat.isTorsionFree
  let e : E →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  exact (e.restrictScalars R).comp
    ((Ideal.Quotient.mkₐ R m).comp Algebra.TensorProduct.includeRight)

/-- The canonical map from a domain to the algebraic closure of its fraction
field is injective: it is the composite of two field/localization embeddings. -/
theorem algebraMap_injective_algebraicClosureFractionRing
    (R : Type*) [CommRing R] [IsDomain R] :
    Function.Injective (algebraMap R (AlgebraicClosure (FractionRing R))) := by
  have hfrac : Function.Injective (algebraMap R (FractionRing R)) :=
    IsFractionRing.injective R (FractionRing R)
  have hfield : Function.Injective
      (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))) :=
    (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).injective
  exact hfield.comp hfrac

/-- A finite pre-submersive presentation with a specialization at which its
Jacobian is nonzero has a solution over the algebraic closure of the fraction
field of its coefficient ring. This is the algebraic form of the local implicit
function theorem needed for the regular-zero argument. -/
theorem exists_aeval_relation_eq_zero_of_jacobian_ne_zero
    {K R S₀ ι σ : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra R K]
    [CommRing S₀] [Algebra R S₀]
    (P : Algebra.PreSubmersivePresentation R S₀ ι σ) [Finite ι] [Finite σ]
    (g : S₀ →ₐ[R] K) (hg : g P.jacobian ≠ 0) :
    ∃ x : ι → AlgebraicClosure (FractionRing R),
      ∀ j, MvPolynomial.aeval x (P.relation j) = 0 := by
  -- Invert the Jacobian and compose its presentation with the localization
  -- presentation. The two Jacobian factors are units in the localization.
  let S := Localization.Away P.jacobian
  let Q₀ := Algebra.SubmersivePresentation.localizationAway S P.jacobian
  let Q : Algebra.SubmersivePresentation R S (Unit ⊕ ι) (Unit ⊕ σ) :=
    { toPreSubmersivePresentation := Q₀.toPreSubmersivePresentation.comp P
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.smul_def]
        apply IsUnit.mul
        · exact IsLocalization.map_units S
            (⟨P.jacobian, 1, by simp only [pow_one]⟩ : Submonoid.powers P.jacobian)
        · exact Q₀.jacobian_isUnit }
  -- Standard smoothness supplies flatness and finite presentation (and hence
  -- finite type). We do not need to compute the relative dimension here.
  letI : Algebra.IsStandardSmooth R S := Q.isStandardSmooth
  letI : Nontrivial S := by
    let g' : S →ₐ[R] K := IsLocalization.Away.liftAlgHom P.jacobian
      (f := g) (isUnit_iff_ne_zero.mpr hg)
    exact RingHom.domain_nontrivial g'.toRingHom
  letI : Algebra.FiniteType R S := Algebra.FiniteType.of_finitePresentation
  -- Compose the generic lift with the canonical map from the unlocalized algebra.
  let h := algHomAlgebraicClosureFractionRing R S
  let h₀ : S₀ →ₐ[R] AlgebraicClosure (FractionRing R) :=
    h.comp (IsScalarTower.toAlgHom R S₀ S)
  refine ⟨fun i => h₀ (P.val i), fun j => ?_⟩
  rw [← MvPolynomial.comp_aeval_apply, P.aeval_val_relation, map_zero]

#print axioms bot_mem_of_isOpen_nonempty
#print axioms algebraMap_injective_of_flat_finitePresentation
#print axioms algebraMap_injective_of_flat
#print axioms algHomAlgebraicClosureFractionRing
#print axioms algebraMap_injective_algebraicClosureFractionRing
#print axioms exists_aeval_relation_eq_zero_of_jacobian_ne_zero

end Zpd.FzpdM2.RegularZero
