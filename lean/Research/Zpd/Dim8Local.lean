import Research.Zpd.PaperChar2

namespace Zpd
namespace PaperDim8

/-- A local ring has only the idempotents `0` and `1`. -/
lemma local_idempotent_eq_zero_or_one {A : Type*} [Ring A] [IsLocalRing A]
    {e : A} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hmul : e * (1 - e) = 0 := by
    rw [mul_sub, mul_one, he.eq, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
  · right
    have h1 : (1 : A) - e = 0 := (IsUnit.mul_right_eq_zero hu).mp hmul
    exact (sub_eq_zero.mp h1).symm
  · left
    exact (IsUnit.mul_left_eq_zero hu).mp hmul

/-- Lemma `lem:local-zpd`: a finite-dimensional local unital zpd `F`-algebra is `F`. -/
theorem lem_local_zpd {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsLocalRing A]
    (hzpd : IsZPDAlgebra (K := F) (A := A)) :
    Nonempty (A ≃ₐ[F] F) := by
  have hgen : GeneratedByIdempotents (K := F) (A := A) :=
    (Zpd.PaperChar2.paper_thm_227 (F := F) (A := A)).mp hzpd
  have hle : Algebra.adjoin F {e : A | IsIdempotentElem e} ≤ (Algebra.ofId F A).range := by
    rw [Algebra.adjoin_le_iff]
    intro e he
    rcases local_idempotent_eq_zero_or_one he with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨1, map_one _⟩
  have hrange_top : (Algebra.ofId F A).range = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin F {e : A | IsIdempotentElem e} := by
      rw [hgen]
      exact Algebra.mem_top
    exact hle hx
  have hsurj : Function.Surjective (Algebra.ofId F A) :=
    (AlgHom.range_eq_top _).mp hrange_top
  have hinj : Function.Injective (Algebra.ofId F A) := by
    intro x y hxy
    have h : algebraMap F A (x - y) = 0 := by
      have h' : (Algebra.ofId F A x : A) = Algebra.ofId F A y := hxy
      change algebraMap F A x = algebraMap F A y at h'
      rw [map_sub, h', sub_self]
    by_contra hne
    have hne' : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hunit : IsUnit (x - y) := isUnit_iff_ne_zero.mpr hne'
    have hunit0 : IsUnit (0 : A) := by
      rw [← h]
      exact hunit.map (algebraMap F A)
    have : Nontrivial A := inferInstance
    exact not_isUnit_zero hunit0
  have hbij : Function.Bijective (Algebra.ofId F A) := ⟨hinj, hsurj⟩
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId F A) hbij).symm⟩

/-- The dual numbers `F[ε]/(ε²)` form a local ring. -/
instance dualNumber_isLocalRing (F : Type*) [Field F] : IsLocalRing (DualNumber F) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  by_cases hx : x.fst = 0
  · right
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have h1 : (1 - x).fst = 1 := by
      rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one, hx, sub_zero]
    rw [h1]
    exact isUnit_one
  · left
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact isUnit_iff_ne_zero.mpr hx

/-- `F[ε]/(ε²)` is not zpd: it is local and two-dimensional, so `lem:local-zpd`
would force it to be one-dimensional. -/
theorem dualNumber_not_isZPDAlgebra (F : Type*) [Field F] :
    ¬ IsZPDAlgebra (K := F) (A := DualNumber F) := by
  intro hz
  have hfin : FiniteDimensional F (DualNumber F) := by
    change FiniteDimensional F (F × F)
    infer_instance
  letI : FiniteDimensional F (DualNumber F) := hfin
  obtain ⟨e⟩ := lem_local_zpd (F := F) (A := DualNumber F) hz
  have hfr : Module.finrank F (DualNumber F) = Module.finrank F F :=
    e.toLinearEquiv.finrank_eq
  have h2 : Module.finrank F (DualNumber F) = 2 := by
    change Module.finrank F (F × F) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  have h1 : Module.finrank F F = 1 := Module.finrank_self F
  rw [h2, h1] at hfr
  exact Nat.one_ne_zero (Nat.succ.inj hfr)

end PaperDim8
end Zpd
