import Research.Zpd.Dim8Local
import Research.Zpd.Dim8SimpleSeparable
import Research.Zpd.Dim8Transport

/-!
# The simple eight-dimensional case of Theorem `thm:main-census`

We prove that an eight-dimensional finite-dimensional simple zpd algebra
which is not two-sided zpd is of the form `Q_D = M₂(D)` for a purely
inseparable quadratic field extension `D/F`.  This is the simple-algebra
branch of the main census and uses only Wedderburn--Artin, the fact that a
two-dimensional division algebra over a field is commutative, and
Proposition `prop:simple` (`ZpdSep.paper_prop_simple_twoSided_iff`).
-/

open scoped TensorProduct

set_option linter.unusedSectionVars false

namespace Zpd
namespace Dim8Main

universe u v

noncomputable section

/-- The algebra `M₁(D)` of `1 × 1` matrices over `D` is `F`-algebra
isomorphic to `D`. -/
def matrix1AlgEquiv (F D : Type*) [CommSemiring F] [Semiring D] [Algebra F D] :
    Matrix (Fin 1) (Fin 1) D ≃ₐ[F] D := by
  refine AlgEquiv.ofBijective
    { toFun := fun M => M 0 0
      map_one' := by
        show (1 : Matrix (Fin 1) (Fin 1) D) 0 0 = 1
        rw [Matrix.one_apply]
        simp only [if_true]
      map_mul' := by
        intro M N
        simp [Matrix.mul_apply]
      map_zero' := by
        show (0 : Matrix (Fin 1) (Fin 1) D) 0 0 = 0
        rw [Matrix.zero_apply]
      map_add' := by
        intro M N
        show (M + N) 0 0 = M 0 0 + N 0 0
        rw [Matrix.add_apply]
      commutes' := by
        intro r
        show algebraMap F (Matrix (Fin 1) (Fin 1) D) r 0 0 = algebraMap F D r
        rw [Matrix.algebraMap_matrix_apply]
        simp only [if_true] } ?_
  constructor
  · intro M N hMN
    ext i j
    fin_cases i
    fin_cases j
    exact hMN
  · intro d
    exact ⟨Matrix.of fun _ _ => d, rfl⟩

/-- A two-dimensional finite-dimensional division `F`-algebra is commutative. -/
lemma division_comm_of_finrank_two {F D : Type*} [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] (hD : Module.finrank F D = 2) :
    ∀ x y : D, x * y = y * x := by
  classical
  -- Any element outside the scalars generates `D` as an `F`-vector space.
  have hspan : ∀ x : D, x ∉ Set.range (algebraMap F D) →
      ∀ y : D, ∃ r s : F, y = algebraMap F D r + algebraMap F D s * x := by
    intro x hx y
    let φ : (Fin 2 → F) →ₗ[F] D :=
      { toFun := fun c => algebraMap F D (c 0) + algebraMap F D (c 1) * x
        map_add' := by
          intro a b
          simp only [Pi.add_apply, map_add, add_mul, mul_add]
          abel
        map_smul' := by
          intro r a
          calc
            algebraMap F D (r * a 0) + algebraMap F D (r * a 1) * x
                = algebraMap F D r * algebraMap F D (a 0)
                    + (algebraMap F D r * algebraMap F D (a 1)) * x := by
                  rw [map_mul, map_mul]
            _ = algebraMap F D r * algebraMap F D (a 0)
                    + algebraMap F D r * (algebraMap F D (a 1) * x) := by
                  rw [mul_assoc]
            _ = algebraMap F D r *
                    (algebraMap F D (a 0) + algebraMap F D (a 1) * x) := by
                  rw [mul_add]
            _ = r • (algebraMap F D (a 0) + algebraMap F D (a 1) * x) :=
                  (Algebra.smul_def r _).symm }
    have hinj : Function.Injective φ := by
      intro a b hab
      have hsub : φ (a - b) = 0 := by
        rw [map_sub, hab, sub_self]
      change algebraMap F D ((a - b) 0) +
        algebraMap F D ((a - b) 1) * x = 0 at hsub
      have h1 : (a - b) 1 = 0 := by
        by_contra hne
        have hcoef : algebraMap F D ((a - b) 1) ≠ 0 := by
          intro h0
          apply hne
          apply FaithfulSMul.algebraMap_injective F D
          rw [h0, map_zero]
        have hxeq : x = algebraMap F D (-((a - b) 0 * ((a - b) 1)⁻¹)) := by
          have hmul : algebraMap F D ((a - b) 1) * x =
              - algebraMap F D ((a - b) 0) := by
            calc
              algebraMap F D ((a - b) 1) * x =
                  (algebraMap F D ((a - b) 0) +
                    algebraMap F D ((a - b) 1) * x) -
                    algebraMap F D ((a - b) 0) := by abel
              _ = - algebraMap F D ((a - b) 0) := by rw [hsub, zero_sub]
          have hneg : - algebraMap F D ((a - b) 0) =
              algebraMap F D (-((a - b) 0)) := by rw [map_neg]
          calc
            x = (algebraMap F D ((a - b) 1))⁻¹ *
                  (algebraMap F D ((a - b) 1) * x) := by
                rw [← mul_assoc, inv_mul_cancel₀ hcoef, one_mul]
            _ = (algebraMap F D ((a - b) 1))⁻¹ *
                  (- algebraMap F D ((a - b) 0)) := by rw [hmul]
            _ = (algebraMap F D ((a - b) 1))⁻¹ *
                  algebraMap F D (-((a - b) 0)) := by rw [hneg]
            _ = algebraMap F D (-((a - b) 0 * ((a - b) 1)⁻¹)) := by
                rw [← map_inv₀]
                rw [Algebra.commutes ((a - b) 1)⁻¹ (algebraMap F D (-((a - b) 0)))]
                rw [← map_mul]
                simp only [neg_mul]
        exact hx ⟨_, hxeq.symm⟩
      have h0 : (a - b) 0 = 0 := by
        rw [h1] at hsub
        have h0a : algebraMap F D ((a - b) 0) = 0 := by simpa using hsub
        exact FaithfulSMul.algebraMap_injective F D (by
          simpa only [map_zero] using h0a)
      have hzero : a - b = 0 := by
        funext i
        fin_cases i
        · exact h0
        · exact h1
      exact sub_eq_zero.mp hzero
    have hdom : Module.finrank F (Fin 2 → F) = 2 := by
      rw [Module.finrank_fintype_fun_eq_card]
      exact Fintype.card_fin 2
    have hsurj : Function.Surjective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hdom, hD])).mp hinj
    obtain ⟨c, hc⟩ := hsurj y
    refine ⟨c 0, c 1, ?_⟩
    rw [← hc]
    change algebraMap F D (c 0) + algebraMap F D (c 1) * x =
      algebraMap F D (c 0) + algebraMap F D (c 1) * x
    rfl
  -- Every element lies in the commutative subalgebra `F[x]`.
  intro x y
  by_cases hx : x ∈ Set.range (algebraMap F D)
  · obtain ⟨r, rfl⟩ := hx
    exact (Algebra.commutes r y)
  · let A0 : Subalgebra F D := Algebra.adjoin F {x}
    have hxmem : x ∈ A0 := Algebra.subset_adjoin (Set.mem_singleton x)
    have hmem : ∀ z : D, z ∈ A0 := by
      intro z
      obtain ⟨r, s, rfl⟩ := hspan x hx z
      exact A0.add_mem (A0.algebraMap_mem r) (A0.mul_mem (A0.algebraMap_mem s) hxmem)
    have hy : y ∈ A0 := hmem y
    have hx' : x ∈ A0 := hxmem
    haveI : IsMulCommutative A0 := Algebra.isMulCommutative_adjoin_singleton (R := F) x
    have h := congrArg Subtype.val (mul_comm' (⟨x, hx'⟩ : A0) (⟨y, hy⟩ : A0))
    exact h

/-- The simple eight-dimensional branch of the main census. -/
theorem simple_dim8_census {F : Type u} {A : Type v} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsSimpleRing A]
    (hdim : Module.finrank F A = 8)
    (hzpd : IsZPDAlgebra (K := F) (A := A))
    (hnot2 : ¬ IsTwoSidedZPDAlgebra (K := F) (A := A)) :
    ∃ (D : Type v) (hD : Field D) (hA : Algebra F D),
      letI := hD
      letI := hA
      Algebra.IsQuadraticExtension F D ∧ IsPurelyInseparable F D ∧
        Nonempty (A ≃ₐ[F] Matrix (Fin 2) (Fin 2) D) := by
  classical
  haveI : Module.Finite F A := inferInstance
  haveI : IsArtinianRing A := IsArtinianRing.of_finite F A
  obtain ⟨n, hn, D, hDR, hDalg, hDfin, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
  have hfr := e.toLinearEquiv.finrank_eq
  have hmatrix : Module.finrank F (Matrix (Fin n) (Fin n) D) =
      n * n * Module.finrank F D := by
    rw [Module.finrank_matrix]
    simp [Fintype.card_fin]
  have hprod : n * n * Module.finrank F D = 8 := by
    rw [hdim, hmatrix] at hfr
    exact hfr.symm
  have hDpos : 0 < Module.finrank F D := Module.finrank_pos
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnle : n ≤ 2 := by
    by_contra hle
    have hn3 : 2 < n := Nat.lt_of_not_le hle
    have h9 : 9 ≤ n * n := by
      have h3 : 3 ≤ n := hn3
      calc 9 = 3 * 3 := by norm_num
        _ ≤ n * n := Nat.mul_le_mul h3 h3
    have hle8 : n * n ≤ 8 := by
      have hd1 : 1 ≤ Module.finrank F D := hDpos
      have := Nat.mul_le_mul_left (n * n) hd1
      simp only [Nat.mul_one] at this
      exact this.trans_eq hprod
    have h98 : (9 : ℕ) ≤ 8 := le_trans h9 hle8
    exact absurd h98 (by norm_num)
  have hnd1 : 1 ≤ Module.finrank F D := hDpos
  -- `n` is either 1 or 2.
  have hn_cases : n = 1 ∨ n = 2 := by
    interval_cases n <;> simp_all
  rcases hn_cases with rfl | rfl
  · -- `n = 1`: `A` is a division algebra, hence local zpd, hence `F`.
    have hD7 : Module.finrank F D = 8 := by
      simpa using hprod
    have e1 : A ≃ₐ[F] D := e.trans (matrix1AlgEquiv F D)
    have hzpdD : IsZPDAlgebra (K := F) (A := D) :=
      (Dim8Aux.isZPDAlgebra_congr_algEquiv e1).mp hzpd
    haveI : IsLocalRing D :=
      IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a =>
        if h : a = 0 then Or.inr (by rw [h, sub_zero]; exact isUnit_one)
        else Or.inl (isUnit_iff_ne_zero.mpr h)
    obtain ⟨eD⟩ := PaperDim8.lem_local_zpd (F := F) (A := D) hzpdD
    have hfr1 : Module.finrank F D = Module.finrank F F := eD.toLinearEquiv.finrank_eq
    have hfrF : Module.finrank F F = 1 := Module.finrank_self F
    rw [hfrF] at hfr1
    have : Module.finrank F D = 1 := hfr1
    rw [this] at hD7
    exact absurd hD7 (by norm_num)
  · -- `n = 2`: `D` is a two-dimensional division algebra, hence a quadratic field.
    have hD2 : Module.finrank F D = 2 := by
      have h4 : 4 * Module.finrank F D = 8 := by simpa using hprod
      have h42 : 4 * Module.finrank F D = 4 * 2 := by norm_num at h4 ⊢; exact h4
      exact Nat.mul_left_cancel (by norm_num) h42
    have hcomm : ∀ x y : D, x * y = y * x :=
      division_comm_of_finrank_two (F := F) (D := D) hD2
    letI : CommRing D := { (inferInstance : Ring D) with mul_comm := hcomm }
    letI hfield : Field D := Field.ofIsUnitOrEqZero fun x => by
      by_cases hx : x = 0
      · exact Or.inr hx
      · exact Or.inl (isUnit_iff_ne_zero.mpr hx)
    haveI hFree : Module.Free F D := Module.Free.of_divisionRing F D
    haveI hQuad : Algebra.IsQuadraticExtension F D := ⟨hD2⟩
    have hnot2D : ¬ IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) := by
      intro h2
      exact hnot2 (Dim8Aux.isTwoSidedZPDAlgebra_of_algEquiv e.symm h2)
    have hnotsep : ¬ Algebra.IsSeparable F D := by
      intro hsep
      exact hnot2D ((ZpdSep.paper_prop_simple_twoSided_iff
        (F := F) (L := D)).mpr hsep)
    have hpure : IsPurelyInseparable F D := by
      rcases quadratic_dichotomy (F := F) (L := D) with hsep | hbranch
      · exact (hnotsep hsep).elim
      · obtain ⟨_, _, _, _, _, _, hpure⟩ := hbranch
        exact hpure
    refine ⟨D, hfield, inferInstance, ?_, hpure, ⟨e⟩⟩
    exact hQuad

end

end Dim8Main
end Zpd
