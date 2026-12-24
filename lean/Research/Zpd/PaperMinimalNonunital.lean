import Research.Zpd.NonunitalPapers
import Research.Zpd.MinimalNonunitalFiltration
import Research.Zpd.MinimalNonunitalGenRank
import Research.Zpd.MinimalNonunitalMatrixSpace
import Research.Zpd.MinimalNonunitalSmallAlgebras
import Research.Zpd.MinimalNonunitalExamples
import Research.Zpd.MinimalNonunitalAffineRank
import Research.Zpd.MinimalNonunitalF
import Research.Zpd.MinimalNonunitalItem10

/-!
# Paper wrapper: `zpd-minimal-nonunital.tex`

Paper-facing declarations for "Minimal Nonunital Matrix Counterexamples and
the `R_n`-Filtration in Zero Product Determined Algebras".
`NonunitalPapers` supplies the definitions `Rn`, `n0`, `gen` and the proofs of
`prop:tensor` and `lem:rank-recall`; `MinimalNonunitalFiltration` and
`MinimalNonunitalGenRank` supply the matrix filtration, threshold, and
generation-number results.  Remaining theorems are recorded in
`results/formalization-status.md`.
-/

open scoped TensorProduct
open Research.Zpd ZpdPapers

namespace Zpd
namespace PaperMinimalNonunital

/-- Proposition `prop:tensor`: tensor-kernel criterion for zpd. -/
theorem paper_prop_tensor {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    IsZPDAlgebra (K := K) (A := A) ↔
      LinearMap.ker (mulMap (K := K) (A := A)) =
        Z2Algebra (K := K) (A := A) := by
  rw [← tensorMul_mulBilin_eq_mulMap]
  exact ZpdPapers.prop_tensor

/-- Lemma `lem:rank-recall`: an element of `K₀` of rank at most `r-1` is
strictly upper triangular. -/
theorem paper_lem_rank_recall (K : Type*) [Field K] (r : ℕ)
    {T : Matrix (Fin r) (Fin r) K}
    (hT : T ∈ ZpdPapers.K0Submodule K r) (hr : T.rank ≤ r - 1) :
    T ∈ ZpdPapers.strictUpperSubmodule K r :=
  ZpdPapers.lemma_rank_recall K r hT hr

/-- Theorem `thm:recall-criterion`: matrix-unit rank formula for `M_n(A)`. -/
theorem paper_thm_recall_criterion {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank K
        (ZpdPapers.kerQuotZ2 (K := K)
          (mulMap (K := K) (A := Matrix (Fin n) (Fin n) A))
          (Z2Algebra (K := K) (A := Matrix (Fin n) (Fin n) A))) =
      n ^ 2 *
        (Module.finrank K (LinearMap.ker (mulMap (K := K) (A := A))) -
          Module.finrank K (ZpdPapers.Rn (K := K) (A := A) n)) :=
  ZpdPapers.rank_criterion (K := K) (A := A) n hn

/-- Theorem `thm:matrix-filtration`: `R_r(M_n(A)) = π⁻¹(M_n(R_{rn}(A)))`. -/
theorem paper_thm_matrix_filtration {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (n r : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) :
    ZpdPapers.Rn (K := K) (A := Matrix (Fin n) (Fin n) A) r =
      Submodule.comap (ZpdPapers.matrixContract (K := K) (A := A) n)
        (ZpdPapers.matrixEntrySubmodule (K := K) (A := A) n
          (ZpdPapers.Rn (K := K) (A := A) (r * n))) :=
  ZpdPapers.matrix_filtration (K := K) (A := A) n r hn hr

/-- Corollary `cor:filtration-threshold`: `n_0(M_n(A)) = ⌈n_0(A)/n⌉`. -/
theorem paper_cor_filtration_threshold {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (n : ℕ) (hn : 2 ≤ n) :
    ZpdPapers.n0 (K := K) (A := Matrix (Fin n) (Fin n) A) =
      ZpdPapers.n0 (K := K) (A := A) ⌈/⌉ n :=
  ZpdPapers.filtration_threshold (K := K) (A := A) n hn

/-- First clause of `thm:matrix-threshold`: `M_n(A)` zpd iff `n ≥ n_0(A)`. -/
theorem paper_thm_matrix_threshold_zpd {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (n : ℕ) (hn : 2 ≤ n) :
    IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) A) ↔
      ZpdPapers.n0 (K := K) (A := A) ≤ n :=
  ZpdPapers.matrix_threshold_zpd (K := K) (A := A) n hn

/-- Matrix zpd criterion used in `thm:matrix-threshold`. -/
theorem paper_matrix_isZPD_iff {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (n : ℕ) (hn : 2 ≤ n) :
    IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) A) ↔
      ZpdPapers.Rn (K := K) (A := A) n =
        LinearMap.ker (mulMap (K := K) (A := A)) :=
  ZpdPapers.matrix_isZPD_iff (K := K) (A := A) n hn

/-- If `A` is zpd then every `M_n(A)`, `n ≥ 2`, is zpd. -/
theorem paper_matrix_isZPD_of_isZPD {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (n : ℕ) (hn : 2 ≤ n)
    (h : IsZPDAlgebra (K := K) (A := A)) :
    IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) A) :=
  ZpdPapers.matrix_isZPD_of_isZPD (K := K) (A := A) n hn h

/-- Theorem `thm:ZpdPapers.gen-rank`: `R_D(A) = ker m_A` for `D ≥ max {2, ZpdPapers.gen(A)}`. -/
theorem paper_thm_gen_rank {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (D : ℕ) (hD : max 2 (ZpdPapers.gen (K := K) (A := A)) ≤ D) :
    ZpdPapers.Rn (K := K) (A := A) D =
      LinearMap.ker (mulMap (K := K) (A := A)) :=
  ZpdPapers.gen_rank (K := K) (A := A) D hD

/-- Corollary `cor:nzero-ZpdPapers.gen`: `n_0(A) ≤ max {2, ZpdPapers.gen(A)}`. -/
theorem paper_cor_nzero_gen {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A] :
    ZpdPapers.n0 (K := K) (A := A) ≤ max 2 (ZpdPapers.gen (K := K) (A := A)) :=
  ZpdPapers.n0_le_max_two_gen (K := K) (A := A)

/-- Corollary `cor:two-ZpdPapers.gen`: two-generated (= at most two) algebras have
`R_2(A) = ker m_A` and `n_0(A) ≤ 2`. -/
theorem paper_cor_two_gen_Rn {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (h : ∃ d : ℕ, d ≤ 2 ∧ ZpdPapers.IsGenBy (K := K) (A := A) d) :
    ZpdPapers.Rn (K := K) (A := A) 2 = LinearMap.ker (mulMap (K := K) (A := A)) ∧
      ZpdPapers.n0 (K := K) (A := A) ≤ 2 :=
  ⟨ZpdPapers.two_gen_Rn_two_eq_ker (K := K) (A := A) h,
   ZpdPapers.two_gen_n0_le_two (K := K) (A := A) h⟩

/-- Corollary `cor:two-ZpdPapers.gen-zpd`: a two-generated algebra has `M_2(A)` zpd. -/
theorem paper_cor_two_gen_zpd {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (h : ∃ d : ℕ, d ≤ 2 ∧ ZpdPapers.IsGenBy (K := K) (A := A) d) :
    IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) A) :=
  ZpdPapers.two_gen_matrix_two_isZPD (K := K) (A := A) h


/-- Iterated matrix threshold: `M_k(M_n(A))` is zpd iff `k n ≥ n_0(A)`
(for `k ≥ 1`, `n ≥ 2`). -/
theorem paper_thm_matrix_threshold_kn {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    IsZPDAlgebra (K := K)
        (A := Matrix (Fin k) (Fin k) (Matrix (Fin n) (Fin n) A)) ↔
      ZpdPapers.n0 (K := K) (A := A) ≤ k * n :=
  ZpdPapers.matrix_matrix_threshold_zpd (K := K) (A := A) n k hn hk

/-- Bundled `thm:matrix-threshold` (threshold, iterated threshold, and the
one-way amplification implication). -/
theorem paper_thm_matrix_threshold {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (n : ℕ) (hn : 2 ≤ n) :
    (IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) A) ↔
        ZpdPapers.n0 (K := K) (A := A) ≤ n) ∧
    (IsZPDAlgebra (K := K) (A := A) →
        IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) A)) ∧
    (∀ k : ℕ, 1 ≤ k →
      (IsZPDAlgebra (K := K)
          (A := Matrix (Fin k) (Fin k) (Matrix (Fin n) (Fin n) A)) ↔
        ZpdPapers.n0 (K := K) (A := A) ≤ k * n)) :=
  ⟨paper_thm_matrix_threshold_zpd n hn,
   fun h => paper_matrix_isZPD_of_isZPD n hn h,
   fun k hk => paper_thm_matrix_threshold_kn n k hn hk⟩

/-- Converse failure for the dual numbers `D = K[ε]/(ε²)`: `n_0(D)=2`, `D` is
not zpd, but every `M_n(D)`, `n ≥ 2`, is zpd. -/
theorem paper_thm_matrix_threshold_dual (K : Type*) [Field K] :
    ZpdPapers.n0 (K := K) (A := DualNumber K) = 2 ∧
    ¬ IsZPDAlgebra (K := K) (A := DualNumber K) ∧
    (∀ n : ℕ, 2 ≤ n →
      IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) (DualNumber K))) := by
  refine ⟨dual_n0_eq_two K, dualNumber_not_isZPDAlgebra K, ?_⟩
  intro n hn
  rw [paper_matrix_isZPD_iff n hn]
  apply le_antisymm (ZpdPapers.Rn_le_ker (K := K) (A := DualNumber K) n)
  rw [tensorMul_mulBilin_eq_mulMap, ← dual_Rn_two_eq_ker K]
  exact ZpdPapers.Rn_mono hn

/-- Converse failure for `N_4 = tK[t]/(t^4)`: `n_0(N_4)=2`, `N_4` is not zpd,
but every `M_n(N_4)`, `n ≥ 2`, is zpd. -/
theorem paper_thm_matrix_threshold_n4 (K : Type*) [Field K] :
    ZpdPapers.n0 (K := K) (A := N4 K) = 2 ∧
    ¬ IsZPDAlgebra (K := K) (A := N4 K) ∧
    (∀ n : ℕ, 2 ≤ n →
      IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) (N4 K))) := by
  refine ⟨N4Proofs.n4_n0_eq_two (K := K), N4Proofs.n4_not_isZPD (K := K), ?_⟩
  intro n hn
  rw [paper_matrix_isZPD_iff n hn]
  apply le_antisymm (ZpdPapers.Rn_le_ker (K := K) (A := N4 K) n)
  rw [tensorMul_mulBilin_eq_mulMap, ← N4Proofs.n4_Rn_two_eq_ker (K := K)]
  exact ZpdPapers.Rn_mono hn


universe u

/-- Theorem `thm:rubei`: de Seguins Pazzis' affine rank theorem (both the
upper bound and the attained lower bound). -/
theorem paper_thm_rubei :
    Zpd.PaperMinimalNonunital.RubeiAffineRankBound.{u} :=
  ⟨Zpd.PaperMinimalNonunital.rubeiUpperBound_proved.{u},
   Zpd.PaperMinimalNonunital.rubei_lower_bound.{u}⟩

/-- Theorem `thm:affine-rank`: `n_0(A) ≥ k` forces `dim A² ≥ C(k+1,2)-1`. -/
theorem paper_thm_affine_rank {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {k : ℕ} (hk : 2 ≤ k) (hn0 : k ≤ ZpdPapers.n0 (K := K) (A := A)) :
    Nat.choose (k + 1) 2 - 1 ≤
      Module.finrank K (LinearMap.range (mulMap (K := K) (A := A))) :=
  affine_rank_lower_bound (K := K) (A := A) hk hn0

/-- Theorem `thm:matrix-space`: the maximal dimension of a matrix subspace
`S ≤ M_w(K)` with `tau(S) ≥ k` is `w² - C(k+1,2) + 1`. -/
theorem paper_thm_matrix_space (K : Type u) [Field K] {w k : ℕ}
    (hk : 1 ≤ k) (hkw : k ≤ w) :
    (∃ S : Submodule K (Matrix (Fin w) (Fin w) K),
      k ≤ Zpd.PaperMinimalNonunital.tau S ∧
        Module.finrank K S = w ^ 2 - (k + 1).choose 2 + 1) ∧
    (∀ S : Submodule K (Matrix (Fin w) (Fin w) K),
      k ≤ Zpd.PaperMinimalNonunital.tau S →
        Module.finrank K S ≤ w ^ 2 - (k + 1).choose 2 + 1) :=
  Zpd.PaperMinimalNonunital.matrix_space_max_of_rubei_bound
    (K := K) paper_thm_rubei.{u} hk hkw

/-- Corollary `cor:min-eight`: over every field, the minimal dimension of an
associative algebra `A` with `A³ = 0` and `M_2(A)` not zpd is 8, attained by
`A_3 = CounterAlgebra K 3`. -/
theorem paper_cor_min_eight (K : Type u) [Field K] :
    (∀ x y z : ZpdPapers.CounterAlgebra K 3, x * y * z = 0) ∧
    Module.finrank K (ZpdPapers.CounterAlgebra K 3) = 8 ∧
    ¬ IsZPDAlgebra (K := K)
      (A := Matrix (Fin 2) (Fin 2) (ZpdPapers.CounterAlgebra K 3)) ∧
    (∀ (A : Type u) [NonUnitalRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A],
      (∀ x y z : A, x * y * z = 0) →
      ¬ IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) A) →
      8 ≤ Module.finrank K A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    exact ZpdPapers.counter_mul_mul_eq_zero K 3 x y z
  · have h := ZpdPapers.TwoStep.thm_two_step_equality K 3 (by norm_num)
    rw [h.2]
  · have h := ZpdPapers.TwoStep.thm_two_step_equality K 3 (by norm_num)
    intro hz
    have hR : ZpdPapers.Rn (K := K) (A := ZpdPapers.CounterAlgebra K 3) 2 =
        LinearMap.ker (mulMap (K := K) (A := ZpdPapers.CounterAlgebra K 3)) :=
      (paper_matrix_isZPD_iff (K := K) (A := ZpdPapers.CounterAlgebra K 3)
        2 (le_refl 2)).mp hz
    have hle : ZpdPapers.n0 (K := K) (A := ZpdPapers.CounterAlgebra K 3) ≤ 2 :=
      (ZpdPapers.Rn_eq_ker_iff_n0_le_fin (K := K)
        (A := ZpdPapers.CounterAlgebra K 3) (n := 2) (Nat.le_succ 1)).mp hR
    rw [h.1] at hle
    exact absurd hle (by norm_num : ¬ (3 : ℕ) ≤ 2)
  · intro A _ _ _ _ _ hA3 hnotz
    have hfin : FiniteDimensional K A := inferInstance
    have hR : ZpdPapers.Rn (K := K) (A := A) 2 ≠
        LinearMap.ker (mulMap (K := K) (A := A)) := by
      intro hR
      apply hnotz
      exact (paper_matrix_isZPD_iff (K := K) (A := A) 2 (le_refl 2)).mpr hR
    have hn0 : 3 ≤ ZpdPapers.n0 (K := K) (A := A) := by
      by_contra hnot
      have hle2 : ZpdPapers.n0 (K := K) (A := A) ≤ 2 :=
        Nat.lt_succ_iff.mp (by
          have hlt : ZpdPapers.n0 (K := K) (A := A) < 3 := Nat.lt_of_not_ge hnot
          simpa only [Nat.succ_eq_add_one] using hlt)
      exact hR ((ZpdPapers.Rn_eq_ker_iff_n0_le_fin (K := K) (A := A)
        (n := 2) (Nat.le_succ 1)).mpr hle2)
    have hbound := ZpdPapers.TwoStep.thm_two_step (K := K) (A := A) hA3
      (by norm_num : 2 ≤ 3) hn0
    have harith : (3 : ℕ) + 3 * (3 + 1) / 2 - 1 = 8 := by norm_num
    rwa [harith] at hbound


/-- Partial `thm:general-bounds`: the universal upper bound `d_min(K) ≤ 8`
and the dimension-≤7 data `n_0(A)=3`, `dim A²≥5` for any counterexample. -/
theorem paper_thm_general_bounds_partial (K : Type u) [Field K] :
    Zpd.MinimalF.dMin K ≤ 8 ∧
    (∀ {A : Type*} [NonUnitalRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A],
      ¬ IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) A) →
      Module.finrank K A ≤ 7 →
      ZpdPapers.n0 (K := K) (A := A) = 3 ∧
        5 ≤ Module.finrank K (LinearMap.range (mulMap (K := K) (A := A)))) := by
  refine ⟨Zpd.MinimalF.dMin_le_eight K, ?_⟩
  intro A _ _ _ _ _ hnot hdim
  exact counterexample_dim_le_seven_data (K := K) (A := A) hnot hdim

/-- Conditional `thm:dmin-eight`: once the dimension-7 structure statement of
`thm:general-bounds` is supplied, the two-generated case and `lem:nilpotent-gen`
give `d_min(K) = 8`. -/
theorem paper_thm_dmin_eight_of_structure (K : Type u) [Field K]
    (hseven : ∀ d : ℕ, Zpd.MinimalF.HasCounterexampleDim K d → 7 ≤ d)
    (hstructure : ∀ C : Zpd.MinimalF.CounterAlg K,
      Module.finrank K C.carrier = 7 → C.IsCounterexample →
        Zpd.MinimalF.IsNilpotentAlg (K := K) (A := C.carrier) ∧
          Module.finrank K (Zpd.MinimalF.powSubmodule (K := K) (A := C.carrier) 2) = 5) :
    Zpd.MinimalF.dMin K = 8 := by
  refine Zpd.MinimalF.dMin_eq_eight_of_general_bounds_structure K hseven hstructure ?_
  intro C hgen hce
  have hBy : ∃ d : ℕ, d ≤ 2 ∧
      ZpdPapers.IsGenBy (K := K) (A := C.carrier) d :=
    ⟨ZpdPapers.gen (K := K) (A := C.carrier), hgen,
      ZpdPapers.isGenBy_gen (K := K) (A := C.carrier)⟩
  exact hce (ZpdPapers.two_gen_matrix_two_isZPD (K := K) (A := C.carrier) hBy)


end PaperMinimalNonunital
end Zpd
