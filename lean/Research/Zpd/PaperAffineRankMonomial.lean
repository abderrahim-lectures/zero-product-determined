import Research.Zpd.AffineRankMonomialLowerStatements
import Research.Zpd.AffineRankMonomialBorder
import Research.Zpd.AffineRankMonomialCodim2
import Research.Zpd.AffineRankMonomialF2
import Research.Zpd.AffineRankMonomialNoBorder7
import Research.Zpd.AffineRankMonomialCover11
import Research.Zpd.AffineRankMonomialUpper
import Research.Zpd.AffineRankMonomialFibre
import Research.Zpd.AffineRankMonomialStratum0KSpace
import Research.Zpd.AffineRankMonomialS2Final

/-!
# Paper-facing wrapper for `papers/zpd-affine-rank-monomial.tex`

This module records the exact Lean statements of the eighteen labelled
lemmas, propositions and theorems of
`papers/zpd-affine-rank-monomial.tex`, gives the proofs available in the
repository / current swarm for the completed items (one item, `lem:border`,
is shown to be false as stated and replaced by its true part plus the
corrected `lem:no-border-hit`), and states the conditional assemblies for
the remaining upper-bound items.

The eighteen items and their Lean statements:

1.  `lem:kernel-model`      -> `PaperKernelModelStatement K` / `paper_lem_kernel_model`
2.  `lem:free-coords`       -> `PaperFreeCoordsStatement K` / `paper_lem_free_coords`
3.  `lem:lower-40`          -> `PaperLower40Statement K` / `paper_lem_lower_40`
4.  `lem:lower-41`          -> `PaperLower41Statement K` / `paper_lem_lower_41`
5.  `lem:rankone`           -> `PaperRankOneStatement K` / `paper_lem_rankone`
6.  `lem:rankone-V`         -> `PaperRankOneVStatement K` / `paper_lem_rankone_V`
7.  `lem:codim2`            -> `PaperCodim2Statement K`
8.  `lem:cover11`           -> `PaperCover11Statement K`
9.  `thm:upper41`           -> `PaperUpper41Statement K` / `paper_upper41_of_codim2_cover11`
10. `lem:border`            -> `PaperBorderStatement K` / `paper_lem_border_false`
11. `lem:no-border-hit`     -> `PaperNoBorderHitStatement` / `paper_no_border_hit`
12. `lem:s0-reduction`      -> `PaperS0ReductionStatement`
13. `prop:monomial-s0`      -> `PaperPropS0Statement`
14. `prop:monomial-s1`      -> `PaperPropS1Statement`
15. `lem:compression`       -> `PaperCompressionStatement`
16. `prop:monomial-s2`      -> `PaperPropS2Statement`
17. `thm:f2-upper`          -> `PaperF2UpperStatement` / `paper_f2_upper_of_strata`
18. `thm:monomial-main`     -> `PaperMonomialMainAt K` / `paper_monomial_main_of_bounds`

No unfinished proofs, new axioms, unsafe declarations, kernel-bypassing
decision procedures or unreduced closing automation are used.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

/-! ## Items 1 and 2: kernel model and free coordinates -/

/-- Item 1, `lem:kernel-model`: the multiplication kernel is the direct sum of
the `20`-dimensional block `K_S` and the `24`-dimensional free border, with
total dimension `44`, and its description by the five convolution equations. -/
def PaperKernelModelStatement (K : Type*) [Field K] : Prop :=
  Module.finrank K (KSpace K) = 20 ∧
    Module.finrank K (borderU K) = 24 ∧
    Module.finrank K (Vmon K) = 44 ∧
    (∀ M : Mat7 K, M ∈ Vmon K ↔ topLeftLin K M ∈ KSpace K) ∧
    (∀ M : Mat7 K, M ∈ Vmon K ↔
      ∀ k : Fin 5,
        (∑ i : Fin 5, ∑ j : Fin 5,
          if (i : ℕ) + (j : ℕ) = (k : ℕ) then
            topLeftLin K M i j else 0) = 0)

theorem paper_lem_kernel_model (K : Type*) [Field K] :
    PaperKernelModelStatement K :=
  lem_kernel_model K

/-- Item 2, `lem:free-coords`: in characteristic two the twenty entries
`c_{ij}` (`1 ≤ j ≤ 4`) are free, the first column is given by (2.3), and
`K_S` is linearly equivalent to `K^{20}`. -/
def PaperFreeCoordsStatement (K : Type*) [Field K] [CharP K 2] : Prop :=
  (∀ C : Mat5 K, C ∈ KSpace K →
    C 0 0 = 0 ∧
      C 1 0 = C 0 1 ∧
      C 2 0 = C 0 2 + C 1 1 ∧
      C 3 0 = C 0 3 + C 1 2 + C 2 1 ∧
      C 4 0 = C 0 4 + C 1 3 + C 2 2 + C 3 1) ∧
    (∀ f : Fin 5 → Fin 4 → K, freeMat K f ∈ KSpace K) ∧
    (∀ C : Mat5 K, C ∈ KSpace K → freeMat K (freeEntries C) = C) ∧
    Nonempty (KSpace K ≃ₗ[K] (Fin 20 → K))

theorem paper_lem_free_coords (K : Type*) [Field K] [CharP K 2] :
    PaperFreeCoordsStatement K :=
  lem_free_coords K

/-! ## Items 3 and 4: lower bounds `40` and `41` -/

/-- Item 3, `lem:lower-40`: over any characteristic-two field,
`m_K(A) ≥ 40`. -/
def PaperLower40Statement (K : Type*) [Field K] [CharP K 2] : Prop :=
  40 ≤ mMonomial K

theorem paper_lem_lower_40 (K : Type*) [Field K] [CharP K 2] :
    PaperLower40Statement K :=
  lem_lower_40 (K := K)

/-- Item 4, `lem:lower-41`: over a characteristic-two field containing an
element `e ∉ {0,1}`, `m_K(A) ≥ 41`. -/
def PaperLower41Statement (K : Type*) [Field K] [CharP K 2] : Prop :=
  (∃ e : K, e ≠ 0 ∧ e ≠ 1) → 41 ≤ mMonomial K

theorem paper_lem_lower_41 (K : Type*) [Field K] [CharP K 2] :
    PaperLower41Statement K := by
  intro h
  rcases h with ⟨e, he0, he1⟩
  exact lem_lower_41 (K := K) he0 he1

/-! ## Items 5 and 6: rank-one spans -/

/-- Item 5, `lem:rankone`: `K^{(1)}` is the `10`-dimensional coordinate
subspace on the positions `i + j ≥ 5`, i.e. `lowerKS K`. -/
def PaperRankOneStatement (K : Type*) [Field K] : Prop :=
  KOne K = lowerKS K ∧ Module.finrank K (KOne K) = 10

theorem paper_lem_rankone (K : Type*) [Field K] :
    PaperRankOneStatement K :=
  lem_rankone (K := K)

/-- Item 6, `lem:rankone-V`: the rank-one span in `V_K` is
`U ⊕ K^{(1)} = borderUInV K ⊔ embKOneInV K`. -/
def PaperRankOneVStatement (K : Type*) [Field K] : Prop :=
  VOne K = borderUInV K ⊔ embKOneInV K

theorem paper_lem_rankone_V (K : Type*) [Field K] :
    PaperRankOneVStatement K :=
  lem_rankone_V (K := K)

/-! ## Items 7 and 8: codimension-two criterion and covering statement -/

/-- Item 7, `lem:codim2`: over any field, there is an avoiding affine flat
of dimension at least `42` iff there is a nonzero functional on `K_S` killing
`K^{(1)}` with `dim D_1(σ) ≤ 42`. -/
def PaperCodim2Statement (K : Type*) [Field K] : Prop :=
  HasAvoidingDim42 K ↔ ExistsGoodSigma K

/-- Item 8, `lem:cover11`: over a characteristic-two field, every nonzero
functional killing `K^{(1)}` has `span S_σ = K_S` and `dim D_1(σ) = 43`. -/
def PaperCover11Statement (K : Type*) [Field K] [CharP K 2] : Prop :=
  Cover11Statement K

/-- Item 8 (`lem:cover11`) is discharged by the compiled repository module
`Research.Zpd.AffineRankMonomialCover11` (span certificate plus dimension
computation). -/
theorem paper_lem_cover11 (K : Type*) [Field K] [CharP K 2] :
    PaperCover11Statement K :=
  cover11_statement (K := K)

/-! ## Item 9: `thm:upper41` -/

/-- Item 9, `thm:upper41`: over every characteristic-two field,
`m_K(A) ≤ 41`. -/
def PaperUpper41Statement (K : Type*) [Field K] [CharP K 2] : Prop :=
  mMonomial K ≤ 41

/-- An affine subspace whose direction has dimension `r + 1` is nonempty. -/
lemma nonempty_affine_of_direction_dim_succ {K : Type*} [Field K] {m n : ℕ}
    (S : AffineSubspace K (Matrix (Fin m) (Fin n) K)) {r : ℕ}
    (hd : Module.finrank K S.direction = r + 1) :
    (↑S : Set (Matrix (Fin m) (Fin n) K)).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : (↑S : Set (Matrix (Fin m) (Fin n) K)).Subsingleton := by
    rw [hne]
    exact Set.subsingleton_empty
  have hdir : S.direction = ⊥ := (AffineSubspace.direction_eq_bot_iff).mpr hsub
  have h0 : Module.finrank K S.direction = 0 := by
    rw [hdir]
    exact finrank_bot K _
  rw [h0] at hd
  exact Nat.succ_ne_zero r hd.symm

/-- Conditional proof of Item 9 (`thm:upper41`) from Item 7 (`lem:codim2`) and
Item 8 (`lem:cover11`), at a fixed field `K`. -/
theorem paper_upper41_of_codim2_cover11 (K : Type*) [Field K] [CharP K 2]
    (hcodim : PaperCodim2Statement K) (hcover : PaperCover11Statement K) :
    PaperUpper41Statement K := by
  unfold PaperUpper41Statement mMonomial
  apply mValue_le_of_no_dim42 (Vmon K) (finrank_Vmon (K := K))
  intro S hSV hdim hav
  have hne : (↑S : Set (Mat7 K)).Nonempty :=
    nonempty_affine_of_direction_dim_succ S (by rw [hdim])
  have hA : HasAvoidingDim42 K := by
    refine ⟨S, hSV, hne, ?_, hav⟩
    rw [hdim]
  rcases hcodim.mp hA with ⟨σ, hσne, hkill, hDle⟩
  have h43 : Module.finrank K (D1 σ) = 43 := (hcover σ hσne hkill).2
  rw [h43] at hDle
  exact (Nat.not_succ_le_self 42) hDle

/-- Item 9 (`thm:upper41`) from Item 7 (`lem:codim2`) alone: Item 8 is
discharged by `paper_lem_cover11`. -/
theorem paper_upper41_of_codim2 (K : Type*) [Field K] [CharP K 2]
    (hcodim : PaperCodim2Statement K) :
    PaperUpper41Statement K :=
  paper_upper41_of_codim2_cover11 K hcodim (paper_lem_cover11 K)

/-! ## Item 10: `lem:border` (false as stated) -/

/-- Item 10, `lem:border` as stated in the paper: `U_B` has dimension `14`,
lies in the border, has rank at most two, and every affine subspace of `U` of
codimension at most three meets `U_B`. -/
def PaperBorderStatement (K : Type*) [Field K] : Prop :=
  Module.finrank K (UB K) = 14 ∧
    UB K ≤ borderU K ∧
      (∀ M : Mat7 K, M ∈ UB K → M.rank ≤ 2) ∧
        (∀ T : AffineSubspace K (Mat7 K),
          (↑T : Set (Mat7 K)) ⊆ (↑(borderU K) : Set (Mat7 K)) →
          (↑T : Set (Mat7 K)).Nonempty →
          21 ≤ Module.finrank K T.direction →
          ∃ M ∈ T, M ∈ UB K)

/-- The true first clause of Item 10: `U_B` is a `14`-dimensional subspace of
the border whose matrices have rank at most two. -/
theorem paper_lem_border_first_clause (K : Type*) [Field K] :
    Module.finrank K (UB K) = 14 ∧
      UB K ≤ borderU K ∧
      (∀ M : Mat7 K, M ∈ UB K → M.rank ≤ 2) :=
  ⟨finrank_UB (K := K), UB_le_borderU, fun M hM => UB_rank_le_two hM⟩

/-- Item 10 as stated is false: the affine-intersection clause has the formal
counterexample `border_affine_meets_UB_false`. -/
theorem paper_lem_border_false (K : Type*) [Field K] :
    ¬ PaperBorderStatement K := by
  intro h
  exact border_affine_meets_UB_false K h.2.2.2

/-! ## Item 11: `lem:no-border-hit` (corrected form) -/

/-- The corrected intrinsic statement of Item 11 over `F₂`: every nonempty
affine subspace of the border space of direction dimension at least `21`
contains a matrix of rank at most two. -/
def PaperNoBorderHitStatement : Prop :=
  NoBorderHitF2

/-- Fibre form of Item 11: if the fibre of `π` over `π p` contains a border
point, it contains a matrix of rank at most two. -/
def PaperNoBorderHitFibreStatement : Prop :=
  ∀ (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (p : Vmon F2) (u0 : borderU F2),
    π (borderIncl u0) = π p →
    ∃ M ∈ affineFibre (Vmon F2) π p, M.rank ≤ 2

/-- Item 11 in the paper's exact quotient wording: if `b = π p` lies in the
image of the border under a surjective `π : Vmon → F₂³`, then the fibre over
`b` contains a matrix of rank at most two. -/
def PaperNoBorderHitPaperStatement : Prop :=
  ∀ (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)), Function.Surjective π →
    ∀ (p : Vmon F2) (u0 : borderU F2),
      π (borderIncl u0) = π p →
      ∃ M ∈ affineFibre (Vmon F2) π p, M.rank ≤ 2

theorem paper_no_border_hit_of_intrinsic (hno : PaperNoBorderHitStatement) :
    PaperNoBorderHitFibreStatement := by
  intro π p u0 hb
  exact no_border_hit_fibre hno π p ⟨u0, hb⟩

theorem paper_no_border_hit_paper (hno : PaperNoBorderHitStatement) :
    PaperNoBorderHitPaperStatement := by
  intro π _ p u0 hb
  exact paper_no_border_hit_of_intrinsic hno π p u0 hb

/-- The corrected Item 11 (`lem:no-border-hit`) is discharged by the compiled
module `AffineRankMonomialNoBorder7` (the formalized proof of member `m6`). -/
theorem paper_lem_no_border_hit : PaperNoBorderHitStatement :=
  no_border_hit_F2

theorem paper_lem_no_border_hit_fibre : PaperNoBorderHitFibreStatement :=
  paper_no_border_hit_of_intrinsic paper_lem_no_border_hit

theorem paper_lem_no_border_hit_paper : PaperNoBorderHitPaperStatement :=
  paper_no_border_hit_paper paper_lem_no_border_hit

/-! ## Item 12: `lem:s0-reduction` -/

/-- A functional on `K_S` kills the space `K_Λ`. -/
def KillsKLambda (φ : Module.Dual F2 (KSpace F2)) (Lam : Submodule F2 V5) : Prop :=
  ∀ C : KSpace F2, C ∈ KLambda Lam → φ C = 0

/-- Four functionals of `K_S^*` are the four corners of an affine plane. -/
def AffinePlaneOfFour (a b c d : Module.Dual F2 (KSpace F2)) : Prop :=
  a + b + c + d = 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
    a + b ≠ 0 ∧ a + c ≠ 0 ∧ b + c ≠ 0

/-- The finite-geometry assertion used to finish the `s = 0` stratum: no
affine plane of four functionals on `K_S` covers all three-dimensional
`Λ ≤ F₂^5` (equivalently all `155` spaces `K_Λ`). -/
def NoAffinePlaneCoverStatement : Prop :=
  ∀ a b c d : Module.Dual F2 (KSpace F2),
    AffinePlaneOfFour a b c d →
      ∃ Lam : Submodule F2 V5, Module.finrank F2 Lam = 3 ∧
        ¬ (KillsKLambda a Lam ∨ KillsKLambda b Lam ∨
            KillsKLambda c Lam ∨ KillsKLambda d Lam)

/-- Item 12, `lem:s0-reduction`: an avoiding codimension-three affine flat in
the stratum `s = 0` produces four corners of an affine plane of functionals on
`K_S` covering all three-dimensional `Λ ≤ F₂^5` (equivalently all `155` spaces
`K_Λ`). -/
def PaperS0ReductionStatement : Prop :=
  ∀ S : AffineSubspace F2 (Mat7 F2),
    (↑S : Set (Mat7 F2)) ⊆ (↑(Vmon F2) : Set (Mat7 F2)) →
    (↑S : Set (Mat7 F2)).Nonempty →
    Module.finrank F2 S.direction = 41 →
    borderRank S.direction = 0 →
    AvoidsRankLe2 S →
    ∃ a b c d : Module.Dual F2 (KSpace F2),
      AffinePlaneOfFour a b c d ∧
        ∀ Lam : Submodule F2 V5, Module.finrank F2 Lam = 3 →
          KillsKLambda a Lam ∨ KillsKLambda b Lam ∨
            KillsKLambda c Lam ∨ KillsKLambda d Lam

/-! ## Items 13, 14 and 16: the three stratum exclusions -/

/-- `lem:s0-reduction` together with the finite no-affine-plane-cover
assertion implies Item 13 (`prop:monomial-s0`). -/
theorem stratumExclusion_zero_of_s0Reduction_noCover
    (hs0 : PaperS0ReductionStatement)
    (hcov : NoAffinePlaneCoverStatement) : StratumExclusion 0 := by
  intro S hSV hne hdim hbr hav
  rcases hs0 S hSV hne hdim hbr hav with ⟨a, b, c, d, hcorn, hcover⟩
  rcases hcov a b c d hcorn with ⟨Lam, hLam, hnot⟩
  exact hnot (hcover Lam hLam)

/-- Item 13, `prop:monomial-s0`: every codimension-three affine subspace of
`ker μ_A` in stratum `s = 0` contains a matrix of rank at most two. -/
def PaperPropS0Statement : Prop := StratumExclusion 0

/-- Item 14, `prop:monomial-s1`: the same exclusion in stratum `s = 1`. -/
def PaperPropS1Statement : Prop := StratumExclusion 1

/-- Item 16, `prop:monomial-s2`: the same exclusion in stratum `s = 2`. -/
def PaperPropS2Statement : Prop := StratumExclusion 2

theorem paper_prop_s0_iff_fibre :
    PaperPropS0Statement ↔ FibreStratumExclusion 0 :=
  stratumExclusion_iff_fibre 0

theorem paper_prop_s0_iff_kspace :
    PaperPropS0Statement ↔ KSpaceExclusion0 :=
  stratumExclusion_zero_iff_kspaceExclusion0

theorem paper_prop_s1_iff_fibre :
    PaperPropS1Statement ↔ FibreStratumExclusion 1 :=
  stratumExclusion_iff_fibre 1

theorem paper_prop_s2_iff_fibre :
    PaperPropS2Statement ↔ FibreStratumExclusion 2 :=
  stratumExclusion_iff_fibre 2

/-- Item 16 (`prop:monomial-s2`) over `F₂`, proved unconditionally in
`AffineRankMonomialS2Final` (`stratumExclusion2_proved`). -/
theorem paper_prop_s2 : PaperPropS2Statement :=
  stratumExclusion2_proved

/-- The fibre form of Item 16 over `F₂`. -/
theorem paper_prop_s2_fibre : FibreStratumExclusion 2 :=
  fibreStratumExclusion2_proved

/-! ## Item 15: `lem:compression` -/

/-- Item 15, `lem:compression`: every subspace `W ≤ M_{5×2}(F₂)` of dimension
at most two has its bad-plane set `B(W)` contained in `B(V)` for some 2-plane
`V ≤ F₂^5`. -/
def PaperCompressionStatement : Prop :=
  ∀ W : Submodule F2 (Mat52 F2), Module.finrank F2 W ≤ 2 →
    ∃ V : Submodule F2 V5, IsPlane2 V ∧ BMat W ⊆ BVec V

/-! ## Item 17: `thm:f2-upper` -/

/-- Item 17, `thm:f2-upper`: `m_{F₂}(A) ≤ 40`. -/
def PaperF2UpperStatement : Prop := mMonomial F2 ≤ 40

/-- Conditional proof of Item 17 from the corrected no-border-hit statement
and the three stratum exclusions (Items 11, 13, 14, 16). -/
theorem paper_f2_upper_of_strata
    (hno : PaperNoBorderHitStatement)
    (h0 : PaperPropS0Statement) (h1 : PaperPropS1Statement)
    (h2 : PaperPropS2Statement) :
    PaperF2UpperStatement :=
  mMonomial_f2_le40_of_strata hno h0 h1 h2

/-- The same conditional proof from the fibre forms of the three stratum
exclusions. -/
theorem paper_f2_upper_of_fibre_strata
    (hno : PaperNoBorderHitStatement)
    (h0 : FibreStratumExclusion 0) (h1 : FibreStratumExclusion 1)
    (h2 : FibreStratumExclusion 2) :
    PaperF2UpperStatement := by
  apply mMonomial_f2_le40_of_strata hno
  · exact (stratumExclusion_iff_fibre 0).mpr h0
  · exact (stratumExclusion_iff_fibre 1).mpr h1
  · exact (stratumExclusion_iff_fibre 2).mpr h2

/-- Item 17 with the corrected `lem:no-border-hit` discharged: it remains
conditional only on the three stratum exclusions. -/
theorem paper_f2_upper_of_strata_unconditional
    (h0 : PaperPropS0Statement) (h1 : PaperPropS1Statement)
    (h2 : PaperPropS2Statement) :
    PaperF2UpperStatement :=
  paper_f2_upper_of_strata paper_lem_no_border_hit h0 h1 h2

/-- Item 17 with the already proved `prop:monomial-s2` discharged: it remains
conditional only on `prop:monomial-s0` and `prop:monomial-s1`. -/
theorem paper_f2_upper_of_s0_s1
    (h0 : PaperPropS0Statement) (h1 : PaperPropS1Statement) :
    PaperF2UpperStatement :=
  paper_f2_upper_of_strata_unconditional h0 h1 paper_prop_s2

/-! ## Item 18: `thm:monomial-main` -/

/-- Item 18, non-`F₂` clause: over a characteristic-two field containing an
element different from `0` and `1` (equivalently, not isomorphic to `F₂`),
`m_K(A) = 41`. -/
def PaperMonomialMainAt (K : Type*) [Field K] [CharP K 2] : Prop :=
  (∃ e : K, e ≠ 0 ∧ e ≠ 1) → mMonomial K = 41

/-- Item 18 in the paper's exact wording: over a characteristic-two field `K`,
`m_K(A) = 40` when `K ≅ F₂`, and `m_K(A) = 41` otherwise. -/
def PaperMonomialMainIsoAt (K : Type*) [Field K] [CharP K 2] : Prop :=
  (Nonempty (K ≃+* F2) → mMonomial K = 40) ∧
    (¬ Nonempty (K ≃+* F2) → mMonomial K = 41)

/-- Item 18, `thm:monomial-main`, assembled from the two upper bounds and the
lower bounds.  The `F₂` value is stated separately from the non-`F₂` clause so
that the statement is universe-polymorphic in the field `K`. -/
theorem paper_monomial_main_of_bounds
    (hF2Upper : PaperF2UpperStatement)
    (hUpper41 : ∀ (K : Type u) [Field K] [CharP K 2],
      PaperUpper41Statement K) :
    mMonomial F2 = 40 ∧
      ∀ (K : Type u) [Field K] [CharP K 2], PaperMonomialMainAt K := by
  constructor
  · exact le_antisymm hF2Upper (lem_lower_40 (K := F2))
  · intro K _ _ he
    rcases he with ⟨e, he0, he1⟩
    exact le_antisymm (hUpper41 K) (lem_lower_41 (K := K) he0 he1)

/-- The full conditional assembly of Item 18 at a fixed universe, from the
four remaining named hypotheses (codimension-two criterion, covering statement,
corrected no-border-hit, and the three stratum exclusions). -/
theorem paper_monomial_main_of_all
    (hcodim : ∀ (K : Type u) [Field K], PaperCodim2Statement K)
    (hcover : ∀ (K : Type u) [Field K] [CharP K 2], PaperCover11Statement K)
    (hno : PaperNoBorderHitStatement)
    (h0 : PaperPropS0Statement) (h1 : PaperPropS1Statement)
    (h2 : PaperPropS2Statement) :
    mMonomial F2 = 40 ∧
      ∀ (K : Type u) [Field K] [CharP K 2], PaperMonomialMainAt K :=
  paper_monomial_main_of_bounds
    (paper_f2_upper_of_strata hno h0 h1 h2)
    (fun K _ _ => paper_upper41_of_codim2_cover11 K (hcodim K) (hcover K))

/-- The same full assembly using the fibre forms of the stratum exclusions. -/
theorem paper_monomial_main_of_all_fibre
    (hcodim : ∀ (K : Type u) [Field K], PaperCodim2Statement K)
    (hcover : ∀ (K : Type u) [Field K] [CharP K 2], PaperCover11Statement K)
    (hno : PaperNoBorderHitStatement)
    (h0 : FibreStratumExclusion 0) (h1 : FibreStratumExclusion 1)
    (h2 : FibreStratumExclusion 2) :
    mMonomial F2 = 40 ∧
      ∀ (K : Type u) [Field K] [CharP K 2], PaperMonomialMainAt K :=
  paper_monomial_main_of_bounds
    (paper_f2_upper_of_fibre_strata hno h0 h1 h2)
    (fun K _ _ => paper_upper41_of_codim2_cover11 K (hcodim K) (hcover K))

/-- The final conditional form of Item 18: Item 8 (`lem:cover11`) and Item 11
(`lem:no-border-hit`) are already discharged in the repository, so only Item 7
(`lem:codim2`) and Items 13/14/16 (`prop:monomial-s0/s1/s2`) remain as named
hypotheses. -/
theorem paper_monomial_main_final
    (hcodim : ∀ (K : Type u) [Field K], PaperCodim2Statement K)
    (h0 : PaperPropS0Statement) (h1 : PaperPropS1Statement)
    (h2 : PaperPropS2Statement) :
    mMonomial F2 = 40 ∧
      ∀ (K : Type u) [Field K] [CharP K 2], PaperMonomialMainAt K :=
  paper_monomial_main_of_bounds
    (paper_f2_upper_of_strata_unconditional h0 h1 h2)
    (fun K _ _ => paper_upper41_of_codim2 K (hcodim K))

/-- The same final conditional assembly with `prop:monomial-s2` already
discharged. -/
theorem paper_monomial_main_final_of_s0_s1
    (hcodim : ∀ (K : Type u) [Field K], PaperCodim2Statement K)
    (h0 : PaperPropS0Statement) (h1 : PaperPropS1Statement) :
    mMonomial F2 = 40 ∧
      ∀ (K : Type u) [Field K] [CharP K 2], PaperMonomialMainAt K :=
  paper_monomial_main_final hcodim h0 h1 paper_prop_s2

/-- The same final conditional assembly in the fibre form of the three
stratum exclusions. -/
theorem paper_monomial_main_final_fibre
    (hcodim : ∀ (K : Type u) [Field K], PaperCodim2Statement K)
    (h0 : FibreStratumExclusion 0) (h1 : FibreStratumExclusion 1)
    (h2 : FibreStratumExclusion 2) :
    mMonomial F2 = 40 ∧
      ∀ (K : Type u) [Field K] [CharP K 2], PaperMonomialMainAt K := by
  apply paper_monomial_main_of_bounds (hUpper41 := fun K _ _ =>
    paper_upper41_of_codim2 K (hcodim K))
  apply paper_f2_upper_of_fibre_strata paper_lem_no_border_hit h0 h1 h2

/-- Item 18 in the paper's isomorphism wording, from the two upper bounds.
This uses the ring-isomorphism transfer theorem already compiled in
`Research.Zpd.AffineRankMonomialUpper`. -/
theorem paper_monomial_main_iso_of_bounds
    (hF2Upper : PaperF2UpperStatement)
    (hUpper41 : ∀ (K : Type u) [Field K] [CharP K 2],
      PaperUpper41Statement K) :
    ∀ (K : Type u) [Field K] [CharP K 2], PaperMonomialMainIsoAt K := by
  intro K _ _
  exact thm_monomial_main_of_F2_upper K (hUpper41 K) hF2Upper

end Monomial
end ZpdAffineRank
