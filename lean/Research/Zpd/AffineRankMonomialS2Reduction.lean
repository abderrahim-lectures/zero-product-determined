import Research.Zpd.AffineRankMonomialS2Main
import Research.Zpd.AffineRankMonomialFibre
import Research.Zpd.AffineRankMonomialNoBorder7

/-!
# Reduction of the `s = 2` stratum exclusion to the fibre criterion

This module contains the formal reduction layer for `StratumExclusion 2`
(Proposition `prop:monomial-s2`) in the actual `Mat7`/`Vmon`/`borderU`
definitions:

* transposition preserves `KSpace`, `Vmon`, `borderU`, rank, and the rank-at-most-two
  fibre criterion;
* `FibreStratumExclusion 2` follows from the abstract fibre criterion
  `S2FibreCriterion` together with the existing border-hit theorem
  `no_border_hit_F2`;
* `StratumExclusion 2` follows by `stratumExclusion_iff_fibre`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

namespace ZpdAffineRank
namespace Monomial

open ZpdAffineRank.MonomialS2

/-! ## Transposition symmetry -/

/-- Transposition of a `5 × 5` matrix commutes with the convolution map. -/
lemma convL_transpose (C : Mat5 F2) (k : Fin 5) :
    convL F2 Cᵀ k = convL F2 C k := by
  unfold convL
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (j : ℕ) + (i : ℕ) = (k : ℕ)
  · have h' : (i : ℕ) + (j : ℕ) = (k : ℕ) := by
      rw [Nat.add_comm]
      exact h
    rw [if_pos h, if_pos h']
    rfl
  · have h' : ¬ ((i : ℕ) + (j : ℕ) = (k : ℕ)) := by
      intro hc
      apply h
      rwa [Nat.add_comm] at hc
    rw [if_neg h, if_neg h']

/-- Transposition preserves the top-left block space `KSpace`. -/
lemma kspace_transpose_mem (C : Mat5 F2) :
    Cᵀ ∈ KSpace F2 ↔ C ∈ KSpace F2 := by
  rw [KSpace, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    ext k
    have hk := congrFun h k
    change convL F2 Cᵀ k = 0 at hk
    change convL F2 C k = 0
    rwa [convL_transpose] at hk
  · intro h
    ext k
    have hk := congrFun h k
    change convL F2 C k = 0 at hk
    change convL F2 Cᵀ k = 0
    rwa [convL_transpose]

lemma topLeftLin_transpose (M : Mat7 F2) :
    topLeftLin F2 Mᵀ = (topLeftLin F2 M)ᵀ := by
  ext i j
  rfl

/-- Transposition preserves `Vmon`. -/
lemma vmon_transpose_mem (M : Mat7 F2) :
    Mᵀ ∈ Vmon F2 ↔ M ∈ Vmon F2 := by
  rw [mem_Vmon_iff, mem_Vmon_iff, topLeftLin_transpose]
  exact kspace_transpose_mem (topLeftLin F2 M)

/-- Transposition preserves the border space `borderU`. -/
lemma borderU_transpose_mem (M : Mat7 F2) :
    Mᵀ ∈ borderU F2 ↔ M ∈ borderU F2 := by
  rw [mem_borderU, mem_borderU]
  constructor
  · intro h i j
    have := h j i
    simpa only [Matrix.transpose_apply] using this
  · intro h i j
    have := h j i
    simpa only [Matrix.transpose_apply] using this

/-- Transposition as a linear equivalence of the ambient `7 × 7` matrices. -/
noncomputable def transposeMat7 : Mat7 F2 ≃ₗ[F2] Mat7 F2 where
  toFun M := Mᵀ
  invFun M := Mᵀ
  map_add' M N := by
    ext i j
    rfl
  map_smul' a M := by
    ext i j
    rfl
  left_inv M := by
    ext i j
    rfl
  right_inv M := by
    ext i j
    rfl

/-- Transposition as a linear equivalence of `Vmon F2`. -/
noncomputable def transposeVmon : Vmon F2 ≃ₗ[F2] Vmon F2 where
  toFun M := ⟨M.1ᵀ, (vmon_transpose_mem M.1).mpr M.2⟩
  invFun M := ⟨M.1ᵀ, (vmon_transpose_mem M.1).mpr M.2⟩
  map_add' M N := by
    apply Subtype.ext
    simp only [Matrix.transpose_add]
    rfl
  map_smul' a M := by
    apply Subtype.ext
    simp only [Matrix.transpose_smul]
    rfl
  left_inv M := by
    apply Subtype.ext
    simp only [Matrix.transpose_transpose]
  right_inv M := by
    apply Subtype.ext
    simp only [Matrix.transpose_transpose]

/-- Transposition as a linear equivalence of `borderU F2`. -/
noncomputable def transposeBorderU : borderU F2 ≃ₗ[F2] borderU F2 where
  toFun B := ⟨B.1ᵀ, (borderU_transpose_mem B.1).mpr B.2⟩
  invFun B := ⟨B.1ᵀ, (borderU_transpose_mem B.1).mpr B.2⟩
  map_add' B C := by
    apply Subtype.ext
    simp only [Matrix.transpose_add]
    rfl
  map_smul' a B := by
    apply Subtype.ext
    simp only [Matrix.transpose_smul]
    rfl
  left_inv B := by
    apply Subtype.ext
    simp only [Matrix.transpose_transpose]
  right_inv B := by
    apply Subtype.ext
    simp only [Matrix.transpose_transpose]

lemma transposeVmon_borderInVmon (B : borderU F2) :
    transposeVmon (borderInVmon B) = borderInVmon (transposeBorderU B) := by
  apply Subtype.ext
  rfl

lemma rank_transposeVmon (M : Vmon F2) :
    (transposeVmon M).1.rank = M.1.rank := by
  change M.1ᵀ.rank = M.1.rank
  exact Matrix.rank_transpose M.1

/-! ## Fibre criterion and its transpose symmetry -/

/-- The abstract `s = 2` fibre criterion: every nonempty affine fibre over a
value outside the border image in a codimension-three map of border rank two
contains a rank-at-most-two point. -/
def S2FibreCriterion : Prop :=
  ∀ (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2),
    Module.finrank F2 (LinearMap.range (φ.comp borderInVmon)) = 2 →
    b ∉ LinearMap.range (φ.comp borderInVmon) →
    (∃ z : Vmon F2, φ z = b) →
    ∃ z : Vmon F2, φ z = b ∧ z.1.rank ≤ 2

/-- Conjugating a map by transposition preserves the fibre rank-at-most-two
criterion. -/
lemma fibreCriterion_transpose (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (b : Fin 3 → F2) :
    (∃ z : Vmon F2, (φ.comp transposeVmon.toLinearMap) z = b ∧ z.1.rank ≤ 2) ↔
      (∃ z : Vmon F2, φ z = b ∧ z.1.rank ≤ 2) := by
  constructor
  · rintro ⟨z, hz, hrank⟩
    refine ⟨transposeVmon z, ?_, ?_⟩
    · have hz' : φ (transposeVmon z) = (φ.comp transposeVmon.toLinearMap) z := rfl
      rw [hz']
      exact hz
    · rw [rank_transposeVmon]
      exact hrank
  · rintro ⟨z, hz, hrank⟩
    refine ⟨transposeVmon z, ?_, ?_⟩
    · change φ (transposeVmon (transposeVmon z)) = b
      rw [show transposeVmon (transposeVmon z) = z from
        transposeVmon.left_inv z]
      exact hz
    · rw [rank_transposeVmon]
      exact hrank

lemma finrank_border_range_transpose (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    LinearMap.range ((φ.comp transposeVmon.toLinearMap).comp borderInVmon) =
      LinearMap.range (φ.comp borderInVmon) := by
  ext y
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨transposeBorderU B, ?_⟩
    change φ (borderInVmon (transposeBorderU B)) = y
    rw [← transposeVmon_borderInVmon B]
    exact hB
  · rintro ⟨B, hB⟩
    refine ⟨transposeBorderU B, ?_⟩
    change φ (transposeVmon (borderInVmon (transposeBorderU B))) = y
    rw [transposeVmon_borderInVmon]
    change φ (transposeVmon (transposeVmon (borderInVmon B))) = y
    rw [show transposeVmon (transposeVmon (borderInVmon B)) = borderInVmon B from
      transposeVmon.left_inv (borderInVmon B)]
    exact hB

lemma mem_range_transpose_iff (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (b : Fin 3 → F2) :
    b ∈ LinearMap.range ((φ.comp transposeVmon.toLinearMap).comp borderInVmon) ↔
      b ∈ LinearMap.range (φ.comp borderInVmon) := by
  rw [finrank_border_range_transpose]

lemma fibreCriterion_transpose_conj (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (b : Fin 3 → F2) :
    (∃ z : Vmon F2, (φ.comp transposeVmon.toLinearMap) z = b) ↔
      (∃ z : Vmon F2, φ z = b) := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨transposeVmon z, hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨transposeVmon z, by
      change φ (transposeVmon (transposeVmon z)) = b
      rw [show transposeVmon (transposeVmon z) = z from
        transposeVmon.left_inv z]
      exact hz⟩

lemma comp_transposeVmon_comp_transposeVmon
    (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    (φ.comp transposeVmon.toLinearMap).comp transposeVmon.toLinearMap = φ := by
  apply LinearMap.ext
  intro z
  change φ (transposeVmon (transposeVmon z)) = φ z
  rw [show transposeVmon (transposeVmon z) = z from transposeVmon.left_inv z]

/-- `S2FibreCriterion` is invariant under conjugating all maps by
transposition. -/
lemma s2FibreCriterion_transpose :
    (∀ (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2),
      Module.finrank F2
        (LinearMap.range ((φ.comp transposeVmon.toLinearMap).comp borderInVmon)) = 2 →
      b ∉ LinearMap.range ((φ.comp transposeVmon.toLinearMap).comp borderInVmon) →
      (∃ z : Vmon F2, (φ.comp transposeVmon.toLinearMap) z = b) →
      ∃ z : Vmon F2, (φ.comp transposeVmon.toLinearMap) z = b ∧ z.1.rank ≤ 2) ↔
    S2FibreCriterion := by
  constructor
  · intro h φ b hdim hb hne
    let ψ : Vmon F2 →ₗ[F2] (Fin 3 → F2) := φ.comp transposeVmon.toLinearMap
    have hψψ : (ψ.comp transposeVmon.toLinearMap) = φ := by
      change (φ.comp transposeVmon.toLinearMap).comp
        transposeVmon.toLinearMap = φ
      exact comp_transposeVmon_comp_transposeVmon φ
    have hdim' : Module.finrank F2
        (LinearMap.range ((ψ.comp transposeVmon.toLinearMap).comp borderInVmon)) = 2 := by
      rw [hψψ]
      exact hdim
    have hb' : b ∉ LinearMap.range ((ψ.comp transposeVmon.toLinearMap).comp borderInVmon) := by
      rw [hψψ]
      exact hb
    have hne' : ∃ z : Vmon F2, (ψ.comp transposeVmon.toLinearMap) z = b := by
      rcases hne with ⟨z, hz⟩
      exact ⟨z, by rw [hψψ]; exact hz⟩
    rcases h ψ b hdim' hb' hne' with ⟨z, hz, hrank⟩
    exact ⟨z, by rw [← hψψ]; exact hz, hrank⟩
  · intro h φ b hdim hb hne
    rw [finrank_border_range_transpose] at hdim
    rw [mem_range_transpose_iff] at hb
    rw [fibreCriterion_transpose_conj] at hne
    exact (fibreCriterion_transpose φ b).mpr (h φ b hdim hb hne)

/-! ## From the fibre criterion to `StratumExclusion 2` -/

/-- Under the fibre criterion, `FibreStratumExclusion 2` holds.  If the fibre
value lies in the border image, the existing border-hit theorem
`no_border_hit_F2` gives a rank-at-most-two point; otherwise the fibre
criterion applies. -/
theorem fibreStratumExclusion2_of_criterion (hcrit : S2FibreCriterion) :
    FibreStratumExclusion 2 := by
  intro π hπ p hpne hidx
  by_contra hav
  let b : Fin 3 → F2 := π p
  let W : Submodule F2 (Fin 3 → F2) :=
    LinearMap.range (π.comp borderIncl)
  have hdimW : Module.finrank F2 W = 2 := by
    change Module.finrank F2 (LinearMap.range (borderRestrict π)) = 2
    exact hidx
  by_cases hbW : b ∈ W
  · rcases LinearMap.mem_range.mp hbW with ⟨u0, hu0⟩
    have hnb : ¬ AvoidsRankLe2 (affineFibre (Vmon F2) π p) :=
      not_avoiding_fibre_of_border_hit no_border_hit_F2 π p u0 hu0
    exact hnb hav
  · have hb : b ∉ LinearMap.range (π.comp borderInVmon) := by
      change b ∉ W
      exact hbW
    have hne : ∃ z : Vmon F2, π z = b := ⟨p, rfl⟩
    rcases hcrit π b hdimW hb hne with ⟨z, hz, hrank⟩
    have hmem : z.1 ∈ affineFibre (Vmon F2) π p := by
      rw [mem_affineFibre_iff]
      exact ⟨z.2, hz⟩
    have h3 : 3 ≤ z.1.rank := hav z.1 hmem
    exact (Nat.not_lt_of_le h3) (Nat.lt_succ_of_le hrank)

/-- The fibre criterion implies `StratumExclusion 2` in the actual
`Mat7`/`Vmon`/`borderRank` definitions. -/
theorem stratumExclusion2_of_criterion (hcrit : S2FibreCriterion) :
    StratumExclusion 2 :=
  (stratumExclusion_iff_fibre 2).mpr (fibreStratumExclusion2_of_criterion hcrit)


/-! ## Constructing the top-right dual embedding from the block dimension -/

lemma finrank_span_pair_eq_two {M : Type*} [AddCommGroup M] [Module F2 M]
    {w0 w1 : M}
    (hind : ∀ c0 c1 : F2, c0 • w0 + c1 • w1 = 0 → c0 = 0 ∧ c1 = 0) :
    Module.finrank F2 (Submodule.span F2 ({w0, w1} : Set M)) = 2 := by
  let f : Fin 2 → M := fun i => if i.val = 0 then w0 else w1
  have hrange : Set.range f = ({w0, w1} : Set M) := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · simp only [f, Fin.val_zero, if_true]
        exact Set.mem_insert _ _
      · simp only [f, Fin.val_one, Nat.one_ne_zero, if_false]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hz
      rcases hz with hz | hz
      · refine ⟨0, ?_⟩
        simp only [f, Fin.val_zero, if_true]
        exact hz.symm
      · rw [Set.mem_singleton_iff] at hz
        subst z
        refine ⟨1, ?_⟩
        simp only [f, Fin.val_one, Nat.one_ne_zero, if_false]
  have hli : LinearIndependent F2 f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg2 := hind (g 0) (g 1)
    have hsum : g 0 • w0 + g 1 • w1 = 0 := by
      have := hg
      rw [Fin.sum_univ_two] at this
      simpa only [f, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
        if_true, if_false] using this
    have hzero := hg2 hsum
    intro i
    fin_cases i
    · exact hzero.1
    · exact hzero.2
  rw [← hrange]
  rw [finrank_span_eq_card hli]
  simp only [Fintype.card_fin]

/-- If the top-right block `U_A` already maps onto the full two-dimensional
border image `W = φ(borderU)`, then there is an `η : borderU → F₂²` with the
same kernel as `φ|borderU` whose top-right block components are independent
(i.e. `topRightDual η` has dimension two). -/
lemma exists_eta_topRightDual_finrank_two
    (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (hWdim : Module.finrank F2
      (LinearMap.range (φ.comp borderInVmon)) = 2)
    (hA : Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp topRightBorderLin)) = 2) :
    ∃ η : borderU F2 →ₗ[F2] (Fin 2 → F2),
      LinearMap.ker η = LinearMap.ker (φ.comp borderInVmon) ∧
      Module.finrank F2 (topRightDual η) = 2 := by
  let φU : borderU F2 →ₗ[F2] (Fin 3 → F2) := φ.comp borderInVmon
  let W : Submodule F2 (Fin 3 → F2) := LinearMap.range φU
  let T : Mat52 F2 →ₗ[F2] (Fin 3 → F2) := φU.comp topRightBorderLin
  have hTle : LinearMap.range T ≤ W := by
    rintro y ⟨M, rfl⟩
    exact ⟨topRightBorderLin M, rfl⟩
  have hTeq : LinearMap.range T = W :=
    Submodule.eq_of_le_of_finrank_eq hTle (by rw [hA, hWdim])
  let e : W ≃ₗ[F2] (Fin 2 → F2) :=
    LinearEquiv.ofFinrankEq W (Fin 2 → F2) (by
      rw [hWdim, Module.finrank_fin_fun])
  let φW : borderU F2 →ₗ[F2] W :=
    φU.codRestrict W (fun B => ⟨B, rfl⟩)
  let η : borderU F2 →ₗ[F2] (Fin 2 → F2) := e.toLinearMap.comp φW
  have hηker : LinearMap.ker η = LinearMap.ker φU := by
    ext B
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change e (φW B) = 0 ↔ φU B = 0
    constructor
    · intro h
      have h0 : φW B = 0 := by
        apply e.injective
        rw [map_zero]
        exact h
      exact congrArg Subtype.val h0
    · intro h
      have h0 : φW B = 0 := Subtype.ext h
      rw [h0, map_zero]
  have hTeta_surj : Function.Surjective (η.comp topRightBorderLin) := by
    intro y
    let w : W := e.symm y
    have hwmem : w.1 ∈ LinearMap.range T := by
      rw [hTeq]
      exact w.2
    rcases hwmem with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    change e (φW (topRightBorderLin M)) = y
    have hφ : φW (topRightBorderLin M) = w := by
      apply Subtype.ext
      change T M = w.1
      exact hM
    rw [hφ]
    change e (e.symm y) = y
    exact e.apply_symm_apply y
  have hαind : ∀ c0 c1 : F2,
      c0 • topRightFunctional η 0 + c1 • topRightFunctional η 1 = 0 →
        c0 = 0 ∧ c1 = 0 := by
    intro c0 c1 hcomb
    rcases hTeta_surj (fun i : Fin 2 => if i.val = 0 then (1 : F2) else 0) with
      ⟨M0, hM0⟩
    rcases hTeta_surj (fun i : Fin 2 => if i.val = 0 then (0 : F2) else 1) with
      ⟨M1, hM1⟩
    have hM0' : η (topRightBorderLin M0) =
        (fun i : Fin 2 => if i.val = 0 then (1 : F2) else 0) := hM0
    have hM1' : η (topRightBorderLin M1) =
        (fun i : Fin 2 => if i.val = 0 then (0 : F2) else 1) := hM1
    have hval0 := congrArg (fun f : Mat52 F2 →ₗ[F2] F2 => f M0) hcomb
    have hval1 := congrArg (fun f : Mat52 F2 →ₗ[F2] F2 => f M1) hcomb
    change (c0 • topRightFunctional η 0 + c1 • topRightFunctional η 1) M0 = 0 at hval0
    change (c0 • topRightFunctional η 0 + c1 • topRightFunctional η 1) M1 = 0 at hval1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      smul_eq_mul] at hval0 hval1
    rw [coordLin_comp_topRight_apply η 0 M0, coordLin_comp_topRight_apply η 1 M0] at hval0
    rw [coordLin_comp_topRight_apply η 0 M1, coordLin_comp_topRight_apply η 1 M1] at hval1
    rw [hM0'] at hval0
    rw [hM1'] at hval1
    simp only [Fin.val_zero, if_true, Fin.val_one, Nat.one_ne_zero, if_false,
      mul_one, mul_zero, add_zero, zero_add] at hval0 hval1
    exact ⟨hval0, hval1⟩
  have hdualind : ∀ c0 c1 : F2,
      c0 • dualMat (topRightFunctional η 0) +
        c1 • dualMat (topRightFunctional η 1) = 0 →
          c0 = 0 ∧ c1 = 0 := by
    intro c0 c1 h
    have h' : dualMat (c0 • topRightFunctional η 0 +
        c1 • topRightFunctional η 1) = 0 := by
      rw [dualMat_add, dualMat_smul, dualMat_smul]
      exact h
    have hfun := (dualMat_eq_zero_iff _).mp h'
    exact hαind c0 c1 hfun
  refine ⟨η, hηker, ?_⟩
  unfold topRightDual
  exact finrank_span_pair_eq_two hdualind


/-- The degenerate-case hypothesis needed to complement the already verified
`monomial_s2_of_exists_topRightDual_two`: when the top-right border block has
image dimension at most one, every nonempty fibre over a value outside the
border image still contains a rank-at-most-two point. -/
def S2DegenerateCriterion : Prop :=
  ∀ (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2),
    Module.finrank F2 (LinearMap.range (φ.comp borderInVmon)) = 2 →
    b ∉ LinearMap.range (φ.comp borderInVmon) →
    (∃ z : Vmon F2, φ z = b) →
    Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp topRightBorderLin)) ≤ 1 →
    ∃ z : Vmon F2, φ z = b ∧ z.1.rank ≤ 2

/-- The top-right block image has dimension at most two, and if it is not two
then it is at most one. -/
lemma finrank_topRight_le_one_of_ne_two
    (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (hWdim : Module.finrank F2
      (LinearMap.range (φ.comp borderInVmon)) = 2)
    (hne : Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp topRightBorderLin)) ≠ 2) :
    Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp topRightBorderLin)) ≤ 1 := by
  have hle : LinearMap.range ((φ.comp borderInVmon).comp topRightBorderLin) ≤
      LinearMap.range (φ.comp borderInVmon) := by
    rintro y ⟨M, rfl⟩
    exact ⟨topRightBorderLin M, rfl⟩
  have hle2 : Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp topRightBorderLin)) ≤ 2 := by
    have hmono := Submodule.finrank_mono hle
    rw [hWdim] at hmono
    exact hmono
  have hlt : Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp topRightBorderLin)) < 2 :=
    Nat.lt_of_le_of_ne hle2 hne
  exact Nat.le_of_lt_succ hlt

/-- The concrete fibre criterion follows from the degenerate-case criterion:
when the top-right block has dimension two we use the already verified
`monomial_s2_of_exists_topRightDual_two`, otherwise we apply the degenerate
hypothesis. -/
theorem s2FibreCriterion_of_degenerate (hdeg : S2DegenerateCriterion) :
    S2FibreCriterion := by
  intro φ b hdim hb hne
  by_cases hA : Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp topRightBorderLin)) = 2
  · obtain ⟨η, hηker, hηrank⟩ :=
      exists_eta_topRightDual_finrank_two φ hdim hA
    exact monomial_s2_of_exists_topRightDual_two φ b hdim hb hne
      ⟨η, hηker, hηrank⟩
  · exact hdeg φ b hdim hb hne
      (finrank_topRight_le_one_of_ne_two φ hdim hA)

/-- Full `StratumExclusion 2` from the degenerate-case criterion. -/
theorem stratumExclusion2_of_degenerate (hdeg : S2DegenerateCriterion) :
    StratumExclusion 2 :=
  stratumExclusion2_of_criterion (s2FibreCriterion_of_degenerate hdeg)


/-! ## The bottom-left block and transpose symmetry of block dimensions -/

lemma fin7_sub5_lt2_local {i : Fin 7} (h : 5 ≤ i.val) : i.val - 5 < 2 := by
  have hile : i.val ≤ 6 := Nat.lt_succ_iff.mp i.isLt
  have hsub : i.val - 5 ≤ 6 - 5 := Nat.sub_le_sub_right hile 5
  have h65 : (6 : Nat) - 5 = 1 := rfl
  rw [h65] at hsub
  exact Nat.lt_succ_of_le hsub

/-- The `7 × 7` matrix with a prescribed `2 × 5` bottom-left block and zero
elsewhere. -/
def bottomLeftMat (N : Mat25 F2) : Mat7 F2 :=
  fun i j =>
    if h : 5 ≤ i.val ∧ j.val < 5 then
      N ⟨i.val - 5, fin7_sub5_lt2_local h.1⟩ ⟨j.val, h.2⟩
    else 0

lemma bottomLeftMat_mem_borderU (N : Mat25 F2) : bottomLeftMat N ∈ borderU F2 := by
  rw [mem_borderU]
  intro i j
  unfold bottomLeftMat
  have hnot : ¬ ((fin5to7 i).val ≥ 5 ∧ (fin5to7 j).val < 5) := by
    intro h
    have hi : (fin5to7 i).val < 5 := by
      simpa only [fin5to7_val] using i.isLt
    exact Nat.not_le_of_gt hi h.1
  rw [dif_neg hnot]

/-- Linear map `M_{2×5} → U` placing `N` in the bottom-left border block. -/
noncomputable def bottomLeftBorderLin : Mat25 F2 →ₗ[F2] borderU F2 where
  toFun N := ⟨bottomLeftMat N, bottomLeftMat_mem_borderU N⟩
  map_add' N1 N2 := by
    apply Subtype.ext
    funext i j
    change bottomLeftMat (N1 + N2) i j = bottomLeftMat N1 i j + bottomLeftMat N2 i j
    unfold bottomLeftMat
    by_cases h : 5 ≤ i.val ∧ j.val < 5
    · rw [dif_pos h, dif_pos h, dif_pos h]
      rfl
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul' a N := by
    apply Subtype.ext
    funext i j
    change bottomLeftMat (a • N) i j = a • bottomLeftMat N i j
    unfold bottomLeftMat
    by_cases h : 5 ≤ i.val ∧ j.val < 5
    · rw [dif_pos h, dif_pos h]
      rfl
    · rw [dif_neg h, dif_neg h, smul_zero]

lemma transpose_topRightMat (M : Mat52 F2) :
    (topRightMat M)ᵀ = bottomLeftMat Mᵀ := by
  funext i j
  change topRightMat M j i = bottomLeftMat Mᵀ i j
  unfold topRightMat bottomLeftMat
  by_cases h : j.val < 5 ∧ 5 ≤ i.val
  · have h' : 5 ≤ i.val ∧ j.val < 5 := ⟨h.2, h.1⟩
    rw [dif_pos h, dif_pos h']
    simp only [Matrix.transpose_apply]
  · have h' : ¬ (5 ≤ i.val ∧ j.val < 5) := fun hc => h ⟨hc.2, hc.1⟩
    rw [dif_neg h, dif_neg h']

lemma transposeBorderU_topRightBorderLin (M : Mat52 F2) :
    transposeBorderU (topRightBorderLin M) =
      bottomLeftBorderLin Mᵀ := by
  apply Subtype.ext
  change (topRightMat M)ᵀ = bottomLeftMat Mᵀ
  exact transpose_topRightMat M

lemma range_bottomLeft_eq_range_topRight_transpose
    (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    LinearMap.range ((φ.comp borderInVmon).comp bottomLeftBorderLin) =
      LinearMap.range
        (((φ.comp transposeVmon.toLinearMap).comp borderInVmon).comp
          topRightBorderLin) := by
  ext y
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨Nᵀ, ?_⟩
    -- evaluate both sides
    change φ (borderInVmon (bottomLeftBorderLin N)) = y at hN
    change φ (transposeVmon (borderInVmon (topRightBorderLin Nᵀ))) = y
    have hbt : borderInVmon (bottomLeftBorderLin N) =
        transposeVmon (borderInVmon (topRightBorderLin Nᵀ)) := by
      apply Subtype.ext
      change bottomLeftMat N = (topRightMat Nᵀ)ᵀ
      rw [transpose_topRightMat Nᵀ]
      have hNN : Nᵀᵀ = N := by
        ext i j
        rfl
      rw [hNN]
    rw [← hbt]
    exact hN
  · rintro ⟨M, hM⟩
    refine ⟨Mᵀ, ?_⟩
    change φ (transposeVmon (borderInVmon (topRightBorderLin M))) = y at hM
    change φ (borderInVmon (bottomLeftBorderLin Mᵀ)) = y
    have hbt : borderInVmon (bottomLeftBorderLin Mᵀ) =
        transposeVmon (borderInVmon (topRightBorderLin M)) := by
      apply Subtype.ext
      change bottomLeftMat Mᵀ = (topRightMat M)ᵀ
      rw [transpose_topRightMat]
    rw [hbt]
    exact hM

/-- The doubly-degenerate fibre criterion: both off-diagonal border blocks
have image dimension at most one. -/
def S2BothDegenerateCriterion : Prop :=
  ∀ (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2),
    Module.finrank F2 (LinearMap.range (φ.comp borderInVmon)) = 2 →
    b ∉ LinearMap.range (φ.comp borderInVmon) →
    (∃ z : Vmon F2, φ z = b) →
    Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp topRightBorderLin)) ≤ 1 →
    Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp bottomLeftBorderLin)) ≤ 1 →
    ∃ z : Vmon F2, φ z = b ∧ z.1.rank ≤ 2

lemma finrank_bottomLeft_le_one_of_ne_two
    (φ : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (hWdim : Module.finrank F2
      (LinearMap.range (φ.comp borderInVmon)) = 2)
    (hne : Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp bottomLeftBorderLin)) ≠ 2) :
    Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp bottomLeftBorderLin)) ≤ 1 := by
  have hle : LinearMap.range ((φ.comp borderInVmon).comp bottomLeftBorderLin) ≤
      LinearMap.range (φ.comp borderInVmon) := by
    rintro y ⟨N, rfl⟩
    exact ⟨bottomLeftBorderLin N, rfl⟩
  have hmono := Submodule.finrank_mono hle
  have hle2 : Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp bottomLeftBorderLin)) ≤ 2 := by
    rw [hWdim] at hmono
    exact hmono
  have hlt : Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp bottomLeftBorderLin)) < 2 :=
    Nat.lt_of_le_of_ne hle2 hne
  exact Nat.le_of_lt_succ hlt

/-- The concrete fibre criterion follows from the doubly-degenerate criterion:
if the top-right block has dimension two, m7's theorem applies; if the
top-right block is degenerate but the bottom-left block has dimension two,
transposition swaps the blocks and m7's theorem applies to `φ ∘ transpose`;
otherwise both blocks are degenerate and the hypothesis applies. -/
theorem s2FibreCriterion_of_both_degenerate
    (hdeg : S2BothDegenerateCriterion) : S2FibreCriterion := by
  intro φ b hdim hb hne
  by_cases hA : Module.finrank F2
      (LinearMap.range ((φ.comp borderInVmon).comp topRightBorderLin)) = 2
  · obtain ⟨η, hηker, hηrank⟩ :=
      exists_eta_topRightDual_finrank_two φ hdim hA
    exact monomial_s2_of_exists_topRightDual_two φ b hdim hb hne
      ⟨η, hηker, hηrank⟩
  · have hAle : Module.finrank F2
        (LinearMap.range ((φ.comp borderInVmon).comp topRightBorderLin)) ≤ 1 :=
      finrank_topRight_le_one_of_ne_two φ hdim hA
    by_cases hB : Module.finrank F2
        (LinearMap.range ((φ.comp borderInVmon).comp bottomLeftBorderLin)) = 2
    · let φT : Vmon F2 →ₗ[F2] (Fin 3 → F2) :=
        φ.comp transposeVmon.toLinearMap
      have hdimT : Module.finrank F2
          (LinearMap.range (φT.comp borderInVmon)) = 2 := by
        change Module.finrank F2
          (LinearMap.range ((φ.comp transposeVmon.toLinearMap).comp borderInVmon)) = 2
        rw [finrank_border_range_transpose]
        exact hdim
      have hbT : b ∉ LinearMap.range (φT.comp borderInVmon) := by
        change b ∉ LinearMap.range
          ((φ.comp transposeVmon.toLinearMap).comp borderInVmon)
        rw [mem_range_transpose_iff]
        exact hb
      have hneT : ∃ z : Vmon F2, φT z = b := by
        change ∃ z : Vmon F2, (φ.comp transposeVmon.toLinearMap) z = b
        rw [fibreCriterion_transpose_conj]
        exact hne
      have hAT : Module.finrank F2
          (LinearMap.range ((φT.comp borderInVmon).comp topRightBorderLin)) = 2 := by
        change Module.finrank F2
          (LinearMap.range (((φ.comp transposeVmon.toLinearMap).comp borderInVmon).comp
            topRightBorderLin)) = 2
        rw [← range_bottomLeft_eq_range_topRight_transpose]
        exact hB
      obtain ⟨ηT, hηTker, hηTrank⟩ :=
        exists_eta_topRightDual_finrank_two φT hdimT hAT
      obtain ⟨zT, hzT, hrankT⟩ :=
        monomial_s2_of_exists_topRightDual_two φT b hdimT hbT hneT
          ⟨ηT, hηTker, hηTrank⟩
      have hfib : ∃ z : Vmon F2, φ z = b ∧ z.1.rank ≤ 2 := by
        rw [← fibreCriterion_transpose φ b]
        exact ⟨zT, hzT, hrankT⟩
      exact hfib
    · exact hdeg φ b hdim hb hne hAle (finrank_bottomLeft_le_one_of_ne_two φ hdim hB)

/-- Full `StratumExclusion 2` from the doubly-degenerate criterion. -/
theorem stratumExclusion2_of_both_degenerate
    (hdeg : S2BothDegenerateCriterion) : StratumExclusion 2 :=
  stratumExclusion2_of_criterion (s2FibreCriterion_of_both_degenerate hdeg)


/-! ## Transposition on `KSpace` and the row-good spanning statement -/

/-- Transposition as a linear equivalence of `KSpace F2`. -/
noncomputable def transposeKSpace : KSpace F2 ≃ₗ[F2] KSpace F2 where
  toFun C := ⟨C.1ᵀ, (kspace_transpose_mem C.1).mpr C.2⟩
  invFun C := ⟨C.1ᵀ, (kspace_transpose_mem C.1).mpr C.2⟩
  map_add' C D := by
    apply Subtype.ext
    ext i j
    rfl
  map_smul' a C := by
    apply Subtype.ext
    ext i j
    rfl
  left_inv C := by
    apply Subtype.ext
    ext i j
    rfl
  right_inv C := by
    apply Subtype.ext
    ext i j
    rfl

lemma transposeKSpace_apply_val (C : KSpace F2) :
    (transposeKSpace C).1 = C.1ᵀ := rfl

lemma rank_transposeKSpace (C : KSpace F2) :
    (transposeKSpace C).1.rank = C.1.rank := by
  change C.1ᵀ.rank = C.1.rank
  exact Matrix.rank_transpose C.1

lemma colPlane_transposeKSpace (C : KSpace F2) :
    colPlane (transposeKSpace C) = rowPlane C := by
  unfold colPlane rowPlane
  apply congrArg (Submodule.span F2)
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    funext i
    rfl
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext j
    rfl

lemma rowPlane_transposeKSpace (C : KSpace F2) :
    rowPlane (transposeKSpace C) = colPlane C := by
  unfold colPlane rowPlane
  apply congrArg (Submodule.span F2)
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext j
    rfl
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    funext i
    rfl

/-- The single-plane spanning certificate for rows, obtained from
`span_colGood_of_isPlane2` by transposition. -/
theorem span_rowGood_of_isPlane2 {V : Submodule F2 V5}
    (hV : IsPlane2 V) :
    Submodule.span F2
      {C : KSpace F2 | C.1.rank = 2 ∧ rowPlane C ∉ BVec V} = ⊤ := by
  have hcol := span_colGood_of_isPlane2 hV
  let τ := transposeKSpace
  have hmap : Submodule.map τ.toLinearMap
      (Submodule.span F2
        {C : KSpace F2 | C.1.rank = 2 ∧ colPlane C ∉ BVec V}) =
      Submodule.span F2
        {C : KSpace F2 | C.1.rank = 2 ∧ rowPlane C ∉ BVec V} := by
    rw [Submodule.map_span]
    apply congrArg (Submodule.span F2)
    ext C
    constructor
    · rintro ⟨D, ⟨hrank, hgood⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change (transposeKSpace D).1.rank = 2
        rw [rank_transposeKSpace]
        exact hrank
      · change rowPlane (transposeKSpace D) ∉ BVec V
        rw [rowPlane_transposeKSpace]
        exact hgood
    · rintro ⟨hrank, hgood⟩
      refine ⟨τ C, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · change (transposeKSpace C).1.rank = 2
          rw [rank_transposeKSpace]
          exact hrank
        · change colPlane (transposeKSpace C) ∉ BVec V
          rw [colPlane_transposeKSpace]
          exact hgood
      · exact τ.left_inv C
  rw [hcol, Submodule.map_top] at hmap
  rw [LinearMap.range_eq_top.mpr τ.surjective] at hmap
  exact hmap.symm

end Monomial
end ZpdAffineRank
