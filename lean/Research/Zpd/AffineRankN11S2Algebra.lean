import Research.Zpd.AffineRankN11S2RankOne
import Research.Zpd.AffineRankN11RankTwoBorder
import Research.Zpd.AffineRankN11S1RankTwo
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Algebraic reduction of the `s = 2` case of `prop_no_s2`

This module formalizes the algebraic part of the `s = 2` analysis of
`papers/zpd-affine-rank-n11.tex`, using the canonical definitions from
`Research.Zpd.AffineRankN11` and the rank-one and rank-two border
characterizations already proved in the project.

The main theorem `prop_no_s2_of_finiteInputs` reduces `prop_no_s2` to
the finite exceptions table `lem_exceptions` and a triple-cover
exclusion statement on pairs of dual vectors.
-/

set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Matrix
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdAffineRank
namespace N11

noncomputable section

/-! ## Elementary `F₂` and finite-dimensional linear algebra helpers -/

lemma f2_eq_one_of_ne_zero_s2 {x : F2} (hx : x ≠ 0) : x = 1 := by
  rcases f2_eq_zero_or_one x with h | h
  · exact absurd h hx
  · exact h

/-- A linear map vanishing on generators vanishes throughout their span. -/
lemma eq_zero_of_mem_span {V : Type*} [AddCommGroup V] [Module F2 V]
    (f : V →ₗ[F2] F2) (s : Set V) (h : ∀ x ∈ s, f x = 0) :
    ∀ x ∈ Submodule.span F2 s, f x = 0 := by
  have hle : Submodule.span F2 s ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    intro x hx
    exact LinearMap.mem_ker.mpr (h x hx)
  intro x hx
  exact LinearMap.mem_ker.mp (hle hx)

lemma exists_not_mem_of_ne_top {V : Type*} [AddCommGroup V] [Module F2 V]
    {U : Submodule F2 V} (hU : U ≠ ⊤) : ∃ v : V, v ∉ U := by
  by_contra h
  apply hU
  ext v
  constructor
  · intro _; trivial
  · intro _; by_contra hv; exact h ⟨v, hv⟩

lemma range_eq_top_of_ne_zero_dual {V : Type*} [AddCommGroup V] [Module F2 V]
    (f : V →ₗ[F2] F2) (hf : f ≠ 0) : LinearMap.range f = ⊤ := by
  have hne : LinearMap.range f ≠ ⊥ := by
    intro hbot
    apply hf
    exact LinearMap.range_eq_bot.mp hbot
  have hge : 1 ≤ Module.finrank F2 (LinearMap.range f) :=
    Submodule.one_le_finrank_iff.mpr hne
  have hle : Module.finrank F2 (LinearMap.range f) ≤ 1 := by
    have h := Submodule.finrank_le (LinearMap.range f)
    rwa [Module.finrank_self] at h
  have hfin : Module.finrank F2 (LinearMap.range f) = 1 := by linarith
  apply Submodule.eq_top_of_finrank_eq
  rwa [hfin, Module.finrank_self]

lemma exists_apply_eq_one_of_ne_zero {V : Type*} [AddCommGroup V] [Module F2 V]
    (f : V →ₗ[F2] F2) (hf : f ≠ 0) : ∃ v : V, f v = 1 := by
  have htop := range_eq_top_of_ne_zero_dual f hf
  have hmem : (1 : F2) ∈ LinearMap.range f := by
    rw [htop]
    trivial
  rcases hmem with ⟨v, hv⟩
  exact ⟨v, hv⟩

lemma exists_apply_eq_of_ne_zero {V : Type*} [AddCommGroup V] [Module F2 V]
    (f : V →ₗ[F2] F2) (hf : f ≠ 0) (a : F2) : ∃ v : V, f v = a := by
  rcases f2_eq_zero_or_one a with rfl | rfl
  · exact ⟨0, map_zero f⟩
  · exact exists_apply_eq_one_of_ne_zero f hf

lemma exists_nonzero_mem_ker_of_finrank_two {V : Type*}
    [AddCommGroup V] [Module F2 V]
    (hV : Module.finrank F2 V = 2)
    (f : V →ₗ[F2] F2) (hf : f ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ f v = 0 := by
  have htop := range_eq_top_of_ne_zero_dual f hf
  have hrange_fin : Module.finrank F2 (LinearMap.range f) = 1 := by
    rw [htop, finrank_top, Module.finrank_self]
  haveI : Module.Finite F2 V := Module.finite_of_finrank_pos (by rw [hV]; norm_num)
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange_fin, hV] at hrk
  have hker_fin : Module.finrank F2 (LinearMap.ker f) = 1 := by linarith
  have hker_ne : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_fin
    norm_num at hker_fin
  obtain ⟨v, hvker, hvne⟩ := (LinearMap.ker f).ne_bot_iff.mp hker_ne
  exact ⟨v, hvne, LinearMap.mem_ker.mp hvker⟩

lemma ker_eq_span_singleton_of_finrank_two {V : Type*}
    [AddCommGroup V] [Module F2 V]
    (hV : Module.finrank F2 V = 2)
    (θ : Module.Dual F2 V) (hθ : θ ≠ 0)
    {δ : V} (hδ : δ ≠ 0) (hθδ : θ δ = 0) :
    LinearMap.ker θ = F2 ∙ δ := by
  have htop := range_eq_top_of_ne_zero_dual θ hθ
  have hrange_fin : Module.finrank F2 (LinearMap.range θ) = 1 := by
    rw [htop, finrank_top, Module.finrank_self]
  haveI : Module.Finite F2 V := Module.finite_of_finrank_pos (by rw [hV]; norm_num)
  have hrk := LinearMap.finrank_range_add_finrank_ker θ
  rw [hrange_fin, hV] at hrk
  have hker_fin : Module.finrank F2 (LinearMap.ker θ) = 1 := by linarith
  have hδmem : δ ∈ LinearMap.ker θ := LinearMap.mem_ker.mpr hθδ
  have hspan_le : F2 ∙ δ ≤ LinearMap.ker θ := by
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hδmem
  have hsp_fin : Module.finrank F2 (F2 ∙ δ) = 1 :=
    finrank_span_singleton (K := F2) hδ
  exact (Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hsp_fin, hker_fin])).symm

lemma exists_dotProduct_eq_of_ne_zero {v : Fin 6 → F2} (hv : v ≠ 0) (a : F2) :
    ∃ x : Fin 6 → F2, v ⬝ᵥ x = a := by
  rcases f2_eq_zero_or_one a with rfl | rfl
  · refine ⟨0, ?_⟩
    simp only [dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  · have hex : ∃ j : Fin 6, v j ≠ 0 := by
      by_contra h
      apply hv
      funext j
      by_contra hne
      exact h ⟨j, hne⟩
    rcases hex with ⟨j, hj⟩
    refine ⟨stdVec6 j, ?_⟩
    rw [dotProduct_comm, stdVec6_dotProduct, f2_eq_one_of_ne_zero_s2 hj]

lemma finrank_span_pair_eq_two {V : Type*} [AddCommGroup V] [Module F2 V]
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) = 2 := by
  have hli : LinearIndependent F2 ![x, y] := by
    rw [linearIndependent_fin2]
    constructor
    · simpa using hy
    · intro a ha
      rcases f2_eq_zero_or_one a with rfl | rfl
      · simp only [zero_smul] at ha
        exact hx ha.symm
      · simp only [one_smul] at ha
        exact hxy ha.symm
  have hrange : Set.range (![x, y] : Fin 2 → V) = ({x, y} : Set V) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hz
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hrange, finrank_span_eq_card hli]
  simp only [Fintype.card_fin]

/-! ## Vectors representing dual functionals on `F₂⁶` -/

/-- The vector representing a linear functional on `F₂⁶` via the standard basis. -/
def dualVec6 : Module.Dual F2 (Fin 6 → F2) →ₗ[F2] (Fin 6 → F2) where
  toFun f := fun i => f (stdVec6 i)
  map_add' f g := by
    funext i
    rfl
  map_smul' a f := by
    funext i
    rfl

lemma dualVec6_apply (f : Module.Dual F2 (Fin 6 → F2)) (x : Fin 6 → F2) :
    f x = (dualVec6 f) ⬝ᵥ x := by
  have hx : x = ∑ i : Fin 6, x i • stdVec6 i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdVec6, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
  calc
    f x = f (∑ i : Fin 6, x i • stdVec6 i) := by rw [← hx]
    _ = ∑ i : Fin 6, f (x i • stdVec6 i) := by rw [map_sum]
    _ = ∑ i : Fin 6, x i * (dualVec6 f i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_smul, smul_eq_mul]
        rfl
    _ = (dualVec6 f) ⬝ᵥ x := by
        simp only [dotProduct]
        apply Finset.sum_congr rfl
        intro i hi
        rw [mul_comm]

lemma dualVec6_eq_zero_iff (f : Module.Dual F2 (Fin 6 → F2)) :
    dualVec6 f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    rw [dualVec6_apply f x, h]
    simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    rfl
  · intro h
    simp only [h, map_zero]

lemma vecMul_dualVec6 (f : Module.Dual F2 (Fin 6 → F2)) (A : Mat6 F2) :
    Matrix.vecMul (dualVec6 f) A = fun j : Fin 6 => f (A.col j) := by
  funext j
  rw [Matrix.vecMul_apply, ← dualVec6_apply f (A.col j)]

lemma mulVec_dualVec6 (g : Module.Dual F2 (Fin 6 → F2)) (A : Mat6 F2) :
    Matrix.mulVec A (dualVec6 g) = fun i : Fin 6 => g (A.row i) := by
  funext i
  rw [Matrix.mulVec_apply, dotProduct_comm, ← dualVec6_apply g (A.row i)]

/-! ## Pair cover and triple exclusion statements -/

/-- A pair of coefficient vectors for the column and row functionals. -/
abbrev Pair6 := (Fin 6 → F2) × (Fin 6 → F2)

/-- A pair `p = (λ_b, λ_c)` covers a matrix `A` if `λ_bᵀ A = 0` and `A λ_c = 0`. -/
def PairCovers (p : Pair6) (A : KNf F2) : Prop :=
  Matrix.vecMul p.1 A.1 = 0 ∧ Matrix.mulVec A.1 p.2 = 0

/-- No two independent pairs cover all rank-two points of the slice `φ = 1`. -/
def CoversTriplePairs (φ : Module.Dual F2 (KNf F2)) : Prop :=
  ∃ x y : Pair6, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
    ∀ A : KNf F2, A.1.rank = 2 → φ A = 1 →
      PairCovers x A ∨ PairCovers y A ∨ PairCovers (x + y) A

/-- No two-dimensional subspace of pairs covers all rank-two points of `φ = 1`. -/
def CoversTripleSpace (φ : Module.Dual F2 (KNf F2)) : Prop :=
  ∃ P : Submodule F2 Pair6, Module.finrank F2 P = 2 ∧
    ∀ A : KNf F2, A.1.rank = 2 → φ A = 1 →
      ∃ p ∈ P, p ≠ 0 ∧ PairCovers p A

lemma coversTriplePairs_of_coversTripleSpace {φ : Module.Dual F2 (KNf F2)}
    (hspace : CoversTripleSpace φ) : CoversTriplePairs φ := by
  obtain ⟨P, hPdim, hcover⟩ := hspace
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := F2) (M := P)
    (n := 2) (by rw [hPdim])
  let x : Pair6 := (f 0).1
  let y : Pair6 := (f 1).1
  have hfun : (![x, y] : Fin 2 → Pair6) = fun i => (f i : Pair6) := by
    funext i
    fin_cases i <;> rfl
  have hsub : LinearIndependent F2 (fun i => (f i : Pair6)) :=
    hf.map' P.subtype (Submodule.ker_subtype P)
  have hli : LinearIndependent F2 ![x, y] := by
    rw [hfun]
    exact hsub
  have hpair := linearIndependent_fin2.mp hli
  have hyne : y ≠ 0 := hpair.1
  have hxne : x ≠ 0 := by
    intro hx0
    have h0 := hpair.2 0
    rw [zero_smul, hx0] at h0
    exact h0 rfl
  have hxy : x ≠ y := by
    intro hxy
    have h1 := hpair.2 1
    rw [one_smul] at h1
    exact h1 hxy.symm
  have hxP : x ∈ P := (f 0).2
  have hyP : y ∈ P := (f 1).2
  have hspan_le : Submodule.span F2 ({x, y} : Set Pair6) ≤ P := by
    rw [Submodule.span_le]
    intro z hz
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hxP
    · exact hyP
  have hspfin : Module.finrank F2 (Submodule.span F2 ({x, y} : Set Pair6)) = 2 :=
    finrank_span_pair_eq_two hxne hyne hxy
  have hspan_eq : Submodule.span F2 ({x, y} : Set Pair6) = P :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hspfin, hPdim])
  refine ⟨x, y, hxne, hyne, hxy, ?_⟩
  intro A hArank hAphi
  obtain ⟨p, hpP, hpne, hpcover⟩ := hcover A hArank hAphi
  have hp_mem : p ∈ Submodule.span F2 ({x, y} : Set Pair6) := by
    rw [hspan_eq]
    exact hpP
  rw [Submodule.mem_span_pair] at hp_mem
  rcases hp_mem with ⟨a, b, hab⟩
  rcases f2_eq_zero_or_one a with ha | ha <;>
    rcases f2_eq_zero_or_one b with hb | hb
  · rw [ha, hb, zero_smul, zero_smul, zero_add] at hab
    exact absurd hab.symm hpne
  · rw [ha, hb, zero_smul, one_smul, zero_add] at hab
    right; left
    simpa [hab] using hpcover
  · rw [ha, hb, zero_smul, one_smul, add_zero] at hab
    left
    simpa [hab] using hpcover
  · rw [ha, hb, one_smul, one_smul] at hab
    right; right
    simpa [hab] using hpcover

lemma not_coversTriplePairs_of_not_coversTripleSpace {φ : Module.Dual F2 (KNf F2)}
    (hnot : ¬ CoversTriplePairs φ) : ¬ CoversTripleSpace φ := by
  intro hspace
  exact hnot (coversTriplePairs_of_coversTripleSpace hspace)


/-! ## Border coordinates and completion matrices -/

def borderB (B : borderU F2) : Fin 6 → F2 :=
  fun i => B.1 (Fin.castLE sixLEseven i) 6

def borderC (B : borderU F2) : Fin 6 → F2 :=
  fun j => B.1 6 (Fin.castLE sixLEseven j)

def borderD (B : borderU F2) : F2 := B.1 6 6

def mkBorderU (b c : Fin 6 → F2) (d : F2) : borderU F2 :=
  ⟨borderCompletion (0 : Mat6 F2) b c d,
    (mem_borderU _).mpr (topLeft_borderCompletion_zero b c d)⟩

lemma borderU_add_emb_eq_borderCompletion (A : Mat6 F2) (B : borderU F2) :
    emb6to7 A + B.1 = borderCompletion A (borderB B) (borderC B) (borderD B) := by
  have h0 : topLeftLinear F2 B.1 = 0 := (mem_borderU B.1).mp B.2
  ext i j
  by_cases hi : i.val < 6
  · by_cases hj : j.val < 6
    · have hval := congrFun (congrFun h0 ⟨i.val, hi⟩) ⟨j.val, hj⟩
      have hBij : B.1 i j = 0 := by
        simpa [topLeftLinear, Matrix.submatrix, Fin.castLE] using hval
      simp [emb6to7, borderCompletion, hi, hj, hBij, Matrix.add_apply]
    · have hj6 : j = (6 : Fin 7) := by
        apply Fin.ext
        have hlt : j.val < 7 := j.isLt
        have hge : 6 ≤ j.val := Nat.le_of_not_lt hj
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge
      subst hj6
      have hcast : (Fin.castLE sixLEseven ⟨i.val, hi⟩ : Fin 7) = i := Fin.ext rfl
      simp [emb6to7, borderCompletion, borderB, hi, hcast, Matrix.add_apply]
  · have hi6 : i = (6 : Fin 7) := by
      apply Fin.ext
      have hlt : i.val < 7 := i.isLt
      have hge : 6 ≤ i.val := Nat.le_of_not_lt hi
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge
    subst hi6
    by_cases hj : j.val < 6
    · have hcast : (Fin.castLE sixLEseven ⟨j.val, hj⟩ : Fin 7) = j := Fin.ext rfl
      simp [emb6to7, borderCompletion, borderC, hj, hcast, Matrix.add_apply]
    · have hj6 : j = (6 : Fin 7) := by
        apply Fin.ext
        have hlt : j.val < 7 := j.isLt
        have hge : 6 ≤ j.val := Nat.le_of_not_lt hj
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge
      subst hj6
      simp [emb6to7, borderCompletion, borderD, Matrix.add_apply]

lemma borderB_mkBorderU (b c : Fin 6 → F2) (d : F2) :
    borderB (mkBorderU b c d) = b := by
  funext i
  simp [borderB, mkBorderU, borderCompletion, Fin.castLE]

lemma borderC_mkBorderU (b c : Fin 6 → F2) (d : F2) :
    borderC (mkBorderU b c d) = c := by
  funext j
  simp [borderC, mkBorderU, borderCompletion, Fin.castLE]

lemma borderD_mkBorderU (b c : Fin 6 → F2) (d : F2) :
    borderD (mkBorderU b c d) = d := by
  simp [borderD, mkBorderU, borderCompletion]

lemma borderU_eq_mkBorderU (B : borderU F2) :
    B = mkBorderU (borderB B) (borderC B) (borderD B) := by
  have h := borderU_add_emb_eq_borderCompletion (0 : Mat6 F2) B
  have h0 : emb6to7 (0 : Mat6 F2) = 0 := by
    ext i j
    simp [emb6to7]
  rw [h0, zero_add] at h
  apply Subtype.ext
  exact h

lemma beta_mkBorderU {W : Type*} [AddCommGroup W] [Module F2 W]
    (β : borderU F2 →ₗ[F2] W) (b c : Fin 6 → F2) (d : F2) :
    β (mkBorderU b c d) =
      (β.comp colBorderU) b + (β.comp rowBorderU) c + d • β cornerOne := by
  have hdecomp : mkBorderU b c d = colBorderU b + rowBorderU c + cornerU d := by
    apply Subtype.ext
    ext i j
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6 <;>
      simp [mkBorderU, colBorderU, rowBorderU, cornerU, colBorderLin, rowBorderLin,
        cornerBorder, borderCompletion, hi, hj, Matrix.add_apply]
  rw [hdecomp, map_add, map_add, cornerU_eq_smul, map_smul]
  rfl

/-! ## Rank-one factorisation and the entries vanishing on `L_0` -/

lemma exists_rankOne_factor (A : Mat6 F2) (hrank : A.rank = 1) :
    ∃ u v : Fin 6 → F2, A = rankOneMatrix (K := F2) u v := by
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hrank
    norm_num at hrank
  have hex : ∃ i j : Fin 6, A i j ≠ 0 := by
    by_contra h
    apply hAne
    ext i j
    by_contra hne
    exact h ⟨i, j, hne⟩
  rcases hex with ⟨i0, j0, hij⟩
  let u : Fin 6 → F2 := A.col j0
  have hu : u ≠ 0 := by
    intro hcol
    have hval := congrFun hcol i0
    apply hij
    simpa [u, Matrix.col] using hval
  have hCfin : Module.finrank F2 (LinearMap.range A.mulVecLin) = 1 := by
    rw [Matrix.finrank_range_mulVecLin, hrank]
  have huC : u ∈ LinearMap.range A.mulVecLin := by
    refine ⟨Pi.single j0 (1 : F2), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  have hspan : LinearMap.range A.mulVecLin = Submodule.span F2 ({u} : Set (Fin 6 → F2)) :=
    eq_span_singleton_of_mem_of_finrank_eq_one hCfin huC hu
  have hexu : ∃ i1 : Fin 6, u i1 = 1 := by
    have hne : ∃ i : Fin 6, u i ≠ 0 := by
      by_contra h
      apply hu
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    rcases hne with ⟨i, hi⟩
    exact ⟨i, f2_eq_one_of_ne_zero_s2 hi⟩
  rcases hexu with ⟨i1, hi1⟩
  let v : Fin 6 → F2 := fun j => A i1 j
  refine ⟨u, v, ?_⟩
  ext i j
  have hmem : A.col j ∈ Submodule.span F2 ({u} : Set (Fin 6 → F2)) := by
    rw [← hspan]
    refine ⟨Pi.single j (1 : F2), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
  have haval : a = A i1 j := by
    have h := congrFun ha i1
    change a * u i1 = A i1 j at h
    rw [hi1, mul_one] at h
    exact h
  have hval := congrFun ha i
  change a * u i = A i j at hval
  have hAu : u i * v j = a * u i := by
    change u i * A i1 j = a * u i
    rw [mul_comm (u i) (A i1 j), ← haval]
  exact hval.symm.trans hAu.symm

lemma rankOneMatrix_mem_KNf_entries (u v : Fin 6 → F2)
    (hK : rankOneMatrix (K := F2) u v ∈ KNf F2) :
    rankOneMatrix (K := F2) u v 1 4 = 0 ∧
    rankOneMatrix (K := F2) u v 3 4 = 0 ∧
    rankOneMatrix (K := F2) u v 4 5 = 0 := by
  rw [mem_KNf] at hK
  have h15 : u 1 * v 5 = 0 := by
    simpa [rankOneMatrix] using hK.2.2.1
  have h1435 : u 1 * v 4 + u 3 * v 5 = 0 := by
    simpa [rankOneMatrix] using hK.2.2.2.1
  have h133445 : u 1 * v 3 + u 3 * v 4 + u 4 * v 5 = 0 := by
    simpa [rankOneMatrix] using hK.2.2.2.2
  by_cases hu1 : u 1 = 0
  · have h35 : u 3 * v 5 = 0 := by
      rw [hu1, zero_mul, zero_add] at h1435
      exact h1435
    have h34 : u 3 * v 4 = 0 := by
      by_contra hne
      have hu3ne : u 3 ≠ 0 := fun h => hne (by rw [h, zero_mul])
      have hv4ne : v 4 ≠ 0 := fun h => hne (by rw [h, mul_zero])
      have hu3 : u 3 = 1 := f2_eq_one_of_ne_zero_s2 hu3ne
      have hv4 : v 4 = 1 := f2_eq_one_of_ne_zero_s2 hv4ne
      have hv5 : v 5 = 0 := by
        rw [hu3, one_mul] at h35
        exact h35
      rw [hu1, hu3, hv4, hv5] at h133445
      norm_num at h133445
    have h45 : u 4 * v 5 = 0 := by
      rw [hu1, h34] at h133445
      simpa using h133445
    refine ⟨?_, ?_, ?_⟩
    · change u 1 * v 4 = 0
      rw [hu1, zero_mul]
    · change u 3 * v 4 = 0
      exact h34
    · change u 4 * v 5 = 0
      exact h45
  · have hu1eq : u 1 = 1 := f2_eq_one_of_ne_zero_s2 hu1
    have hv5 : v 5 = 0 := by
      rw [hu1eq, one_mul] at h15
      exact h15
    have hv4 : v 4 = 0 := by
      rw [hu1eq, hv5, one_mul, mul_zero, add_zero] at h1435
      exact h1435
    refine ⟨?_, ?_, ?_⟩
    · change u 1 * v 4 = 0
      rw [hv4, mul_zero]
    · change u 3 * v 4 = 0
      rw [hv4, mul_zero]
    · change u 4 * v 5 = 0
      rw [hv5, mul_zero]

lemma vecMul_rankOneMatrix (ν u v : Fin 6 → F2) :
    Matrix.vecMul ν (rankOneMatrix (K := F2) u v) = (ν ⬝ᵥ u) • v := by
  funext j
  have hcol : (rankOneMatrix (K := F2) u v).col j = v j • u := by
    funext i
    simp [Matrix.col, rankOneMatrix, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [Matrix.vecMul_apply, hcol, dotProduct_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_comm (v j) (ν ⬝ᵥ u)]

lemma mulVec_rankOneMatrix (μ u v : Fin 6 → F2) :
    Matrix.mulVec (rankOneMatrix (K := F2) u v) μ = (μ ⬝ᵥ v) • u := by
  funext i
  have hrow : (rankOneMatrix (K := F2) u v).row i = u i • v := by
    funext j
    simp [Matrix.row, rankOneMatrix, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec_apply, hrow, smul_dotProduct, dotProduct_comm v μ]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_comm (u i) (μ ⬝ᵥ v)]

/-! ## The rank-one span `L_0` and its annihilator -/

def entryTripleDual (k : Fin 3) : Module.Dual F2 (KNf F2) :=
  if k = 0 then (entryL (K := F2) 1 4).comp (KNf F2).subtype
  else if k = 1 then (entryL (K := F2) 3 4).comp (KNf F2).subtype
  else (entryL (K := F2) 4 5).comp (KNf F2).subtype

def entryTriple : KNf F2 →ₗ[F2] (Fin 3 → F2) :=
  LinearMap.pi entryTripleDual

def N3 : Submodule F2 (Module.Dual F2 (KNf F2)) :=
  Submodule.span F2 (Set.range entryTripleDual)

def tripleLift (y : Fin 3 → F2) : Mat6 F2 :=
  fun i j =>
    if i = 1 ∧ j = 4 then y 0
    else if i = 3 ∧ j = 5 then y 0
    else if i = 3 ∧ j = 4 then y 1
    else if i = 4 ∧ j = 5 then y 2
    else if i = 1 ∧ j = 3 then y 1 + y 2
    else 0

lemma tripleLift_mem_KNf (y : Fin 3 → F2) : tripleLift y ∈ KNf F2 := by
  rw [mem_KNf]
  have htrace : (∑ i : Fin 6, tripleLift y i i) = 0 := by
    rw [Fin.sum_univ_six]
    simp [tripleLift]
  have h02 : tripleLift y 0 2 = 0 := by simp [tripleLift]
  have h15 : tripleLift y 1 5 = 0 := by simp [tripleLift]
  have h1435 : tripleLift y 1 4 + tripleLift y 3 5 = 0 := by
    simp [tripleLift, add_self_eq_zero_of_f2]
  have h133445 : tripleLift y 1 3 + tripleLift y 3 4 + tripleLift y 4 5 = 0 := by
    have hcomb : (y 1 + y 2) + y 1 + y 2 = 0 := by
      calc
        (y 1 + y 2) + y 1 + y 2 = (y 1 + y 1) + (y 2 + y 2) := by abel
        _ = 0 := by
          rw [add_self_eq_zero_of_f2, add_self_eq_zero_of_f2, add_zero]
    simpa [tripleLift] using hcomb
  exact ⟨htrace, h02, h15, h1435, h133445⟩

lemma entryTriple_tripleLift (y : Fin 3 → F2) :
    entryTriple ⟨tripleLift y, tripleLift_mem_KNf y⟩ = y := by
  funext k
  fin_cases k <;> simp [entryTriple, entryTripleDual, tripleLift, entryL_apply]

lemma entryTriple_surjective : Function.Surjective entryTriple := by
  intro y
  exact ⟨⟨tripleLift y, tripleLift_mem_KNf y⟩, entryTriple_tripleLift y⟩

lemma finrank_ker_entryTriple :
    Module.finrank F2 (LinearMap.ker entryTriple) = 28 := by
  have h := finrank_ker_of_surjective (K := F2) entryTriple entryTriple_surjective
  rw [finrank_KNf] at h
  exact h.trans (by norm_num)

lemma L0_le_ker_entryTriple : L0 ≤ LinearMap.ker entryTriple := by
  rw [L0, Submodule.span_le]
  rintro A hArank
  change entryTriple A = 0
  obtain ⟨u, v, huv⟩ := exists_rankOne_factor A.1 hArank
  have hK : rankOneMatrix (K := F2) u v ∈ KNf F2 := by
    rw [← huv]
    exact A.2
  have hent := rankOneMatrix_mem_KNf_entries u v hK
  funext k
  fin_cases k
  · have h14 : A.1 1 4 = 0 := by
      simpa [huv] using hent.1
    simpa [entryTriple, entryTripleDual, entryL_apply] using h14
  · have h34 : A.1 3 4 = 0 := by
      simpa [huv] using hent.2.1
    simpa [entryTriple, entryTripleDual, entryL_apply] using h34
  · have h45 : A.1 4 5 = 0 := by
      simpa [huv] using hent.2.2
    simpa [entryTriple, entryTripleDual, entryL_apply] using h45

lemma L0_eq_ker_entryTriple_of_finrank (hfin : Module.finrank F2 L0 = 28) :
    L0 = LinearMap.ker entryTriple :=
  Submodule.eq_of_le_of_finrank_eq L0_le_ker_entryTriple (by rw [hfin, finrank_ker_entryTriple])

lemma mem_N3_of_vanishes_L0 (hfin : Module.finrank F2 L0 = 28)
    (φ : Module.Dual F2 (KNf F2)) (hφ : ∀ A ∈ L0, φ A = 0) : φ ∈ N3 := by
  have hL0eq := L0_eq_ker_entryTriple_of_finrank hfin
  have hle : (⨅ i : Fin 3, LinearMap.ker (entryTripleDual i)) ≤ LinearMap.ker φ := by
    rw [← LinearMap.ker_pi entryTripleDual, show LinearMap.pi entryTripleDual = entryTriple from rfl,
      ← hL0eq]
    intro A hA
    exact LinearMap.mem_ker.mpr (hφ A hA)
  have hmem := mem_span_of_iInf_ker_le_ker (𝕜 := F2)
    (L := entryTripleDual) (K := φ) hle
  simpa [N3] using hmem

/-! ## Bad border cones for rank-two matrices and their images -/

lemma f2_add_add_eq_right (a b : F2) : a + (b + a) = b := by
  rw [show a + (b + a) = b + (a + a) by abel,
    add_self_eq_zero_of_f2, add_zero]

lemma eq_of_add_eq_zero_f2 {V : Type*} [AddCommGroup V] [Module F2 V]
    {x y : V} (h : x + y = 0) : x = y := by
  have hxx : x + x = 0 := add_self_eq_zero_of_f2 x
  calc
    x = x + (x + y) := by rw [h, add_zero]
    _ = (x + x) + y := by abel
    _ = y := by rw [hxx, zero_add]

def badBorderOfXY (A : Mat6 F2) (x y : Fin 6 → F2) : borderU F2 :=
  mkBorderU (A *ᵥ x) (y ᵥ* A) (y ⬝ᵥ (A *ᵥ x))

lemma badBorder_iff_exists_xy (A : Mat6 F2) (hA : A.rank = 2) (B : borderU F2) :
    (emb6to7 A + B.1).rank ≤ 2 ↔
      ∃ x y : Fin 6 → F2,
        A *ᵥ x = borderB B ∧ y ᵥ* A = borderC B ∧
        borderD B = y ⬝ᵥ (A *ᵥ x) := by
  rw [borderU_add_emb_eq_borderCompletion A B]
  constructor
  · intro h
    rcases (borderCompletion_rank_two_iff A hA (borderB B) (borderC B) (borderD B)).mp h with
      ⟨x, y, hx, hy, hd⟩
    exact ⟨x, y, hx, hy, by rw [hx, hd]⟩
  · rintro ⟨x, y, hx, hy, hd⟩
    refine (borderCompletion_rank_two_iff A hA (borderB B) (borderC B) (borderD B)).mpr
      ⟨x, y, hx, hy, ?_⟩
    rw [hx] at hd
    exact hd

lemma badBorderOfXY_bad (A : Mat6 F2) (hA : A.rank = 2)
    (x y : Fin 6 → F2) :
    (emb6to7 A + (badBorderOfXY A x y).1).rank ≤ 2 := by
  apply (badBorder_iff_exists_xy A hA (badBorderOfXY A x y)).mpr
  refine ⟨x, y, ?_, ?_, ?_⟩
  · exact (borderB_mkBorderU (A *ᵥ x) (y ᵥ* A) (y ⬝ᵥ (A *ᵥ x))).symm
  · exact (borderC_mkBorderU (A *ᵥ x) (y ᵥ* A) (y ⬝ᵥ (A *ᵥ x))).symm
  · exact borderD_mkBorderU (A *ᵥ x) (y ᵥ* A) (y ⬝ᵥ (A *ᵥ x))

lemma beta_badBorderOfXY {W : Type*} [AddCommGroup W] [Module F2 W]
    (β : borderU F2 →ₗ[F2] W) (A : Mat6 F2) (x y : Fin 6 → F2) :
    β (badBorderOfXY A x y) =
      (β.comp colBorderU) (A *ᵥ x) + (β.comp rowBorderU) (y ᵥ* A) +
        (y ⬝ᵥ (A *ᵥ x)) • β cornerOne := by
  exact beta_mkBorderU β (A *ᵥ x) (y ᵥ* A) (y ⬝ᵥ (A *ᵥ x))

/-- If the image under `β` of the rank-two bad border cone avoids one point `w`,
then it is contained in the kernel of a nonzero functional on `W`. -/
lemma badBorder_image_separated
    {W : Type*} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
    (hW : Module.finrank F2 W = 2)
    (β : borderU F2 →ₗ[F2] W)
    (A : Mat6 F2) (hA : A.rank = 2)
    (w : W)
    (hw : ∀ B : borderU F2, (emb6to7 A + B.1).rank ≤ 2 → β B ≠ w) :
    ∃ θ : Module.Dual F2 W, θ ≠ 0 ∧
      ∀ B : borderU F2, (emb6to7 A + B.1).rank ≤ 2 → θ (β B) = 0 := by
  let f : (Fin 6 → F2) →ₗ[F2] W := (β.comp colBorderU).comp A.mulVecLin
  let g : (Fin 6 → F2) →ₗ[F2] W := (β.comp rowBorderU).comp A.vecMulLinear
  let δ : W := β cornerOne
  have hfval : ∀ x : Fin 6 → F2, f x = (β.comp colBorderU) (A *ᵥ x) := by
    intro x
    rfl
  have hgval : ∀ y : Fin 6 → F2, g y = (β.comp rowBorderU) (y ᵥ* A) := by
    intro y
    simp only [g, LinearMap.comp_apply, Matrix.vecMulLinear_apply]
  have hβxy : ∀ x y : Fin 6 → F2,
      β (badBorderOfXY A x y) =
        f x + g y + (y ⬝ᵥ (A *ᵥ x)) • δ := by
    intro x y
    have h := beta_badBorderOfXY β A x y
    rw [← hfval x, ← hgval y] at h
    exact h
  have hT_bad : ∀ B : borderU F2, (emb6to7 A + B.1).rank ≤ 2 →
      ∃ x y : Fin 6 → F2,
        β B = f x + g y + (y ⬝ᵥ (A *ᵥ x)) • δ := by
    intro B hB
    rcases (badBorder_iff_exists_xy A hA B).mp hB with ⟨x, y, hx, hy, hd⟩
    refine ⟨x, y, ?_⟩
    calc
      β B = β (mkBorderU (borderB B) (borderC B) (borderD B)) := by
        rw [← borderU_eq_mkBorderU B]
      _ = (β.comp colBorderU) (borderB B) + (β.comp rowBorderU) (borderC B) +
            (borderD B) • β cornerOne := beta_mkBorderU β _ _ _
      _ = f x + g y + (y ⬝ᵥ (A *ᵥ x)) • δ := by
        rw [← hx, ← hy, hd, ← hfval x, ← hgval y]
  have hnotw : ∀ x y : Fin 6 → F2,
      f x + g y + (y ⬝ᵥ (A *ᵥ x)) • δ ≠ w := by
    intro x y heq
    apply hw (badBorderOfXY A x y) (badBorderOfXY_bad A hA x y)
    rw [hβxy x y]
    exact heq
  by_cases hδ0 : δ = 0
  · let U : Submodule F2 W := LinearMap.range f ⊔ LinearMap.range g
    have hw_notU : w ∉ U := by
      intro hwU
      rcases Submodule.mem_sup.mp hwU with ⟨wf, hwf, wg, hwg, hsum⟩
      rcases hwf with ⟨x, hx⟩
      rcases hwg with ⟨y, hy⟩
      apply hnotw x y
      rw [hδ0, smul_zero, add_zero, hx, hy]
      exact hsum
    have hUne : U ≠ ⊤ := by
      intro htop
      apply hw_notU
      rw [htop]
      trivial
    obtain ⟨v, hv⟩ := exists_not_mem_of_ne_top hUne
    obtain ⟨θ, hθv, hθU⟩ := exists_dual_eq_one_of_not_mem U hv
    refine ⟨θ, ?_, ?_⟩
    · intro hθzero
      have h10 : (1 : F2) = 0 := by
        rw [← hθv, hθzero]
        rfl
      norm_num at h10
    · intro B hB
      rcases hT_bad B hB with ⟨x, y, hBxy⟩
      rw [hBxy, hδ0, smul_zero, add_zero]
      have hfxU : f x ∈ U := Submodule.mem_sup_left (LinearMap.mem_range_self f x)
      have hgyU : g y ∈ U := Submodule.mem_sup_right (LinearMap.mem_range_self g y)
      rw [map_add, hθU _ hfxU, hθU _ hgyU, add_zero]
  · have hspan_ne_top : (F2 ∙ δ : Submodule F2 W) ≠ ⊤ := by
      intro htop
      have hfin : Module.finrank F2 (F2 ∙ δ) = 1 :=
        finrank_span_singleton (K := F2) hδ0
      rw [htop, finrank_top, hW] at hfin
      norm_num at hfin
    obtain ⟨v, hv⟩ := exists_not_mem_of_ne_top hspan_ne_top
    obtain ⟨θ0, hθ0v, hθ0span⟩ :=
      exists_dual_eq_one_of_not_mem (F2 ∙ δ) hv
    have hθ0δ : θ0 δ = 0 := by
      exact hθ0span δ (Submodule.mem_span_singleton_self δ)
    have hθ0ne : θ0 ≠ 0 := by
      intro hzero
      have h10 : (1 : F2) = 0 := by
        rw [← hθ0v, hzero]
        rfl
      norm_num at h10
    have hδnotbot : δ ∉ (⊥ : Submodule F2 W) := by
      rw [Submodule.mem_bot]
      exact hδ0
    obtain ⟨θ1, hθ1δ, _⟩ :=
      exists_dual_eq_one_of_not_mem (⊥ : Submodule F2 W) hδnotbot
    let T : (Fin 6 → F2) → (Fin 6 → F2) → W := fun x y =>
      f x + g y + (y ⬝ᵥ (A *ᵥ x)) • δ
    have hθ0T : ∀ x y : Fin 6 → F2,
        θ0 (T x y) = (θ0.comp f) x + (θ0.comp g) y := by
      intro x y
      simp only [T, map_add, map_smul, LinearMap.comp_apply, hθ0δ,
        smul_eq_mul, mul_zero, add_zero]
    by_cases hall : ∀ x y : Fin 6 → F2, θ0 (T x y) = 0
    · refine ⟨θ0, hθ0ne, ?_⟩
      intro B hB
      rcases hT_bad B hB with ⟨x, y, hBxy⟩
      rw [hBxy]
      exact hall x y
    · exfalso
      have hαγne : θ0.comp f ≠ 0 ∨ θ0.comp g ≠ 0 := by
        by_contra hboth
        apply hall
        intro x y
        have hα0 : θ0.comp f = 0 := by
          by_contra hα
          exact hboth (Or.inl hα)
        have hγ0 : θ0.comp g = 0 := by
          by_contra hγ
          exact hboth (Or.inr hγ)
        rw [hθ0T x y, hα0, hγ0]
        simp only [LinearMap.zero_apply, add_zero]
      let α : (Fin 6 → F2) →ₗ[F2] F2 := θ0.comp f
      let γ : (Fin 6 → F2) →ₗ[F2] F2 := θ0.comp g
      have hθ0T' : ∀ x y : Fin 6 → F2, θ0 (T x y) = α x + γ y := hθ0T
      have hkerθ0 : LinearMap.ker θ0 = F2 ∙ δ :=
        ker_eq_span_singleton_of_finrank_two hW θ0 hθ0ne hδ0 hθ0δ
      have hstep : ∀ (x y y0 : Fin 6 → F2) (target : W),
          θ0 (T x y) = θ0 target → γ y0 = 0 →
          θ1 (g y0) + y0 ⬝ᵥ (A *ᵥ x) = 1 →
          target = T x y ∨ target = T x (y + y0) := by
        intro x y y0 target hTz hγy0 hD1
        let Dvec : W := g y0 + (y0 ⬝ᵥ (A *ᵥ x)) • δ
        have hT2_eq : T x (y + y0) = T x y + Dvec := by
          change f x + g (y + y0) + ((y + y0) ⬝ᵥ (A *ᵥ x)) • δ =
            (f x + g y + (y ⬝ᵥ (A *ᵥ x)) • δ) +
              (g y0 + (y0 ⬝ᵥ (A *ᵥ x)) • δ)
          rw [map_add g y y0, add_dotProduct, add_smul]
          abel
        have hDker : Dvec ∈ LinearMap.ker θ0 := by
          rw [LinearMap.mem_ker]
          simp only [Dvec, map_add, map_smul, hθ0δ, smul_eq_mul,
            mul_zero, add_zero]
          exact hγy0
        rw [hkerθ0] at hDker
        rcases Submodule.mem_span_singleton.mp hDker with ⟨a, ha⟩
        have hDvec_eq : Dvec = δ := by
          have hval : a = 1 := by
            have hθ1a := congrArg θ1 ha
            rw [map_smul, hθ1δ, smul_eq_mul, mul_one] at hθ1a
            have hDvec1 : θ1 Dvec = 1 := by
              simp only [Dvec, map_add, map_smul, hθ1δ, smul_eq_mul, mul_one]
              exact hD1
            rw [hDvec1] at hθ1a
            exact hθ1a
          rw [← ha, hval, one_smul]
        have hT2delta : T x (y + y0) = T x y + δ := by
          rw [hT2_eq, hDvec_eq]
        have hsumker : T x y + target ∈ LinearMap.ker θ0 := by
          rw [LinearMap.mem_ker, map_add, hTz, add_self_eq_zero_of_f2]
        rw [hkerθ0] at hsumker
        rcases Submodule.mem_span_singleton.mp hsumker with ⟨b, hb⟩
        rcases f2_eq_zero_or_one b with hb0 | hb1
        · rw [hb0, zero_smul] at hb
          left
          exact (eq_of_add_eq_zero_f2 hb.symm).symm
        · rw [hb1, one_smul] at hb
          right
          rw [hT2delta]
          have hz0 : target + (T x y + δ) = 0 := by
            rw [show target + (T x y + δ) = (T x y + target) + δ by abel]
            rw [← hb, add_self_eq_zero_of_f2]
          exact eq_of_add_eq_zero_f2 hz0
      have hyes : ∀ target : W, ∃ x y : Fin 6 → F2, T x y = target := by
        intro target
        let ε : F2 := θ0 target
        by_cases hγzero : γ = 0
        · have hαne : α ≠ 0 := by
            rcases hαγne with hα | hγ
            · exact hα
            · exact absurd hγzero hγ
          let Col : Submodule F2 (Fin 6 → F2) := LinearMap.range A.mulVecLin
          have hColfin : Module.finrank F2 Col = 2 := by
            change Module.finrank F2 (LinearMap.range A.mulVecLin) = 2
            rw [Matrix.finrank_range_mulVecLin, hA]
          let αcol : Col →ₗ[F2] F2 :=
            (θ0.comp (β.comp colBorderU)).comp Col.subtype
          have hαcolne : αcol ≠ 0 := by
            intro hzero
            apply hαne
            apply LinearMap.ext
            intro x
            have hmem : A *ᵥ x ∈ Col := ⟨x, rfl⟩
            have hval : αcol ⟨A *ᵥ x, hmem⟩ = 0 := by rw [hzero]; rfl
            have hαx : α x = αcol ⟨A *ᵥ x, hmem⟩ := rfl
            rw [hαx, hval]
            rfl
          obtain ⟨k, hkne, hαk⟩ :=
            exists_nonzero_mem_ker_of_finrank_two hColfin αcol hαcolne
          let kvec : Fin 6 → F2 := k.1
          have hkvecne : kvec ≠ 0 := by
            intro hzero
            apply hkne
            apply Subtype.ext
            exact hzero
          rcases k.2 with ⟨xk, hxk⟩
          have hAxk : A *ᵥ xk = kvec := by
            simpa [Matrix.mulVecLin_apply] using hxk
          have hAxkne : A *ᵥ xk ≠ 0 := by
            rw [hAxk]
            exact hkvecne
          have hαxk : α xk = 0 := by
            have hmem : A *ᵥ xk ∈ Col := ⟨xk, rfl⟩
            have hαxk_eq : α xk = αcol ⟨A *ᵥ xk, hmem⟩ := rfl
            have hsub : (⟨A *ᵥ xk, hmem⟩ : Col) = k := Subtype.ext hAxk
            calc
              α xk = αcol ⟨A *ᵥ xk, hmem⟩ := hαxk_eq
              _ = αcol k := by rw [hsub]
              _ = 0 := hαk
          let D : (Fin 6 → F2) → (Fin 6 → F2) → F2 := fun x y =>
            θ1 (g y) + y ⬝ᵥ (A *ᵥ x)
          have hD_cancel : ∀ x x' : Fin 6 → F2,
              (∀ y, D x y = 0) → (∀ y, D x' y = 0) → A *ᵥ x = A *ᵥ x' := by
            intro x x' hx hx'
            have hdot : ∀ y : Fin 6 → F2, y ⬝ᵥ (A *ᵥ x + A *ᵥ x') = 0 := by
              intro y
              have h1 : θ1 (g y) = y ⬝ᵥ (A *ᵥ x) := by
                exact eq_of_add_eq_zero_f2 (hx y)
              have h2 : θ1 (g y) = y ⬝ᵥ (A *ᵥ x') := by
                exact eq_of_add_eq_zero_f2 (hx' y)
              rw [dotProduct_add, ← h1, h2]
              exact add_self_eq_zero_of_f2 _
            have hvec0 : A *ᵥ x + A *ᵥ x' = 0 := by
              funext i
              have hi := hdot (stdVec6 i)
              rw [stdVec6_dotProduct] at hi
              exact hi
            exact eq_of_add_eq_zero_f2 hvec0
          have hx_exists : ∃ x : Fin 6 → F2, α x = ε ∧ ∃ y, D x y ≠ 0 := by
            rcases f2_eq_zero_or_one ε with hε0 | hε1
            · rw [hε0]
              by_cases hD0 : ∃ y, D 0 y ≠ 0
              · refine ⟨0, ?_, hD0⟩
                exact map_zero α
              · have hD0zero : ∀ y, D 0 y = 0 := by
                  intro y
                  by_contra hne
                  exact hD0 ⟨y, hne⟩
                refine ⟨xk, hαxk, ?_⟩
                by_contra hno
                have hDxk : ∀ y, D xk y = 0 := by
                  intro y
                  by_contra hne
                  exact hno ⟨y, hne⟩
                have hEq := hD_cancel 0 xk hD0zero hDxk
                apply hAxkne
                have h0 : A *ᵥ (0 : Fin 6 → F2) = 0 := by
                  simp only [Matrix.mulVec_zero]
                rw [← hEq, h0]
            · rw [hε1]
              obtain ⟨x1, hx1⟩ := exists_apply_eq_one_of_ne_zero α hαne
              have hx1' : α (x1 + xk) = 1 := by
                rw [map_add, hx1, hαxk, add_zero]
              by_cases hD1 : ∃ y, D x1 y ≠ 0
              · exact ⟨x1, hx1, hD1⟩
              · have hD1zero : ∀ y, D x1 y = 0 := by
                  intro y
                  by_contra hne
                  exact hD1 ⟨y, hne⟩
                refine ⟨x1 + xk, hx1', ?_⟩
                by_contra hno
                have hD1'zero : ∀ y, D (x1 + xk) y = 0 := by
                  intro y
                  by_contra hne
                  exact hno ⟨y, hne⟩
                have hEq := hD_cancel x1 (x1 + xk) hD1zero hD1'zero
                have hxadd : A *ᵥ (x1 + xk) = A *ᵥ x1 + A *ᵥ xk :=
                  Matrix.mulVec_add A x1 xk
                rw [hxadd] at hEq
                apply hAxkne
                have h4 : A *ᵥ x1 + A *ᵥ x1 =
                    A *ᵥ x1 + (A *ᵥ x1 + A *ᵥ xk) :=
                  congrArg (fun u : Fin 6 → F2 => A *ᵥ x1 + u) hEq
                rw [add_self_eq_zero_of_f2, ← add_assoc,
                  add_self_eq_zero_of_f2, zero_add] at h4
                exact h4.symm
          rcases hx_exists with ⟨x, hαx, hxDy⟩
          rcases hxDy with ⟨y0, hy0⟩
          have hD1 : θ1 (g y0) + y0 ⬝ᵥ (A *ᵥ x) = 1 :=
            f2_eq_one_of_ne_zero_s2 hy0
          have hγy0 : γ y0 = 0 := by rw [hγzero]; rfl
          have hθ0T0 : θ0 (T x 0) = θ0 target := by
            rw [hθ0T']
            change α x + γ 0 = θ0 target
            rw [map_zero γ, add_zero, hαx]
          rcases hstep x 0 y0 target hθ0T0 hγy0 hD1 with hz | hz
          · exact ⟨x, 0, hz.symm⟩
          · exact ⟨x, 0 + y0, hz.symm⟩
        · have hγne : γ ≠ 0 := hγzero
          let Row : Submodule F2 (Fin 6 → F2) := LinearMap.range A.vecMulLinear
          have hRowfin : Module.finrank F2 Row = 2 := by
            change Module.finrank F2 (LinearMap.range A.vecMulLinear) = 2
            rw [range_vecMulLinear, Matrix.finrank_span_range_row, hA]
          let γrow : Row →ₗ[F2] F2 :=
            (θ0.comp (β.comp rowBorderU)).comp Row.subtype
          have hγrowne : γrow ≠ 0 := by
            intro hrow0
            apply hγne
            apply LinearMap.ext
            intro y
            have hmem : y ᵥ* A ∈ Row := ⟨y, rfl⟩
            have hrowval : γrow ⟨y ᵥ* A, hmem⟩ = 0 := by
              rw [hrow0]
              rfl
            have hγy : γ y = γrow ⟨y ᵥ* A, hmem⟩ := rfl
            rw [hγy, hrowval]
            rfl
          obtain ⟨c0, hc0ne, hγc0⟩ :=
            exists_nonzero_mem_ker_of_finrank_two hRowfin γrow hγrowne
          let cvec : Fin 6 → F2 := c0.1
          have hcvecne : cvec ≠ 0 := by
            intro hzero
            apply hc0ne
            apply Subtype.ext
            exact hzero
          rcases c0.2 with ⟨y0, hy0⟩
          have hy0A : y0 ᵥ* A = cvec := by
            simpa [Matrix.vecMulLinear_apply] using hy0
          have hγy0 : γ y0 = 0 := by
            have hγy0eq : γ y0 = γrow c0 := by
              change θ0 ((β.comp rowBorderU) (y0 ᵥ* A)) =
                θ0 ((β.comp rowBorderU) cvec)
              rw [hy0A]
            rw [hγy0eq, hγc0]
          let a : F2 := 1 + θ1 (g y0)
          obtain ⟨x, hxdot⟩ := exists_dotProduct_eq_of_ne_zero hcvecne a
          have hD1 : θ1 (g y0) + y0 ⬝ᵥ (A *ᵥ x) = 1 := by
            have hdot : y0 ⬝ᵥ (A *ᵥ x) = (y0 ᵥ* A) ⬝ᵥ x := by
              calc
                y0 ⬝ᵥ (A *ᵥ x) = ∑ j : Fin 6, (y0 ᵥ* A) j * x j :=
                  (sum_vecMul_mul_dotProduct A x y0).symm
                _ = (y0 ᵥ* A) ⬝ᵥ x := rfl
            rw [hdot, hy0A, hxdot]
            change θ1 (g y0) + (1 + θ1 (g y0)) = 1
            exact f2_add_add_eq_right (θ1 (g y0)) 1
          obtain ⟨y, hy⟩ := exists_apply_eq_of_ne_zero γ hγne (ε + α x)
          have hθ0Ty : θ0 (T x y) = θ0 target := by
            rw [hθ0T', hy]
            change α x + (ε + α x) = ε
            exact f2_add_add_eq_right (α x) ε
          rcases hstep x y y0 target hθ0Ty hγy0 hD1 with hz | hz
          · exact ⟨x, y, hz.symm⟩
          · exact ⟨x, y + y0, hz.symm⟩
      rcases hyes w with ⟨x, y, hxy⟩
      exact hnotw x y hxy

/-! ## The subspaces attached to the rank-one bad border image -/

def badE {W : Type*} [AddCommGroup W] [Module F2 W]
    (β : borderU F2 →ₗ[F2] W) (u : Fin 6 → F2) : Submodule F2 W :=
  LinearMap.range ((β.comp colBorderU).comp
      (Submodule.subtype (Submodule.span F2 ({u} : Set (Fin 6 → F2))))) ⊔
    LinearMap.range (β.comp rowBorderU) ⊔
    Submodule.span F2 ({β cornerOne} : Set W)

def badF {W : Type*} [AddCommGroup W] [Module F2 W]
    (β : borderU F2 →ₗ[F2] W) (v : Fin 6 → F2) : Submodule F2 W :=
  LinearMap.range ((β.comp rowBorderU).comp
      (Submodule.subtype (Submodule.span F2 ({v} : Set (Fin 6 → F2))))) ⊔
    LinearMap.range (β.comp colBorderU) ⊔
    Submodule.span F2 ({β cornerOne} : Set W)

lemma two_dim_sup_decomposition {W : Type*}
    [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
    (hW : Module.finrank F2 W = 2)
    {S T D Su Tv E F : Submodule F2 W}
    (hSuS : Su ≤ S) (hTvT : Tv ≤ T)
    (hEdef : E = Su ⊔ T ⊔ D) (hFdef : F = Tv ⊔ S ⊔ D)
    (hSTD : S ⊔ T ⊔ D = ⊤)
    (hEne : E ≠ ⊤) (hFne : F ≠ ⊤) :
    D = ⊥ ∧ Su = ⊥ ∧ Tv = ⊥ ∧
      Module.finrank F2 S = 1 ∧ Module.finrank F2 T = 1 ∧
      S ⊓ T = ⊥ ∧ S ⊔ T = ⊤ := by
  have hEfin_le : Module.finrank F2 E ≤ 1 := by
    have h := Submodule.finrank_lt (K := F2) (V := W) hEne
    rw [hW] at h
    linarith
  have hFfin_le : Module.finrank F2 F ≤ 1 := by
    have h := Submodule.finrank_lt (K := F2) (V := W) hFne
    rw [hW] at h
    linarith
  have hT_le_E : T ≤ E := by
    rw [hEdef]
    exact le_trans le_sup_right le_sup_left
  have hD_le_E : D ≤ E := by
    rw [hEdef]
    exact le_sup_right
  have hS_le_F : S ≤ F := by
    rw [hFdef]
    exact le_trans le_sup_right le_sup_left
  have hD_le_F : D ≤ F := by
    rw [hFdef]
    exact le_sup_right
  have hT_le_E' := hT_le_E
  have hD_fin_le : Module.finrank F2 D ≤ 1 :=
    le_trans (Submodule.finrank_mono hD_le_E) hEfin_le
  have hS_fin_le : Module.finrank F2 S ≤ 1 :=
    le_trans (Submodule.finrank_mono hS_le_F) hFfin_le
  have hT_fin_le : Module.finrank F2 T ≤ 1 :=
    le_trans (Submodule.finrank_mono hT_le_E) hEfin_le
  have hDbot : D = ⊥ := by
    by_contra hDne
    have hD_fin_pos : 1 ≤ Module.finrank F2 D :=
      Submodule.one_le_finrank_iff.mpr hDne
    have hD_fin : Module.finrank F2 D = 1 :=
      le_antisymm hD_fin_le hD_fin_pos
    have hTD_le_E : T ⊔ D ≤ E := sup_le hT_le_E hD_le_E
    have hTD_fin_le : Module.finrank F2 ↥(T ⊔ D) ≤ 1 :=
      le_trans (Submodule.finrank_mono hTD_le_E) hEfin_le
    have hD_le_TD : D ≤ T ⊔ D := le_sup_right
    have hTD_fin_ge : 1 ≤ Module.finrank F2 ↥(T ⊔ D) := by
      have h := Submodule.finrank_mono hD_le_TD
      rwa [hD_fin] at h
    have hTD_fin : Module.finrank F2 ↥(T ⊔ D) = 1 :=
      le_antisymm hTD_fin_le hTD_fin_ge
    have hD_eq_TD : D = T ⊔ D :=
      Submodule.eq_of_le_of_finrank_eq hD_le_TD (by rw [hD_fin, hTD_fin])
    have hT_le_D : T ≤ D := by
      rw [hD_eq_TD]
      exact le_sup_left
    have hSD_le_F : S ⊔ D ≤ F := sup_le hS_le_F hD_le_F
    have hSD_fin_le : Module.finrank F2 ↥(S ⊔ D) ≤ 1 :=
      le_trans (Submodule.finrank_mono hSD_le_F) hFfin_le
    have hD_le_SD : D ≤ S ⊔ D := le_sup_right
    have hSD_fin_ge : 1 ≤ Module.finrank F2 ↥(S ⊔ D) := by
      have h := Submodule.finrank_mono hD_le_SD
      rwa [hD_fin] at h
    have hSD_fin : Module.finrank F2 ↥(S ⊔ D) = 1 :=
      le_antisymm hSD_fin_le hSD_fin_ge
    have hD_eq_SD : D = S ⊔ D :=
      Submodule.eq_of_le_of_finrank_eq hD_le_SD (by rw [hD_fin, hSD_fin])
    have hS_le_D : S ≤ D := by
      rw [hD_eq_SD]
      exact le_sup_left
    have htop_le_D : (⊤ : Submodule F2 W) ≤ D := by
      rw [← hSTD]
      exact sup_le (sup_le hS_le_D hT_le_D) le_rfl
    have hDtop : D = ⊤ := top_unique htop_le_D
    have hDfin2 : Module.finrank F2 D = 2 := by
      rw [hDtop, finrank_top, hW]
    linarith
  have hSTtop : S ⊔ T = ⊤ := by
    have h := hSTD
    rw [hDbot, sup_bot_eq] at h
    exact h
  have hSne_bot : S ≠ ⊥ := by
    intro hSbot
    have hTtop : T = ⊤ := by
      have h := hSTtop
      rw [hSbot, bot_sup_eq] at h
      exact h
    have hTfin2 : Module.finrank F2 T = 2 := by
      rw [hTtop, finrank_top, hW]
    linarith
  have hTne_bot : T ≠ ⊥ := by
    intro hTbot
    have hStop : S = ⊤ := by
      have h := hSTtop
      rw [hTbot, sup_bot_eq] at h
      exact h
    have hSfin2 : Module.finrank F2 S = 2 := by
      rw [hStop, finrank_top, hW]
    linarith
  have hSfin : Module.finrank F2 S = 1 :=
    le_antisymm hS_fin_le (Submodule.one_le_finrank_iff.mpr hSne_bot)
  have hTfin : Module.finrank F2 T = 1 :=
    le_antisymm hT_fin_le (Submodule.one_le_finrank_iff.mpr hTne_bot)
  have hInfbot : S ⊓ T = ⊥ := by
    have hrank := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [hSTtop, finrank_top, hW, hSfin, hTfin] at hrank
    have hInfFin : Module.finrank F2 ↥(S ⊓ T : Submodule F2 W) = 0 := by linarith
    exact Submodule.finrank_eq_zero.mp hInfFin
  have hSu_le_E : Su ≤ E := by
    rw [hEdef]
    exact le_trans le_sup_left le_sup_left
  have hE_fin_le := hEfin_le
  have hE_ge_T : 1 ≤ Module.finrank F2 E := by
    have h := Submodule.finrank_mono hT_le_E
    rwa [hTfin] at h
  have hEfin : Module.finrank F2 E = 1 := le_antisymm hE_fin_le hE_ge_T
  have hE_eq_T : E = T :=
    (Submodule.eq_of_le_of_finrank_eq hT_le_E (by rw [hEfin, hTfin])).symm
  have hSu_le_T : Su ≤ T := by
    rw [← hE_eq_T]
    exact hSu_le_E
  have hSu_le_inf : Su ≤ S ⊓ T := le_inf hSuS hSu_le_T
  have hSubot : Su = ⊥ := by
    rw [hInfbot] at hSu_le_inf
    exact le_bot_iff.mp hSu_le_inf
  have hTv_le_F : Tv ≤ F := by
    rw [hFdef]
    exact le_trans le_sup_left le_sup_left
  have hF_ge_S : 1 ≤ Module.finrank F2 F := by
    have h := Submodule.finrank_mono hS_le_F
    rwa [hSfin] at h
  have hFfin : Module.finrank F2 F = 1 := le_antisymm hFfin_le hF_ge_S
  have hF_eq_S : F = S :=
    (Submodule.eq_of_le_of_finrank_eq hS_le_F (by rw [hFfin, hSfin])).symm
  have hTv_le_S : Tv ≤ S := by
    rw [← hF_eq_S]
    exact hTv_le_F
  have hTv_le_inf : Tv ≤ S ⊓ T := le_inf hTv_le_S hTvT
  have hTvbot : Tv = ⊥ := by
    rw [hInfbot] at hTv_le_inf
    exact le_bot_iff.mp hTv_le_inf
  exact ⟨hDbot, hSubot, hTvbot, hSfin, hTfin, hInfbot, hSTtop⟩

lemma rankOne_border_normal_form
    {W : Type*} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
    (β : borderU F2 →ₗ[F2] W)
    (hβsurj : Function.Surjective β)
    (hW : Module.finrank F2 W = 2)
    (u v : Fin 6 → F2)
    (hrank : (rankOneMatrix (K := F2) u v).rank = 1)
    (w : W)
    (hnotE : w ∉ badE β u) (hnotF : w ∉ badF β v) :
    ∃ μ ν : Fin 6 → F2, ∃ y1 y2 : W,
      μ ≠ 0 ∧ ν ≠ 0 ∧ y1 ≠ 0 ∧ y2 ≠ 0 ∧
      β cornerOne = 0 ∧
      (∀ x : Fin 6 → F2, (β.comp colBorderU) x = (ν ⬝ᵥ x) • y1) ∧
      (∀ y : Fin 6 → F2, (β.comp rowBorderU) y = (μ ⬝ᵥ y) • y2) ∧
      (∀ z : W, ∃ a b : F2, z = a • y1 + b • y2) ∧
      (β.comp colBorderU) u = 0 ∧ (β.comp rowBorderU) v = 0 := by
  let S : Submodule F2 W := LinearMap.range (β.comp colBorderU)
  let T : Submodule F2 W := LinearMap.range (β.comp rowBorderU)
  let D : Submodule F2 W := Submodule.span F2 ({β cornerOne} : Set W)
  let Su : Submodule F2 W := LinearMap.range ((β.comp colBorderU).comp
    (Submodule.subtype (Submodule.span F2 ({u} : Set (Fin 6 → F2)))))
  let Tv : Submodule F2 W := LinearMap.range ((β.comp rowBorderU).comp
    (Submodule.subtype (Submodule.span F2 ({v} : Set (Fin 6 → F2)))))
  have hSuS : Su ≤ S := by
    intro x hx
    rcases hx with ⟨s, hs⟩
    exact ⟨s.1, by simpa [LinearMap.comp_apply] using hs⟩
  have hTvT : Tv ≤ T := by
    intro x hx
    rcases hx with ⟨s, hs⟩
    exact ⟨s.1, by simpa [LinearMap.comp_apply] using hs⟩
  have hEdef : badE β u = Su ⊔ T ⊔ D := rfl
  have hFdef : badF β v = Tv ⊔ S ⊔ D := rfl
  have hSTD : S ⊔ T ⊔ D = ⊤ := by
    apply top_unique
    intro z hz
    rcases hβsurj z with ⟨B, rfl⟩
    rw [borderU_eq_mkBorderU B, beta_mkBorderU β]
    have hb : (β.comp colBorderU) (borderB B) ∈ S :=
      LinearMap.mem_range_self _ _
    have hc : (β.comp rowBorderU) (borderC B) ∈ T :=
      LinearMap.mem_range_self _ _
    have hd : (borderD B) • β cornerOne ∈ D := by
      exact Submodule.smul_mem D (borderD B)
        (Submodule.subset_span (Set.mem_singleton _))
    have h1 : (β.comp colBorderU) (borderB B) +
        (β.comp rowBorderU) (borderC B) ∈ S ⊔ T :=
      Submodule.add_mem_sup hb hc
    have h2 : (β.comp colBorderU) (borderB B) +
        (β.comp rowBorderU) (borderC B) +
        (borderD B) • β cornerOne ∈ (S ⊔ T) ⊔ D :=
      Submodule.add_mem_sup h1 hd
    exact h2
  have hEne : badE β u ≠ ⊤ := by
    intro htop
    apply hnotE
    rw [htop]
    trivial
  have hFne : badF β v ≠ ⊤ := by
    intro htop
    apply hnotF
    rw [htop]
    trivial
  rcases two_dim_sup_decomposition hW hSuS hTvT hEdef hFdef hSTD hEne hFne with
    ⟨hDbot, hSubot, hTvbot, hSfin, hTfin, hInfbot, hSTtop⟩
  have hSne : S ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hSfin
    norm_num at hSfin
  have hTne : T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hTfin
    norm_num at hTfin
  have hcompl : IsCompl S T := IsCompl.of_eq hInfbot hSTtop
  let eS : S ≃ₗ[F2] F2 :=
    LinearEquiv.ofFinrankEq S F2 (by rw [hSfin, Module.finrank_self])
  obtain ⟨y1S, hy1S_e⟩ := eS.surjective 1
  have hy1Sne : y1S ≠ 0 := by
    intro hzero
    have h0 : eS y1S = 0 := by rw [hzero, map_zero]
    rw [hy1S_e] at h0
    norm_num at h0
  let y1 : W := y1S.1
  have hy1S_mem : y1 ∈ S := y1S.2
  have hy1ne : y1 ≠ 0 := by
    intro hzero
    apply hy1Sne
    apply Subtype.ext
    exact hzero
  have hSspan : S = F2 ∙ y1 :=
    eq_span_singleton_of_mem_of_finrank_eq_one hSfin hy1S_mem hy1ne
  let coordS : W →ₗ[F2] F2 :=
    LinearMap.ofIsCompl hcompl eS.toLinearMap (0 : T →ₗ[F2] F2)
  have hcoordS_y1 : coordS y1 = 1 := by
    change LinearMap.ofIsCompl hcompl eS.toLinearMap (0 : T →ₗ[F2] F2) (y1S : W) = 1
    rw [LinearMap.ofIsCompl_apply_left]
    exact hy1S_e
  have hcoordS_rep : ∀ s ∈ S, s = (coordS s) • y1 := by
    intro s hs
    rw [hSspan] at hs
    rcases Submodule.mem_span_singleton.mp hs with ⟨a, ha⟩
    have hcs : coordS s = a := by
      rw [← ha, map_smul, hcoordS_y1, smul_eq_mul, mul_one]
    rw [hcs, ← ha]
  let eT : T ≃ₗ[F2] F2 :=
    LinearEquiv.ofFinrankEq T F2 (by rw [hTfin, Module.finrank_self])
  obtain ⟨y2T, hy2T_e⟩ := eT.surjective 1
  have hy2Tne : y2T ≠ 0 := by
    intro hzero
    have h0 : eT y2T = 0 := by rw [hzero, map_zero]
    rw [hy2T_e] at h0
    norm_num at h0
  let y2 : W := y2T.1
  have hy2T_mem : y2 ∈ T := y2T.2
  have hy2ne : y2 ≠ 0 := by
    intro hzero
    apply hy2Tne
    apply Subtype.ext
    exact hzero
  have hTspan : T = F2 ∙ y2 :=
    eq_span_singleton_of_mem_of_finrank_eq_one hTfin hy2T_mem hy2ne
  let coordT : W →ₗ[F2] F2 :=
    LinearMap.ofIsCompl hcompl (0 : S →ₗ[F2] F2) eT.toLinearMap
  have hcoordT_y2 : coordT y2 = 1 := by
    change LinearMap.ofIsCompl hcompl (0 : S →ₗ[F2] F2) eT.toLinearMap (y2T : W) = 1
    rw [LinearMap.ofIsCompl_apply_right]
    exact hy2T_e
  have hcoordT_rep : ∀ t ∈ T, t = (coordT t) • y2 := by
    intro t ht
    rw [hTspan] at ht
    rcases Submodule.mem_span_singleton.mp ht with ⟨a, ha⟩
    have hct : coordT t = a := by
      rw [← ha, map_smul, hcoordT_y2, smul_eq_mul, mul_one]
    rw [hct, ← ha]
  let νlin : Module.Dual F2 (Fin 6 → F2) := coordS.comp (β.comp colBorderU)
  let μlin : Module.Dual F2 (Fin 6 → F2) := coordT.comp (β.comp rowBorderU)
  have hβb_lin : ∀ x : Fin 6 → F2,
      (β.comp colBorderU) x = (νlin x) • y1 := by
    intro x
    exact hcoordS_rep _ (LinearMap.mem_range_self (β.comp colBorderU) x)
  have hβc_lin : ∀ y : Fin 6 → F2,
      (β.comp rowBorderU) y = (μlin y) • y2 := by
    intro y
    exact hcoordT_rep _ (LinearMap.mem_range_self (β.comp rowBorderU) y)
  have hνlinne : νlin ≠ 0 := by
    rcases hy1S_mem with ⟨x0, hx0⟩
    intro hzero
    have h1 : νlin x0 = 1 := by
      change coordS ((β.comp colBorderU) x0) = 1
      rw [hx0, hcoordS_y1]
    rw [hzero] at h1
    norm_num at h1
  have hμlinne : μlin ≠ 0 := by
    rcases hy2T_mem with ⟨y0, hy0⟩
    intro hzero
    have h1 : μlin y0 = 1 := by
      change coordT ((β.comp rowBorderU) y0) = 1
      rw [hy0, hcoordT_y2]
    rw [hzero] at h1
    norm_num at h1
  let ν : Fin 6 → F2 := dualVec6 νlin
  let μ : Fin 6 → F2 := dualVec6 μlin
  have hνne : ν ≠ 0 := by
    intro hzero
    exact hνlinne ((dualVec6_eq_zero_iff νlin).mp hzero)
  have hμne : μ ≠ 0 := by
    intro hzero
    exact hμlinne ((dualVec6_eq_zero_iff μlin).mp hzero)
  have hβb : ∀ x : Fin 6 → F2,
      (β.comp colBorderU) x = (ν ⬝ᵥ x) • y1 := by
    intro x
    rw [← dualVec6_apply νlin x]
    exact hβb_lin x
  have hβc : ∀ y : Fin 6 → F2,
      (β.comp rowBorderU) y = (μ ⬝ᵥ y) • y2 := by
    intro y
    rw [← dualVec6_apply μlin y]
    exact hβc_lin y
  have hβd0 : β cornerOne = 0 := by
    have hmem : β cornerOne ∈ D := Submodule.subset_span (Set.mem_singleton _)
    rw [hDbot] at hmem
    simpa using hmem
  have hspanW : ∀ z : W, ∃ a b : F2, z = a • y1 + b • y2 := by
    intro z
    have hzmem : z ∈ S ⊔ T := by
      rw [hSTtop]
      trivial
    rcases Submodule.mem_sup.mp hzmem with ⟨s, hs, t, ht, hsum⟩
    rw [hSspan] at hs
    rw [hTspan] at ht
    rcases Submodule.mem_span_singleton.mp hs with ⟨a, ha⟩
    rcases Submodule.mem_span_singleton.mp ht with ⟨b, hb⟩
    refine ⟨a, b, ?_⟩
    rw [← hsum, ← ha, ← hb]
  have hbu0 : (β.comp colBorderU) u = 0 := by
    have hmem : (β.comp colBorderU) u ∈ Su := by
      refine ⟨⟨u, Submodule.subset_span (Set.mem_singleton u)⟩, ?_⟩
      rfl
    rw [hSubot] at hmem
    simpa using hmem
  have hcv0 : (β.comp rowBorderU) v = 0 := by
    have hmem : (β.comp rowBorderU) v ∈ Tv := by
      refine ⟨⟨v, Submodule.subset_span (Set.mem_singleton v)⟩, ?_⟩
      rfl
    rw [hTvbot] at hmem
    simpa using hmem
  exact ⟨μ, ν, y1, y2, hμne, hνne, hy1ne, hy2ne, hβd0, hβb, hβc, hspanW, hbu0, hcv0⟩

/-! ## The concrete `s = 2` border map and the rank-one slice analysis -/

def s2BorderW (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) : Submodule F2 (Fin 3 → F2) :=
  LinearMap.range (π.comp (borderUtoVNF F2))

def s2BorderMap (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) :
    borderU F2 →ₗ[F2] s2BorderW π :=
  (π.comp (borderUtoVNF F2)).codRestrict (s2BorderW π) (fun B => ⟨B, rfl⟩)

lemma s2BorderMap_val (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) (B : borderU F2) :
    ((s2BorderMap π B : s2BorderW π) : Fin 3 → F2) =
      π (borderUtoVNF F2 B) := rfl

lemma s2BorderMap_surjective (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) :
    Function.Surjective (s2BorderMap π) := by
  intro z
  rcases z.2 with ⟨B, hB⟩
  exact ⟨B, Subtype.ext hB⟩

lemma not_mem_fiber_of_badBorder
    (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2)
    (hfib : FiberAvoids π b)
    (A : KNf F2) (B : borderU F2)
    (hβB : π (borderUtoVNF F2 B) = b + π (KNftoVNF F2 A))
    (hrank : (emb6to7 A.1 + B.1).rank ≤ 2) : False := by
  let M : VNF F2 := KNftoVNF F2 A + borderUtoVNF F2 B
  have hπM : π M = b := by
    have hsum : π M = π (KNftoVNF F2 A) + π (borderUtoVNF F2 B) := by
      change π (KNftoVNF F2 A + borderUtoVNF F2 B) = _
      rw [map_add]
    calc
      π M = π (KNftoVNF F2 A) + π (borderUtoVNF F2 B) := hsum
      _ = π (KNftoVNF F2 A) + (b + π (KNftoVNF F2 A)) := by rw [hβB]
      _ = b := by
        rw [add_comm b (π (KNftoVNF F2 A)), ← add_assoc,
          add_self_eq_zero_of_f2, zero_add]
  have h3 : 3 ≤ M.1.rank := hfib M hπM
  have hMval : M.1 = emb6to7 A.1 + B.1 := rfl
  rw [hMval] at h3
  linarith

lemma rankOne_slice_not_mem_badE_badF
    (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2)
    (hfib : FiberAvoids π b)
    (A : KNf F2) (u v : Fin 6 → F2)
    (hAeq : A.1 = rankOneMatrix (K := F2) u v)
    (hrank : (rankOneMatrix (K := F2) u v).rank = 1)
    (w : s2BorderW π)
    (hw : (w : Fin 3 → F2) = b + π (KNftoVNF F2 A)) :
    w ∉ badE (s2BorderMap π) u ∧ w ∉ badF (s2BorderMap π) v := by
  let β : borderU F2 →ₗ[F2] s2BorderW π := s2BorderMap π
  constructor
  · intro hmem
    simp only [badE] at hmem
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨s1, hs1, d, hd, hw_eq⟩
    rw [Submodule.mem_sup] at hs1
    rcases hs1 with ⟨su, hsu, t, ht, hs1_eq⟩
    rcases hsu with ⟨x, hx⟩
    let b' : Fin 6 → F2 := x.1
    have hb'span : b' ∈ Submodule.span F2 ({u} : Set (Fin 6 → F2)) := x.2
    have hsu_beta : (β.comp colBorderU) b' = su := by
      simpa [b', LinearMap.comp_apply] using hx
    rcases ht with ⟨c', hc'⟩
    have hc'_beta : (β.comp rowBorderU) c' = t := hc'
    rcases Submodule.mem_span_singleton.mp hd with ⟨a, ha⟩
    let B : borderU F2 := mkBorderU b' c' a
    have hβB : β B = w := by
      calc
        β B = (β.comp colBorderU) b' + (β.comp rowBorderU) c' +
              a • β cornerOne := beta_mkBorderU β b' c' a
        _ = su + t + d := by rw [hsu_beta, hc'_beta, ha]
        _ = s1 + d := by rw [hs1_eq]
        _ = w := hw_eq
    have hbad : (borderCompletion (rankOneMatrix (K := F2) u v) b' c' a).rank ≤ 2 := by
      apply (lem_s2_rank_one_proved u v hrank b' c' a).mpr
      left
      rcases Submodule.mem_span_singleton.mp hb'span with ⟨a', ha'⟩
      exact ⟨a', ha'.symm⟩
    have hrankemb : (emb6to7 A.1 + B.1).rank ≤ 2 := by
      change (emb6to7 A.1 + borderCompletion (0 : Mat6 F2) b' c' a).rank ≤ 2
      rw [← borderCompletion_eq_emb_add, hAeq]
      exact hbad
    have hβval : π (borderUtoVNF F2 B) = b + π (KNftoVNF F2 A) := by
      have hval := congrArg Subtype.val hβB
      change π (borderUtoVNF F2 B) = (w : Fin 3 → F2) at hval
      rw [hw] at hval
      exact hval
    exact not_mem_fiber_of_badBorder π b hfib A B hβval hrankemb
  · intro hmem
    simp only [badF] at hmem
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨s1, hs1, d, hd, hw_eq⟩
    rw [Submodule.mem_sup] at hs1
    rcases hs1 with ⟨tv, htv, t, ht, hs1_eq⟩
    rcases htv with ⟨x, hx⟩
    let c' : Fin 6 → F2 := x.1
    have hc'span : c' ∈ Submodule.span F2 ({v} : Set (Fin 6 → F2)) := x.2
    have htv_beta : (β.comp rowBorderU) c' = tv := by
      simpa [c', LinearMap.comp_apply] using hx
    rcases ht with ⟨b', hb'⟩
    have hb'_beta : (β.comp colBorderU) b' = t := hb'
    rcases Submodule.mem_span_singleton.mp hd with ⟨a, ha⟩
    let B : borderU F2 := mkBorderU b' c' a
    have hβB : β B = w := by
      calc
        β B = (β.comp colBorderU) b' + (β.comp rowBorderU) c' +
              a • β cornerOne := beta_mkBorderU β b' c' a
        _ = t + tv + d := by rw [hb'_beta, htv_beta, ha]
        _ = tv + t + d := by rw [add_comm t tv]
        _ = s1 + d := by rw [hs1_eq]
        _ = w := hw_eq
    have hbad : (borderCompletion (rankOneMatrix (K := F2) u v) b' c' a).rank ≤ 2 := by
      apply (lem_s2_rank_one_proved u v hrank b' c' a).mpr
      right
      rcases Submodule.mem_span_singleton.mp hc'span with ⟨a', ha'⟩
      exact ⟨a', ha'.symm⟩
    have hrankemb : (emb6to7 A.1 + B.1).rank ≤ 2 := by
      change (emb6to7 A.1 + borderCompletion (0 : Mat6 F2) b' c' a).rank ≤ 2
      rw [← borderCompletion_eq_emb_add, hAeq]
      exact hbad
    have hβval : π (borderUtoVNF F2 B) = b + π (KNftoVNF F2 A) := by
      have hval := congrArg Subtype.val hβB
      change π (borderUtoVNF F2 B) = (w : Fin 3 → F2) at hval
      rw [hw] at hval
      exact hval
    exact not_mem_fiber_of_badBorder π b hfib A B hβval hrankemb

lemma mulVec_stdVec6 (A : Mat6 F2) (j : Fin 6) :
    A *ᵥ stdVec6 j = A.col j := by
  funext i
  simp [Matrix.mulVec, Matrix.col, stdVec6, dotProduct, Finset.sum_ite_eq']

lemma rankTwo_badBorder_all_of_normal_form
    {W : Type*} [AddCommGroup W] [Module F2 W]
    (β : borderU F2 →ₗ[F2] W)
    (μ ν : Fin 6 → F2) (y1 y2 : W)
    (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (hμne : μ ≠ 0) (hνne : ν ≠ 0)
    (hspan : ∀ z : W, ∃ a b : F2, z = a • y1 + b • y2)
    (hβb : ∀ x : Fin 6 → F2, (β.comp colBorderU) x = (ν ⬝ᵥ x) • y1)
    (hβc : ∀ y : Fin 6 → F2, (β.comp rowBorderU) y = (μ ⬝ᵥ y) • y2)
    (hβd : β cornerOne = 0)
    (A : Mat6 F2) (hA : A.rank = 2)
    (hcol : Matrix.vecMul ν A ≠ 0)
    (hrow : Matrix.mulVec A μ ≠ 0) :
    ∀ z : W, ∃ B : borderU F2,
      (emb6to7 A + B.1).rank ≤ 2 ∧ β B = z := by
  have hjex : ∃ j : Fin 6, (Matrix.vecMul ν A) j ≠ 0 := by
    by_contra h
    apply hcol
    funext j
    by_contra hne
    exact h ⟨j, hne⟩
  rcases hjex with ⟨j, hj⟩
  have hνcol : ν ⬝ᵥ A.col j = 1 := by
    have h := f2_eq_one_of_ne_zero_s2 hj
    rwa [Matrix.vecMul_apply] at h
  have hbcol : (β.comp colBorderU) (A.col j) = y1 := by
    rw [hβb, hνcol, one_smul]
  have hiex : ∃ i : Fin 6, (Matrix.mulVec A μ) i ≠ 0 := by
    by_contra h
    apply hrow
    funext i
    by_contra hne
    exact h ⟨i, hne⟩
  rcases hiex with ⟨i, hi⟩
  have hμrow : μ ⬝ᵥ A.row i = 1 := by
    have h := f2_eq_one_of_ne_zero_s2 hi
    rw [Matrix.mulVec_apply, dotProduct_comm] at h
    exact h
  have hcrow : (β.comp rowBorderU) (A.row i) = y2 := by
    rw [hβc, hμrow, one_smul]
  intro z
  rcases hspan z with ⟨a, b, hz⟩
  let x : Fin 6 → F2 := a • stdVec6 j
  let y : Fin 6 → F2 := b • stdVec6 i
  let b' : Fin 6 → F2 := A *ᵥ x
  let c' : Fin 6 → F2 := y ᵥ* A
  let d : F2 := y ⬝ᵥ b'
  have hbad : (borderCompletion A b' c' d).rank ≤ 2 := by
    exact (borderCompletion_rank_two_iff A hA b' c' d).mpr ⟨x, y, rfl, rfl, rfl⟩
  let B : borderU F2 := mkBorderU b' c' d
  have hb'eq : b' = a • A.col j := by
    change A *ᵥ (a • stdVec6 j) = a • A.col j
    rw [Matrix.mulVec_smul, mulVec_stdVec6]
  have hc'eq : c' = b • A.row i := by
    change (b • stdVec6 i) ᵥ* A = b • A.row i
    rw [smul_vecMul, stdVec6_vecMul]
  have hβb' : (β.comp colBorderU) b' = a • y1 := by
    rw [hb'eq, map_smul, hbcol]
  have hβc' : (β.comp rowBorderU) c' = b • y2 := by
    rw [hc'eq, map_smul, hcrow]
  have hrank : (emb6to7 A + B.1).rank ≤ 2 := by
    change (emb6to7 A + borderCompletion (0 : Mat6 F2) b' c' d).rank ≤ 2
    rw [← borderCompletion_eq_emb_add]
    exact hbad
  have hβB : β B = z := by
    calc
      β B = (β.comp colBorderU) b' + (β.comp rowBorderU) c' +
            d • β cornerOne := beta_mkBorderU β b' c' d
      _ = a • y1 + b • y2 := by
        rw [hβb', hβc', hβd, smul_zero, add_zero]
      _ = z := hz.symm
  exact ⟨B, hrank, hβB⟩

lemma rankOne_slice_zero_set
    {W : Type*} [AddCommGroup W] [Module F2 W]
    (β : borderU F2 →ₗ[F2] W)
    (μ ν : Fin 6 → F2) (y1 y2 : W)
    (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (hμne : μ ≠ 0) (hνne : ν ≠ 0)
    (hspan : ∀ z : W, ∃ a b : F2, z = a • y1 + b • y2)
    (hβb : ∀ x : Fin 6 → F2, (β.comp colBorderU) x = (ν ⬝ᵥ x) • y1)
    (hβc : ∀ y : Fin 6 → F2, (β.comp rowBorderU) y = (μ ⬝ᵥ y) • y2)
    (w : W) (u' v' : Fin 6 → F2)
    (hnotE : w ∉ badE β u') (hnotF : w ∉ badF β v') :
    ν ⬝ᵥ u' = 0 ∧ μ ⬝ᵥ v' = 0 := by
  constructor
  · by_contra hne
    have h1 : ν ⬝ᵥ u' = 1 := f2_eq_one_of_ne_zero_s2 hne
    have hβbu : (β.comp colBorderU) u' = y1 := by rw [hβb u', h1, one_smul]
    have hy1Su : y1 ∈ LinearMap.range ((β.comp colBorderU).comp
        (Submodule.subtype (Submodule.span F2 ({u'} : Set (Fin 6 → F2))))) := by
      refine ⟨⟨u', Submodule.subset_span (Set.mem_singleton u')⟩, ?_⟩
      simpa [LinearMap.comp_apply] using hβbu
    have hSu_le : LinearMap.range ((β.comp colBorderU).comp
        (Submodule.subtype (Submodule.span F2 ({u'} : Set (Fin 6 → F2))))) ≤
        badE β u' := by
      simp only [badE]
      exact le_trans le_sup_left le_sup_left
    have hy1E : y1 ∈ badE β u' := hSu_le hy1Su
    have hy2T : y2 ∈ LinearMap.range (β.comp rowBorderU) := by
      obtain ⟨y, hy⟩ := exists_dotProduct_eq_of_ne_zero hμne 1
      refine ⟨y, ?_⟩
      rw [hβc y, hy, one_smul]
    have hT_le : LinearMap.range (β.comp rowBorderU) ≤ badE β u' := by
      simp only [badE]
      exact le_trans le_sup_right le_sup_left
    have hy2E : y2 ∈ badE β u' := hT_le hy2T
    apply hnotE
    have htop : ∀ z : W, z ∈ badE β u' := by
      intro z
      rcases hspan z with ⟨a, b, hz⟩
      rw [hz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ a hy1E) (Submodule.smul_mem _ b hy2E)
    exact htop w
  · by_contra hne
    have h1 : μ ⬝ᵥ v' = 1 := f2_eq_one_of_ne_zero_s2 hne
    have hβcv : (β.comp rowBorderU) v' = y2 := by rw [hβc v', h1, one_smul]
    have hy2Tv : y2 ∈ LinearMap.range ((β.comp rowBorderU).comp
        (Submodule.subtype (Submodule.span F2 ({v'} : Set (Fin 6 → F2))))) := by
      refine ⟨⟨v', Submodule.subset_span (Set.mem_singleton v')⟩, ?_⟩
      simpa [LinearMap.comp_apply] using hβcv
    have hTv_le : LinearMap.range ((β.comp rowBorderU).comp
        (Submodule.subtype (Submodule.span F2 ({v'} : Set (Fin 6 → F2))))) ≤
        badF β v' := by
      simp only [badF]
      exact le_trans le_sup_left le_sup_left
    have hy2F : y2 ∈ badF β v' := hTv_le hy2Tv
    have hy1S : y1 ∈ LinearMap.range (β.comp colBorderU) := by
      obtain ⟨x, hx⟩ := exists_dotProduct_eq_of_ne_zero hνne 1
      refine ⟨x, ?_⟩
      rw [hβb x, hx, one_smul]
    have hS_le : LinearMap.range (β.comp colBorderU) ≤ badF β v' := by
      simp only [badF]
      exact le_trans le_sup_right le_sup_left
    have hy1F : y1 ∈ badF β v' := hS_le hy1S
    apply hnotF
    have htop : ∀ z : W, z ∈ badF β v' := by
      intro z
      rcases hspan z with ⟨a, b, hz⟩
      rw [hz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ a hy1F) (Submodule.smul_mem _ b hy2F)
    exact htop w

/-! ## Pair-space construction and theorem `S2AlgebraInputs` -/

lemma not_mem_s2BorderW_of_fiberAvoids
    (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2)
    (hfib : FiberAvoids π b) : b ∉ s2BorderW π := by
  intro hbW
  rcases hbW with ⟨B, hB⟩
  have hπB : π (borderUtoVNF F2 B) = b := hB
  have h3 : 3 ≤ (borderUtoVNF F2 B).1.rank := hfib (borderUtoVNF F2 B) hπB
  have h2 : (borderUtoVNF F2 B).1.rank ≤ 2 := border_rank_le_two (K := F2) B.2
  linarith

def thetaColDual (π : VNF F2 →ₗ[F2] (Fin 3 → F2))
    (θ : Module.Dual F2 (s2BorderW π)) : Module.Dual F2 (Fin 6 → F2) :=
  θ.comp ((s2BorderMap π).comp colBorderU)

def thetaRowDual (π : VNF F2 →ₗ[F2] (Fin 3 → F2))
    (θ : Module.Dual F2 (s2BorderW π)) : Module.Dual F2 (Fin 6 → F2) :=
  θ.comp ((s2BorderMap π).comp rowBorderU)

def dualPairMap (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) :
    Module.Dual F2 (s2BorderW π) →ₗ[F2] Pair6 where
  toFun θ := (dualVec6 (thetaColDual π θ), dualVec6 (thetaRowDual π θ))
  map_add' θ η := by
    apply Prod.ext
    · funext j
      simp [thetaColDual, dualVec6, LinearMap.add_apply]
    · funext j
      simp [thetaRowDual, dualVec6, LinearMap.add_apply]
  map_smul' a θ := by
    apply Prod.ext
    · funext j
      simp [thetaColDual, dualVec6, LinearMap.smul_apply, smul_eq_mul]
    · funext j
      simp [thetaRowDual, dualVec6, LinearMap.smul_apply, smul_eq_mul]

lemma theta_col_row_eq_zero_of_ann
    (π : VNF F2 →ₗ[F2] (Fin 3 → F2))
    (A : Mat6 F2) (hA : A.rank = 2)
    (θ : Module.Dual F2 (s2BorderW π))
    (hθ : ∀ B : borderU F2,
      (emb6to7 A + B.1).rank ≤ 2 → θ (s2BorderMap π B) = 0) :
    (∀ x : Fin 6 → F2,
      θ ((s2BorderMap π).comp colBorderU (A *ᵥ x)) = 0) ∧
    (∀ y : Fin 6 → F2,
      θ ((s2BorderMap π).comp rowBorderU (y ᵥ* A)) = 0) := by
  constructor
  · intro x
    have h := hθ (badBorderOfXY A x 0) (badBorderOfXY_bad A hA x 0)
    rw [beta_badBorderOfXY (s2BorderMap π) A x 0] at h
    simpa using h
  · intro y
    have h := hθ (badBorderOfXY A 0 y) (badBorderOfXY_bad A hA 0 y)
    rw [beta_badBorderOfXY (s2BorderMap π) A 0 y] at h
    simpa using h

lemma theta_cornerOne_eq_zero_of_rank2
    (π : VNF F2 →ₗ[F2] (Fin 3 → F2))
    (A : Mat6 F2) (hA : A.rank = 2)
    (θ : Module.Dual F2 (s2BorderW π))
    (hθ : ∀ B : borderU F2,
      (emb6to7 A + B.1).rank ≤ 2 → θ (s2BorderMap π B) = 0) :
    θ (s2BorderMap π cornerOne) = 0 := by
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hA
    norm_num at hA
  have hex : ∃ i j : Fin 6, A i j ≠ 0 := by
    by_contra h
    apply hAne
    ext i j
    by_contra hne
    exact h ⟨i, j, hne⟩
  rcases hex with ⟨i, j, hij⟩
  have hij1 : A i j = 1 := f2_eq_one_of_ne_zero_s2 hij
  have hcomps := theta_col_row_eq_zero_of_ann π A hA θ hθ
  have hann := hθ (badBorderOfXY A (stdVec6 j) (stdVec6 i))
    (badBorderOfXY_bad A hA (stdVec6 j) (stdVec6 i))
  have hdot : stdVec6 i ⬝ᵥ (A *ᵥ stdVec6 j) = 1 := by
    rw [mulVec_stdVec6, stdVec6_dotProduct]
    exact hij1
  rw [beta_badBorderOfXY (s2BorderMap π) A (stdVec6 j) (stdVec6 i), hdot] at hann
  have hfx : θ ((s2BorderMap π) (colBorderU (A *ᵥ stdVec6 j))) = 0 := by
    simpa [LinearMap.comp_apply] using hcomps.1 (stdVec6 j)
  have hgy : θ ((s2BorderMap π) (rowBorderU (stdVec6 i ᵥ* A))) = 0 := by
    simpa [LinearMap.comp_apply] using hcomps.2 (stdVec6 i)
  simp only [map_add, map_smul, one_smul, LinearMap.comp_apply] at hann
  rw [hfx, hgy, zero_add, zero_add] at hann
  exact hann

lemma dualPairMap_ne_zero_of_rank2_ann
    (π : VNF F2 →ₗ[F2] (Fin 3 → F2))
    (A : Mat6 F2) (hA : A.rank = 2)
    (θ : Module.Dual F2 (s2BorderW π)) (hθne : θ ≠ 0)
    (hθ : ∀ B : borderU F2,
      (emb6to7 A + B.1).rank ≤ 2 → θ (s2BorderMap π B) = 0) :
    dualPairMap π θ ≠ 0 := by
  intro hp
  have hfst : (dualPairMap π θ).1 = 0 := by rw [hp]; rfl
  have hsnd : (dualPairMap π θ).2 = 0 := by rw [hp]; rfl
  have hfzero : thetaColDual π θ = 0 := by
    apply (dualVec6_eq_zero_iff _).mp
    simpa [dualPairMap] using hfst
  have hgzero : thetaRowDual π θ = 0 := by
    apply (dualVec6_eq_zero_iff _).mp
    simpa [dualPairMap] using hsnd
  have hfpt : ∀ x : Fin 6 → F2,
      θ ((s2BorderMap π).comp colBorderU x) = 0 := by
    intro x
    have h := congrArg (fun L : Module.Dual F2 (Fin 6 → F2) => L x) hfzero
    simpa [thetaColDual] using h
  have hgpt : ∀ y : Fin 6 → F2,
      θ ((s2BorderMap π).comp rowBorderU y) = 0 := by
    intro y
    have h := congrArg (fun L : Module.Dual F2 (Fin 6 → F2) => L y) hgzero
    simpa [thetaRowDual] using h
  have hδ : θ (s2BorderMap π cornerOne) = 0 :=
    theta_cornerOne_eq_zero_of_rank2 π A hA θ hθ
  apply hθne
  apply LinearMap.ext
  intro z
  rcases s2BorderMap_surjective π z with ⟨B, hB⟩
  rw [← hB, borderU_eq_mkBorderU B, beta_mkBorderU]
  have hc0 : θ ((s2BorderMap π) (colBorderU (borderB B))) = 0 := by
    simpa [LinearMap.comp_apply] using hfpt (borderB B)
  have hr0 : θ ((s2BorderMap π) (rowBorderU (borderC B))) = 0 := by
    simpa [LinearMap.comp_apply] using hgpt (borderC B)
  simp only [map_add, map_smul, LinearMap.comp_apply] 
  rw [hc0, hr0, hδ, smul_zero, add_zero, zero_add]
  rfl

lemma pairCovers_dualPairMap_of_ann
    (π : VNF F2 →ₗ[F2] (Fin 3 → F2))
    (A : KNf F2) (hA : A.1.rank = 2)
    (θ : Module.Dual F2 (s2BorderW π))
    (hθ : ∀ B : borderU F2,
      (emb6to7 A.1 + B.1).rank ≤ 2 → θ (s2BorderMap π B) = 0) :
    PairCovers (dualPairMap π θ) A := by
  have hcomps := theta_col_row_eq_zero_of_ann π A.1 hA θ hθ
  constructor
  · change Matrix.vecMul (dualVec6 (thetaColDual π θ)) A.1 = 0
    rw [vecMul_dualVec6]
    funext j
    have h := hcomps.1 (stdVec6 j)
    simpa [thetaColDual, mulVec_stdVec6] using h
  · change Matrix.mulVec A.1 (dualVec6 (thetaRowDual π θ)) = 0
    rw [mulVec_dualVec6]
    funext i
    have h := hcomps.2 (stdVec6 i)
    have hrow : stdVec6 i ᵥ* A.1 = A.1.row i := stdVec6_vecMul i A.1
    simpa [thetaRowDual, hrow] using h

/-- Coordinate functional `A ↦ A₁₄` on `K_nf`. -/
def coord14 : Module.Dual F2 (KNf F2) where
  toFun A := A.1 1 4
  map_add' A B := rfl
  map_smul' a A := rfl

/-- Coordinate functional `A ↦ A₃₄` on `K_nf`. -/
def coord34 : Module.Dual F2 (KNf F2) where
  toFun A := A.1 3 4
  map_add' A B := rfl
  map_smul' a A := rfl

/-- Coordinate functional `A ↦ A₄₅` on `K_nf`. -/
def coord45 : Module.Dual F2 (KNf F2) where
  toFun A := A.1 4 5
  map_add' A B := rfl
  map_smul' a A := rfl

/-- `N = span{A₁₄, A₃₄, A₄₅}` as a predicate on dual functionals. -/
def InN (φ : Module.Dual F2 (KNf F2)) : Prop :=
  ∃ c14 c34 c45 : F2, ∀ A : KNf F2,
    φ A = c14 * A.1 1 4 + c34 * A.1 3 4 + c45 * A.1 4 5

def R2Set (φ : Module.Dual F2 (KNf F2)) (A : KNf F2) : Prop :=
  A.1.rank = 2 ∧ φ A = 1

def PairSpaceCovers (Q : Submodule F2 Pair6) (φ : Module.Dual F2 (KNf F2)) : Prop :=
  ∀ A : KNf F2, R2Set φ A → ∃ q ∈ Q, q ≠ 0 ∧ PairCovers q A

/-- Algebraic inputs of the `s = 2` exclusion, in the canonical definitions. -/
def S2AlgebraInputs : Prop :=
  ∀ (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2),
    Function.Surjective π → b ≠ 0 → borderImageDim π = 2 → FiberAvoids π b →
    ∃ φ : Module.Dual F2 (KNf F2),
      φ ≠ 0 ∧ InN φ ∧
      ∃ Q : Submodule F2 ((Fin 6 → F2) × (Fin 6 → F2)),
        Module.finrank F2 Q ≤ 2 ∧ PairSpaceCovers Q φ

lemma inN_of_mem_N3 (φ : Module.Dual F2 (KNf F2)) (hφ : φ ∈ N3) : InN φ := by
  rw [N3] at hφ
  rcases (Submodule.mem_span_range_iff_exists_fun F2).mp hφ with ⟨c, hc⟩
  refine ⟨c 0, c 1, c 2, ?_⟩
  intro A
  have hval := congrArg (fun L : Module.Dual F2 (KNf F2) => L A) hc
  rw [Fin.sum_univ_three] at hval
  simpa [entryTripleDual, entryL_apply, smul_eq_mul] using hval.symm

/-- The finite exceptions lemma implies the canonical algebraic s=2 input. -/
theorem S2AlgebraInputs_of_lem_exceptions (hexc : lem_exceptions) :
    S2AlgebraInputs := by
  rcases hexc with ⟨_hrankCount, hL0fin, _hpair19, hexcSpan, hcompEq⟩
  intro π b _hsurj _hb hdim hfib
  let W := s2BorderW π
  have hW : Module.finrank F2 W = 2 := hdim
  have hbnotW : b ∉ W := not_mem_s2BorderW_of_fiberAvoids π b hfib
  obtain ⟨q, hqb, hqW⟩ := exists_dual_eq_one_of_not_mem W hbnotW
  have hqne : q ≠ 0 := by
    intro hq
    rw [hq, LinearMap.zero_apply] at hqb
    norm_num at hqb
  have hqrange : Module.finrank F2 (LinearMap.range q) = 1 := by
    rw [range_eq_top_of_ne_zero_dual q hqne, finrank_top, Module.finrank_self]
  have hambient : Module.finrank F2 (Fin 3 → F2) = 3 := by
    norm_num [Module.finrank_fin_fun]
  have hkerfin : Module.finrank F2 (LinearMap.ker q) = 2 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker q
    rw [hqrange, hambient] at hrank
    linarith
  have hWker : W ≤ LinearMap.ker q := by
    intro w hw
    exact LinearMap.mem_ker.mpr (hqW w hw)
  have hkerW : LinearMap.ker q = W :=
    (Submodule.eq_of_le_of_finrank_eq hWker (by rw [hkerfin, hW])).symm
  let φ : Module.Dual F2 (KNf F2) := q.comp (π.comp (KNftoVNF F2))
  have hφval : ∀ A : KNf F2, φ A = q (π (KNftoVNF F2 A)) := fun _ => rfl
  have hmemW_of_one : ∀ A : KNf F2, φ A = 1 →
      b + π (KNftoVNF F2 A) ∈ W := by
    intro A hA
    have hq0 : q (b + π (KNftoVNF F2 A)) = 0 := by
      calc
        q (b + π (KNftoVNF F2 A)) = q b + φ A := by rw [map_add, hφval]
        _ = 1 + 1 := by rw [hqb, hA]
        _ = 0 := f2_add_self 1
    rw [← hkerW]
    exact LinearMap.mem_ker.mpr hq0
  have hφne : φ ≠ 0 := by
    intro hφ0
    have hqπ : q.comp π = 0 := by
      apply LinearMap.ext
      intro M
      have hM : M.1 ∈ (KNf F2).map (emb6to7Linear F2) ⊔ borderU F2 := by
        simpa [VNF_eq_sup_emb_borderU] using M.2
      rcases Submodule.mem_sup.mp hM with ⟨A1, hA1, B1, hB1, hsum⟩
      rcases Submodule.mem_map.mp hA1 with ⟨C, hC, rfl⟩
      have hM_eq : KNftoVNF F2 ⟨C, hC⟩ + borderUtoVNF F2 ⟨B1, hB1⟩ = M := by
        apply Subtype.ext
        simpa [KNftoVNF, borderUtoVNF, emb6to7Linear_apply] using hsum
      have hqborder : q (π (borderUtoVNF F2 ⟨B1, hB1⟩)) = 0 :=
        hqW _ ⟨⟨B1, hB1⟩, rfl⟩
      calc
        (q.comp π) M = (q.comp π) (KNftoVNF F2 ⟨C, hC⟩ +
            borderUtoVNF F2 ⟨B1, hB1⟩) := by rw [hM_eq]
        _ = (q.comp π) (KNftoVNF F2 ⟨C, hC⟩) +
              (q.comp π) (borderUtoVNF F2 ⟨B1, hB1⟩) := by
              rw [map_add]
        _ = φ ⟨C, hC⟩ + q (π (borderUtoVNF F2 ⟨B1, hB1⟩)) := rfl
        _ = 0 := by
          have hφC : φ ⟨C, hC⟩ = 0 := by rw [hφ0]; rfl
          rw [hφC, hqborder, add_zero]
    have hqzero : q = 0 := by
      apply LinearMap.ext
      intro y
      rcases _hsurj y with ⟨M, hM⟩
      have h := congrArg (fun L : VNF F2 →ₗ[F2] F2 => L M) hqπ
      simpa [LinearMap.comp_apply, hM] using h
    rw [hqzero, LinearMap.zero_apply] at hqb
    norm_num at hqb
  have hInN : InN φ := by
    by_cases hrankone : ∃ A0 : KNf F2, A0.1.rank = 1 ∧ φ A0 = 1
    · rcases hrankone with ⟨A0, hA0rank, hA0φ⟩
      obtain ⟨u, v, huv⟩ := exists_rankOne_factor A0.1 hA0rank
      have hr1 : (rankOneMatrix (K := F2) u v).rank = 1 := by
        simpa [huv] using hA0rank
      let w0 : W := ⟨b + π (KNftoVNF F2 A0), hmemW_of_one A0 hA0φ⟩
      have hw0 : (w0 : Fin 3 → F2) = b + π (KNftoVNF F2 A0) := rfl
      have hnotEF := rankOne_slice_not_mem_badE_badF
        π b hfib A0 u v huv hr1 w0 hw0
      obtain ⟨μ, ν, y1, y2, hμne, hνne, hy1, hy2, hβd, hβb, hβc,
          hspan, _hβbu, _hβcv⟩ :=
        rankOne_border_normal_form (s2BorderMap π) (s2BorderMap_surjective π)
          hW u v hr1 w0 hnotEF.1 hnotEF.2
      have hvanish_comp : ∀ A ∈ complementSpan μ ν, φ A = 0 := by
        rw [complementSpan]
        apply eq_zero_of_mem_span
        rintro A ⟨hArank, hcomp⟩
        by_contra hφneA
        have hφA1 : φ A = 1 := f2_eq_one_of_ne_zero_s2 hφneA
        obtain ⟨u', v', hAeq⟩ := exists_rankOne_factor A.1 hArank
        have hrA : (rankOneMatrix (K := F2) u' v').rank = 1 := by
          simpa [hAeq] using hArank
        let wA : W := ⟨b + π (KNftoVNF F2 A), hmemW_of_one A hφA1⟩
        have hwA : (wA : Fin 3 → F2) = b + π (KNftoVNF F2 A) := rfl
        have hnotA := rankOne_slice_not_mem_badE_badF
          π b hfib A u' v' hAeq hrA wA hwA
        have hzero := rankOne_slice_zero_set (s2BorderMap π)
          μ ν y1 y2 hy1 hy2 hμne hνne hspan hβb hβc wA u' v' hnotA.1 hnotA.2
        have hvec0 : Matrix.vecMul ν A.1 = 0 := by
          rw [hAeq, vecMul_rankOneMatrix, hzero.1, zero_smul]
        have hrow0 : Matrix.mulVec A.1 μ = 0 := by
          rw [hAeq, mulVec_rankOneMatrix μ u' v', hzero.2, zero_smul]
        rcases hcomp with hc | hc
        · exact hc hvec0
        · exact hc hrow0
      have hvanish_r2 : ∀ A ∈ Submodule.span F2
          {A : KNf F2 | A.1.rank = 2 ∧
            Matrix.vecMul ν A.1 ≠ 0 ∧ Matrix.mulVec A.1 μ ≠ 0},
          φ A = 0 := by
        apply eq_zero_of_mem_span
        rintro A ⟨hArank, hcol, hrow⟩
        by_contra hφneA
        have hφA1 : φ A = 1 := f2_eq_one_of_ne_zero_s2 hφneA
        let wA : W := ⟨b + π (KNftoVNF F2 A), hmemW_of_one A hφA1⟩
        have hwavoidA : ∀ B : borderU F2,
            (emb6to7 A.1 + B.1).rank ≤ 2 → s2BorderMap π B ≠ wA := by
          intro B hBrank hBeq
          have hπB : π (borderUtoVNF F2 B) = b + π (KNftoVNF F2 A) := by
            have h := congrArg Subtype.val hBeq
            change π (borderUtoVNF F2 B) = (wA : Fin 3 → F2) at h
            simpa [wA] using h
          exact not_mem_fiber_of_badBorder π b hfib A B hπB hBrank
        rcases rankTwo_badBorder_all_of_normal_form (s2BorderMap π)
          μ ν y1 y2 hy1 hy2 hμne hνne hspan hβb hβc hβd A.1 hArank hcol hrow wA with
          ⟨B, hBrank, hBeq⟩
        exact hwavoidA B hBrank hBeq
      by_cases hexcμν : IsExceptional μ ν
      · have hspan31 := hexcSpan μ ν hμne hνne hexcμν
        have hvanish_exc : ∀ A ∈ exceptionSpan μ ν, φ A = 0 := by
          rw [exceptionSpan]
          intro A hA
          rcases Submodule.mem_sup.mp hA with ⟨X, hX, Y, hY, hXY⟩
          rw [← hXY, map_add, hvanish_comp X hX, hvanish_r2 Y hY, add_zero]
        have htop : exceptionSpan μ ν = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [hspan31, finrank_KNf]
        exfalso
        apply hφne
        apply LinearMap.ext
        intro A
        have hmemtop : A ∈ exceptionSpan μ ν := by rw [htop]; trivial
        simpa using hvanish_exc A hmemtop
      · have hcompL0 := hcompEq μ ν hμne hνne hexcμν
        have hL0vanish : ∀ A ∈ L0, φ A = 0 := by
          rw [← hcompL0]
          exact hvanish_comp
        exact inN_of_mem_N3 φ (mem_N3_of_vanishes_L0 hL0fin φ hL0vanish)
    · have hL0vanish : ∀ A ∈ L0, φ A = 0 := by
        rw [L0]
        apply eq_zero_of_mem_span
        rintro A hArank
        by_contra hφneA
        exact hrankone ⟨A, hArank, f2_eq_one_of_ne_zero_s2 hφneA⟩
      exact inN_of_mem_N3 φ (mem_N3_of_vanishes_L0 hL0fin φ hL0vanish)
  let Q : Submodule F2 Pair6 := LinearMap.range (dualPairMap π)
  have hQdim : Module.finrank F2 Q ≤ 2 := by
    have hle : Module.finrank F2 Q ≤ Module.finrank F2 (Module.Dual F2 W) :=
      LinearMap.finrank_range_le (dualPairMap π)
    have hdual : Module.finrank F2 (Module.Dual F2 W) = 2 := by
      rw [Subspace.dual_finrank_eq, hW]
    linarith
  refine ⟨φ, hφne, hInN, Q, hQdim, ?_⟩
  intro A hAr2
  rcases hAr2 with ⟨hArank, hAφ⟩
  let w : W := ⟨b + π (KNftoVNF F2 A), hmemW_of_one A hAφ⟩
  have hwval : (w : Fin 3 → F2) = b + π (KNftoVNF F2 A) := rfl
  have hwavoid : ∀ B : borderU F2,
      (emb6to7 A.1 + B.1).rank ≤ 2 → s2BorderMap π B ≠ w := by
    intro B hBrank hBeq
    have hπB : π (borderUtoVNF F2 B) = b + π (KNftoVNF F2 A) := by
      have h := congrArg Subtype.val hBeq
      change π (borderUtoVNF F2 B) = (w : Fin 3 → F2) at h
      simpa [hwval] using h
    exact not_mem_fiber_of_badBorder π b hfib A B hπB hBrank
  obtain ⟨θ, hθne, hθann⟩ :=
    badBorder_image_separated hW (s2BorderMap π) A.1 hArank w hwavoid
  refine ⟨dualPairMap π θ, ⟨θ, rfl⟩, ?_, ?_⟩
  · exact dualPairMap_ne_zero_of_rank2_ann π A.1 hArank θ hθne hθann
  · exact pairCovers_dualPairMap_of_ann π A hArank θ hθann

/-- Any cover by a pair space of dimension at most two gives a cover by
the three nonzero vectors `x`, `y`, `x+y` of an actual pair plane.  The proof
also handles degenerate covering spaces of dimension zero or one. -/
lemma coversTriplePairs_of_pairSpaceCovers {φ : Module.Dual F2 (KNf F2)}
    {Q : Submodule F2 Pair6} (hQdim : Module.finrank F2 Q ≤ 2)
    (hcover : PairSpaceCovers Q φ) : CoversTriplePairs φ := by
  by_cases hex : ∃ A : KNf F2, R2Set φ A
  · obtain ⟨A0, hA0⟩ := hex
    obtain ⟨x, hxQ, hxne, hxcover⟩ := hcover A0 hA0
    by_cases hsecond : ∃ y ∈ Q, y ≠ 0 ∧ y ≠ x
    · obtain ⟨y, hyQ, hyne, hyx⟩ := hsecond
      have hxy : x ≠ y := Ne.symm hyx
      have hspan_le : Submodule.span F2 ({x, y} : Set Pair6) ≤ Q := by
        rw [Submodule.span_le]
        intro z hz
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hxQ
        · exact hyQ
      have hspfin : Module.finrank F2 (Submodule.span F2 ({x, y} : Set Pair6)) = 2 :=
        finrank_span_pair_eq_two hxne hyne hxy
      have hQdimEq : Module.finrank F2 Q = 2 := by
        apply le_antisymm hQdim
        calc
          2 = Module.finrank F2 (Submodule.span F2 ({x, y} : Set Pair6)) := hspfin.symm
          _ ≤ Module.finrank F2 Q := Submodule.finrank_mono hspan_le
      have hspan_eq : Submodule.span F2 ({x, y} : Set Pair6) = Q :=
        Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hspfin, hQdimEq])
      refine ⟨x, y, hxne, hyne, hxy, ?_⟩
      intro A hArank hAphi
      obtain ⟨q, hqQ, hqne, hqcover⟩ := hcover A ⟨hArank, hAphi⟩
      have hqmem : q ∈ Submodule.span F2 ({x, y} : Set Pair6) := by
        rw [hspan_eq]
        exact hqQ
      rw [Submodule.mem_span_pair] at hqmem
      obtain ⟨a, b, hab⟩ := hqmem
      rcases f2_eq_zero_or_one a with ha | ha <;>
        rcases f2_eq_zero_or_one b with hb | hb
      · rw [ha, hb, zero_smul, zero_smul, zero_add] at hab
        exact absurd hab.symm hqne
      · rw [ha, hb, zero_smul, one_smul, zero_add] at hab
        right; left
        simpa [hab] using hqcover
      · rw [ha, hb, zero_smul, one_smul, add_zero] at hab
        left
        simpa [hab] using hqcover
      · rw [ha, hb, one_smul, one_smul] at hab
        right; right
        simpa [hab] using hqcover
    · have htopfin : Module.finrank F2 (⊤ : Submodule F2 Pair6) = 12 := by
        rw [finrank_top]
        norm_num [Module.finrank_fin_fun]
      have hspan_ne_top : F2 ∙ x ≠ ⊤ := by
        intro htop
        rw [← htop, finrank_span_singleton (K := F2) hxne] at htopfin
        norm_num at htopfin
      obtain ⟨y, hy⟩ := exists_not_mem_of_ne_top hspan_ne_top
      have hyne : y ≠ 0 := by
        intro hy0
        apply hy
        rw [hy0]
        exact Submodule.zero_mem _
      have hyx : y ≠ x := by
        intro hyx
        apply hy
        rw [hyx]
        exact Submodule.mem_span_singleton_self x
      refine ⟨x, y, hxne, hyne, Ne.symm hyx, ?_⟩
      intro A hArank hAphi
      obtain ⟨q, hqQ, hqne, hqcover⟩ := hcover A ⟨hArank, hAphi⟩
      have hqx : q = x := by
        by_contra hne
        exact hsecond ⟨q, hqQ, hqne, hne⟩
      left
      simpa [hqx] using hqcover
  · let x : Pair6 := (stdVec6 0, 0)
    let y : Pair6 := (0, stdVec6 0)
    have hxne : x ≠ 0 := by
      intro hx
      have h := congrArg (fun p : Pair6 => p.1 0) hx
      norm_num [x, stdVec6] at h
    have hyne : y ≠ 0 := by
      intro hy
      have h := congrArg (fun p : Pair6 => p.2 0) hy
      norm_num [y, stdVec6] at h
    have hxy : x ≠ y := by
      intro hxy
      have h := congrArg (fun p : Pair6 => p.1 0) hxy
      norm_num [x, y, stdVec6] at h
    refine ⟨x, y, hxne, hyne, hxy, ?_⟩
    intro A hArank hAphi
    exact (hex ⟨A, hArank, hAphi⟩).elim

/-- The finite pair-space exclusion needed after the algebraic reduction.
It quantifies over the seven nonzero functionals in `N`, and excludes a cover
of the rank-two slice by a pair space of dimension at most two. -/
def S2PairSpaceExclusion : Prop :=
  ∀ φ : Module.Dual F2 (KNf F2), φ ≠ 0 → InN φ →
    ¬ ∃ Q : Submodule F2 Pair6,
      Module.finrank F2 Q ≤ 2 ∧ PairSpaceCovers Q φ

/-- The exact three-pair exclusion searched for in the proof of
`prop:no-s2` in `papers/zpd-affine-rank-n11.tex`. -/
def S2TripleExclusion : Prop :=
  ∀ φ : Module.Dual F2 (KNf F2), φ ≠ 0 → InN φ → ¬ CoversTriplePairs φ

/-- Reduce `prop:no-s2` to the finite exception table and the finite
pair-space exclusion.  This is the statement-level endpoint of Section 6 of
`papers/zpd-affine-rank-n11.tex`. -/
theorem prop_no_s2_of_finiteInputs (hexc : lem_exceptions)
    (hsearch : S2PairSpaceExclusion) : prop_no_s2 := by
  intro π b hsurj hb hdim hfib
  obtain ⟨φ, hφne, hInN, Q, hQdim, hQcover⟩ :=
    S2AlgebraInputs_of_lem_exceptions hexc π b hsurj hb hdim hfib
  exact hsearch φ hφne hInN ⟨Q, hQdim, hQcover⟩

/-- The three-pair search implies the dimension-at-most-two pair-space
exclusion, including the degenerate cases. -/
lemma s2PairSpaceExclusion_of_tripleExclusion
    (hsearch : S2TripleExclusion) : S2PairSpaceExclusion := by
  intro φ hφne hInN hspace
  obtain ⟨Q, hQdim, hQcover⟩ := hspace
  exact hsearch φ hφne hInN (coversTriplePairs_of_pairSpaceCovers hQdim hQcover)

/-- Reduce `prop:no-s2` directly to the finite exception table and the exact
three-pair search from the paper. -/
theorem prop_no_s2_of_tripleExclusion (hexc : lem_exceptions)
    (hsearch : S2TripleExclusion) : prop_no_s2 :=
  prop_no_s2_of_finiteInputs hexc (s2PairSpaceExclusion_of_tripleExclusion hsearch)

end

end N11
end ZpdAffineRank
