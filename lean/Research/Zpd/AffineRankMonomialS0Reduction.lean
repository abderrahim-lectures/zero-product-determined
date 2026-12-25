import Research.Zpd.AffineRankMonomialF2

/-!
# Stratum `s = 0` of the monomial algebra in characteristic two:
  the reduction and its consequence for `prop:monomial-s0`

This module formalizes Lemma `lem:s0-reduction` and reduces
Proposition `prop:monomial-s0` (over `F₂`) to the finite-geometry
assertion `NoAffinePlaneCover` on the 155 three-dimensional subspaces
of `F₂^5`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

noncomputable section

/-- A functional `φ` kills the space `K_Λ`. -/
def Kills (φ : Module.Dual F2 (KSpace F2)) (Lam : Submodule F2 V5) : Prop :=
  ∀ C : KSpace F2, C ∈ KLambda Lam → φ C = 0

/-- `Λ` is a three-dimensional subspace of `F₂⁵`. -/
def IsThreeSpace (Lam : Submodule F2 V5) : Prop :=
  Module.finrank F2 Lam = 3

/-- Four functionals are the four distinct nonzero corners of an affine plane
in an arbitrary `F₂`-vector space. -/
def AffinePlaneCornersGen {E : Type*} [AddCommGroup E] [Module F2 E]
    (a b c d : Module.Dual F2 E) : Prop :=
  a + b + c + d = 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
    a + b ≠ 0 ∧ a + c ≠ 0 ∧ b + c ≠ 0

/-- Four functionals in `K_S^*` are the corners of an affine plane. -/
def AffinePlaneCorners (a b c d : Module.Dual F2 (KSpace F2)) : Prop :=
  AffinePlaneCornersGen a b c d

/-- The finite-geometry assertion needed for the `s = 0` stratum: no affine
two-plane of functionals in `K_S^*` covers all `155` spaces `K_Λ`. -/
def NoAffinePlaneCover : Prop :=
  ∀ a b c d : Module.Dual F2 (KSpace F2),
    AffinePlaneCorners a b c d →
      ∃ Lam : Submodule F2 V5, IsThreeSpace Lam ∧
        ¬ (Kills a Lam ∨ Kills b Lam ∨ Kills c Lam ∨ Kills d Lam)

/-! ## Elementary lemmas on `F₂`, duals and the four corners -/

lemma exists_dual_eq_one_of_not_mem {V : Type*} [AddCommGroup V] [Module F2 V]
    (W : Submodule F2 V) {b : V} (hb : b ∉ W) :
    ∃ θ : Module.Dual F2 V, θ b = 1 ∧ ∀ w ∈ W, θ w = 0 := by
  let q := W.mkQ
  have hqb : q b ≠ 0 := by
    intro h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    exact hb h
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F2 hqb
  refine ⟨f.comp q, ?_, ?_⟩
  · simpa [q] using hf
  · intro w hw
    have h0 : q w = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hw
    rw [LinearMap.comp_apply, h0, map_zero]

lemma f2_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  have hx : (x.val : F2) = x := ZMod.natCast_zmod_val x
  have hlt : x.val < 2 := ZMod.val_lt x
  have hcases : x.val = 0 ∨ x.val = 1 := by
    by_cases h0 : x.val = 0
    · exact Or.inl h0
    · right
      have hle : x.val ≤ 1 := Nat.lt_succ_iff.mp hlt
      have hpos : 0 < x.val := Nat.pos_of_ne_zero h0
      exact Nat.le_antisymm hle hpos
  rcases hcases with h | h
  · left; rw [← hx, h]; norm_num
  · right; rw [← hx, h]; norm_num

lemma f2_add_self (x : F2) : x + x = 0 := CharTwo.add_self_eq_zero x

lemma f2_four_sum (p q r : F2) : p + (p + q) + (p + r) + (p + q + r) = 0 := by
  have hp := f2_add_self p
  have hq := f2_add_self q
  have hr := f2_add_self r
  calc p + (p + q) + (p + r) + (p + q + r)
      = (p + p) + (p + p) + (q + q) + (r + r) := by ring
    _ = 0 := by rw [hp, hq, hr]; ring

/-- The standard basis vector `e_i` of `F₂³`. -/
def stdVec3 (i : Fin 3) : Fin 3 → F2 := fun j => if j = i then 1 else 0

/-- The `i`-th coordinate functional on `F₂³`. -/
def coord3 (i : Fin 3) : Module.Dual F2 (Fin 3 → F2) where
  toFun x := x i
  map_add' := by intro x y; rfl
  map_smul' := by intro a x; rfl

lemma coord3_apply (i : Fin 3) (x : Fin 3 → F2) : coord3 i x = x i := rfl

lemma coord3_stdVec3 (i j : Fin 3) :
    coord3 i (stdVec3 j) = if j = i then 1 else 0 := by
  change (if i = j then (1 : F2) else 0) = if j = i then 1 else 0
  by_cases h : j = i
  · rw [h]
  · have h' : ¬ i = j := fun hh => h hh.symm
    rw [if_neg h', if_neg h]

lemma dual_apply_eq_sum_three (θ : Module.Dual F2 (Fin 3 → F2))
    (x : Fin 3 → F2) :
    θ x = θ (stdVec3 0) * x 0 + θ (stdVec3 1) * x 1 +
      θ (stdVec3 2) * x 2 := by
  have hx : x = x 0 • stdVec3 0 + x 1 • stdVec3 1 + x 2 • stdVec3 2 := by
    funext i
    fin_cases i <;> simp [stdVec3]
  calc θ x = θ (x 0 • stdVec3 0 + x 1 • stdVec3 1 + x 2 • stdVec3 2) := by
        conv_lhs => rw [hx]
    _ = x 0 * θ (stdVec3 0) + x 1 * θ (stdVec3 1) +
          x 2 * θ (stdVec3 2) := by
        simp only [map_add, map_smul, smul_eq_mul]
    _ = θ (stdVec3 0) * x 0 + θ (stdVec3 1) * x 1 +
          θ (stdVec3 2) * x 2 := by ring

lemma add_self_eq_zero_of_f2 {V : Type*} [AddCommGroup V] [Module F2 V]
    (x : V) : x + x = 0 := by
  have h2 : (2 : F2) = 0 := rfl
  calc x + x = (2 : F2) • x := by rw [two_smul]
    _ = 0 := by rw [h2, zero_smul]

lemma eq_add_of_add_add_eq_zero {V : Type*} [AddCommGroup V] [Module F2 V]
    {a b c : V} (h : a + b + c = 0) : a = b + c := by
  have hbc : b + c + (b + c) = 0 := add_self_eq_zero_of_f2 (b + c)
  calc a = a + 0 := by rw [add_zero]
    _ = a + (b + c + (b + c)) := by rw [hbc]
    _ = (a + b + c) + (b + c) := by abel
    _ = 0 + (b + c) := by rw [h]
    _ = b + c := zero_add _

/-- For a nonzero `b : F₂³` there are three functionals `θ₀, φ₁, φ₂` such that
`θ₀ b = 1`, `φ₁ b = φ₂ b = 0`, and every functional vanishing at `b` is a linear
combination of `φ₁, φ₂`. -/
lemma exists_theta_coords (b : Fin 3 → F2) (hb : b ≠ 0) :
    ∃ θ0 φ1 φ2 : Module.Dual F2 (Fin 3 → F2),
      θ0 b = 1 ∧ φ1 b = 0 ∧ φ2 b = 0 ∧
      φ1 ≠ 0 ∧ φ2 ≠ 0 ∧ φ1 + φ2 ≠ 0 ∧
      (∀ θ : Module.Dual F2 (Fin 3 → F2), θ b = 0 →
        ∃ c1 c2 : F2, θ = c1 • φ1 + c2 • φ2) := by
  have hex : ∃ i : Fin 3, b i = 1 := by
    by_contra h
    apply hb
    funext i
    rcases f2_eq_zero_or_one (b i) with h0 | h1
    · exact h0
    · exact (h ⟨i, h1⟩).elim
  obtain ⟨i0, hi0⟩ := hex
  have hcase : i0 = 0 ∨ i0 = 1 ∨ i0 = 2 := by
    fin_cases i0 <;> simp
  rcases hcase with rfl | rfl | rfl
  · let φ1 : Module.Dual F2 (Fin 3 → F2) := coord3 1 + b 1 • coord3 0
    let φ2 : Module.Dual F2 (Fin 3 → F2) := coord3 2 + b 2 • coord3 0
    refine ⟨coord3 0, φ1, φ2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [coord3_apply, hi0]
    · simp only [φ1, LinearMap.add_apply, LinearMap.smul_apply,
        coord3_apply, smul_eq_mul, hi0, mul_one]
      exact f2_add_self (b 1)
    · simp only [φ2, LinearMap.add_apply, LinearMap.smul_apply,
        coord3_apply, smul_eq_mul, hi0, mul_one]
      exact f2_add_self (b 2)
    · intro h0
      have hval := congrArg (fun g : Module.Dual F2 (Fin 3 → F2) =>
        g (stdVec3 1)) h0
      simp only [φ1, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, coord3_stdVec3, stdVec3] at hval
      norm_num at hval
    · intro h0
      have hval := congrArg (fun g : Module.Dual F2 (Fin 3 → F2) =>
        g (stdVec3 2)) h0
      simp only [φ2, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, coord3_stdVec3, stdVec3] at hval
      norm_num at hval
    · intro h0
      have hval := congrArg (fun g : Module.Dual F2 (Fin 3 → F2) =>
        g (stdVec3 1)) h0
      simp only [LinearMap.add_apply, LinearMap.zero_apply, φ1, φ2,
        LinearMap.add_apply, LinearMap.smul_apply, coord3_stdVec3,
        stdVec3] at hval
      norm_num at hval
    · intro θ hθ
      let c1 : F2 := θ (stdVec3 1)
      let c2 : F2 := θ (stdVec3 2)
      refine ⟨c1, c2, ?_⟩
      apply LinearMap.ext
      intro x
      have hsum := dual_apply_eq_sum_three θ x
      have hbθ := dual_apply_eq_sum_three θ b
      rw [hi0] at hbθ
      have hθ0 : θ (stdVec3 0) = c1 * b 1 + c2 * b 2 := by
        have hbθ' : θ (stdVec3 0) * 1 + c1 * b 1 + c2 * b 2 = 0 := by
          have h := hbθ.symm.trans hθ
          simpa [c1, c2] using h
        have hbθ'' : θ (stdVec3 0) + c1 * b 1 + c2 * b 2 = 0 := by
          simpa only [mul_one] using hbθ'
        have := eq_add_of_add_add_eq_zero hbθ''
        simpa using this
      rw [hsum, hθ0]
      simp only [φ1, φ2, LinearMap.add_apply, LinearMap.smul_apply,
        coord3_apply, smul_eq_mul, c1, c2]
      ring
  · let φ1 : Module.Dual F2 (Fin 3 → F2) := coord3 0 + b 0 • coord3 1
    let φ2 : Module.Dual F2 (Fin 3 → F2) := coord3 2 + b 2 • coord3 1
    refine ⟨coord3 1, φ1, φ2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [coord3_apply, hi0]
    · simp only [φ1, LinearMap.add_apply, LinearMap.smul_apply,
        coord3_apply, smul_eq_mul, hi0, mul_one]
      exact f2_add_self (b 0)
    · simp only [φ2, LinearMap.add_apply, LinearMap.smul_apply,
        coord3_apply, smul_eq_mul, hi0, mul_one]
      exact f2_add_self (b 2)
    · intro h0
      have hval := congrArg (fun g : Module.Dual F2 (Fin 3 → F2) =>
        g (stdVec3 0)) h0
      simp only [φ1, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, coord3_stdVec3, stdVec3] at hval
      norm_num at hval
    · intro h0
      have hval := congrArg (fun g : Module.Dual F2 (Fin 3 → F2) =>
        g (stdVec3 2)) h0
      simp only [φ2, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, coord3_stdVec3, stdVec3] at hval
      norm_num at hval
    · intro h0
      have hval := congrArg (fun g : Module.Dual F2 (Fin 3 → F2) =>
        g (stdVec3 0)) h0
      simp only [LinearMap.add_apply, LinearMap.zero_apply, φ1, φ2,
        LinearMap.add_apply, LinearMap.smul_apply, coord3_stdVec3,
        stdVec3] at hval
      norm_num at hval
    · intro θ hθ
      let c1 : F2 := θ (stdVec3 0)
      let c2 : F2 := θ (stdVec3 2)
      refine ⟨c1, c2, ?_⟩
      apply LinearMap.ext
      intro x
      have hsum := dual_apply_eq_sum_three θ x
      have hbθ := dual_apply_eq_sum_three θ b
      rw [hi0] at hbθ
      have hθ1 : θ (stdVec3 1) = c1 * b 0 + c2 * b 2 := by
        have hbθ' : c1 * b 0 + θ (stdVec3 1) * 1 + c2 * b 2 = 0 := by
          have h := hbθ.symm.trans hθ
          simpa [c1, c2] using h
        have hbθ'' : θ (stdVec3 1) + c1 * b 0 + c2 * b 2 = 0 := by
          have h0 : c1 * b 0 + θ (stdVec3 1) * 1 + c2 * b 2 = 0 := hbθ'
          rw [mul_one] at h0
          calc θ (stdVec3 1) + c1 * b 0 + c2 * b 2
              = c1 * b 0 + θ (stdVec3 1) + c2 * b 2 := by abel
            _ = 0 := h0
        exact eq_add_of_add_add_eq_zero hbθ''
      rw [hsum, hθ1]
      simp only [φ1, φ2, LinearMap.add_apply, LinearMap.smul_apply,
        coord3_apply, smul_eq_mul, c1, c2]
      ring
  · let φ1 : Module.Dual F2 (Fin 3 → F2) := coord3 0 + b 0 • coord3 2
    let φ2 : Module.Dual F2 (Fin 3 → F2) := coord3 1 + b 1 • coord3 2
    refine ⟨coord3 2, φ1, φ2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [coord3_apply, hi0]
    · simp only [φ1, LinearMap.add_apply, LinearMap.smul_apply,
        coord3_apply, smul_eq_mul, hi0, mul_one]
      exact f2_add_self (b 0)
    · simp only [φ2, LinearMap.add_apply, LinearMap.smul_apply,
        coord3_apply, smul_eq_mul, hi0, mul_one]
      exact f2_add_self (b 1)
    · intro h0
      have hval := congrArg (fun g : Module.Dual F2 (Fin 3 → F2) =>
        g (stdVec3 0)) h0
      simp only [φ1, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, coord3_stdVec3, stdVec3] at hval
      norm_num at hval
    · intro h0
      have hval := congrArg (fun g : Module.Dual F2 (Fin 3 → F2) =>
        g (stdVec3 1)) h0
      simp only [φ2, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, coord3_stdVec3, stdVec3] at hval
      norm_num at hval
    · intro h0
      have hval := congrArg (fun g : Module.Dual F2 (Fin 3 → F2) =>
        g (stdVec3 0)) h0
      simp only [LinearMap.add_apply, LinearMap.zero_apply, φ1, φ2,
        LinearMap.add_apply, LinearMap.smul_apply, coord3_stdVec3,
        stdVec3] at hval
      norm_num at hval
    · intro θ hθ
      let c1 : F2 := θ (stdVec3 0)
      let c2 : F2 := θ (stdVec3 1)
      refine ⟨c1, c2, ?_⟩
      apply LinearMap.ext
      intro x
      have hsum := dual_apply_eq_sum_three θ x
      have hbθ := dual_apply_eq_sum_three θ b
      rw [hi0] at hbθ
      have hθ2 : θ (stdVec3 2) = c1 * b 0 + c2 * b 1 := by
        have hbθ' : c1 * b 0 + c2 * b 1 + θ (stdVec3 2) * 1 = 0 := by
          have h := hbθ.symm.trans hθ
          simpa [c1, c2] using h
        have hbθ'' : θ (stdVec3 2) + c1 * b 0 + c2 * b 1 = 0 := by
          have h0 : c1 * b 0 + c2 * b 1 + θ (stdVec3 2) * 1 = 0 := hbθ'
          rw [mul_one] at h0
          calc θ (stdVec3 2) + c1 * b 0 + c2 * b 1
              = c1 * b 0 + c2 * b 1 + θ (stdVec3 2) := by abel
            _ = 0 := h0
        exact eq_add_of_add_add_eq_zero hbθ''
      rw [hsum, hθ2]
      simp only [φ1, φ2, LinearMap.add_apply, LinearMap.smul_apply,
        coord3_apply, smul_eq_mul, c1, c2]
      ring

/-- The four functionals `f₀, f₁, f₂, f₃` obtained by composing a surjective
map `π : E → F₂³` with the four functionals `θ` satisfying `θ b = 1` for a
fixed nonzero `b`.  They are the four corners of an affine plane in `E^*`
and any functional `θ` with `θ b = 1` is one of these four. -/
lemma exists_four_corners_of_surj {E : Type*} [AddCommGroup E] [Module F2 E]
    (π : E →ₗ[F2] (Fin 3 → F2)) (hπ : Function.Surjective π)
    {b : Fin 3 → F2} (hb : b ≠ 0) :
    ∃ f0 f1 f2 f3 : Module.Dual F2 E,
      AffinePlaneCornersGen f0 f1 f2 f3 ∧
      (∀ θ : Module.Dual F2 (Fin 3 → F2), θ b = 1 →
        θ.comp π = f0 ∨ θ.comp π = f1 ∨
          θ.comp π = f2 ∨ θ.comp π = f3) := by
  obtain ⟨θ0, φ1, φ2, hθ0, hφ1b, hφ2b, hφ1ne, hφ2ne, hφ12ne, hspan⟩ :=
    exists_theta_coords b hb
  let f0 : Module.Dual F2 E := θ0.comp π
  let f1 : Module.Dual F2 E := (θ0 + φ1).comp π
  let f2 : Module.Dual F2 E := (θ0 + φ2).comp π
  let f3 : Module.Dual F2 E := (θ0 + φ1 + φ2).comp π
  have hsum : f0 + f1 + f2 + f3 = 0 := by
    apply LinearMap.ext
    intro x
    simp only [f0, f1, f2, f3, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply]
    exact f2_four_sum (θ0 (π x)) (φ1 (π x)) (φ2 (π x))
  have hcomp_ne : ∀ g : Module.Dual F2 (Fin 3 → F2), g ≠ 0 → g.comp π ≠ 0 := by
    intro g hg hzero
    apply hg
    apply LinearMap.ext
    intro y
    obtain ⟨x, hx⟩ := hπ y
    have hgx : g (π x) = 0 := by
      have hx0 : (g.comp π) x = (0 : Module.Dual F2 E) x := by
        rw [hzero]
      simpa using hx0
    calc g y = g (π x) := by rw [hx]
      _ = 0 := hgx
  have hθ0ne : θ0 ≠ 0 := by
    intro hzero
    have := congrArg (fun g : Module.Dual F2 (Fin 3 → F2) => g b) hzero
    simp only [LinearMap.zero_apply] at this
    rw [hθ0] at this
    norm_num at this
  have hθ0φ1ne : θ0 + φ1 ≠ 0 := by
    intro hzero
    have := congrArg (fun g : Module.Dual F2 (Fin 3 → F2) => g b) hzero
    simp only [LinearMap.add_apply, LinearMap.zero_apply, hθ0, hφ1b] at this
    norm_num at this
  have hθ0φ2ne : θ0 + φ2 ≠ 0 := by
    intro hzero
    have := congrArg (fun g : Module.Dual F2 (Fin 3 → F2) => g b) hzero
    simp only [LinearMap.add_apply, LinearMap.zero_apply, hθ0, hφ2b] at this
    norm_num at this
  have hθ0φ12ne : θ0 + φ1 + φ2 ≠ 0 := by
    intro hzero
    have := congrArg (fun g : Module.Dual F2 (Fin 3 → F2) => g b) hzero
    simp only [LinearMap.add_apply, LinearMap.zero_apply, hθ0, hφ1b,
      hφ2b] at this
    norm_num at this
  have hf0 : f0 ≠ 0 := hcomp_ne θ0 hθ0ne
  have hf1 : f1 ≠ 0 := hcomp_ne _ hθ0φ1ne
  have hf2 : f2 ≠ 0 := hcomp_ne _ hθ0φ2ne
  have hf3 : f3 ≠ 0 := hcomp_ne _ hθ0φ12ne
  have hf01 : f0 + f1 ≠ 0 := by
    have heq : f0 + f1 = φ1.comp π := by
      apply LinearMap.ext
      intro x
      simp only [f0, f1, LinearMap.add_apply, LinearMap.comp_apply]
      calc θ0 (π x) + (θ0 (π x) + φ1 (π x))
          = (θ0 (π x) + θ0 (π x)) + φ1 (π x) := by abel
        _ = φ1 (π x) := by rw [f2_add_self]; simp
    rw [heq]
    exact hcomp_ne φ1 hφ1ne
  have hf02 : f0 + f2 ≠ 0 := by
    have heq : f0 + f2 = φ2.comp π := by
      apply LinearMap.ext
      intro x
      simp only [f0, f2, LinearMap.add_apply, LinearMap.comp_apply]
      calc θ0 (π x) + (θ0 (π x) + φ2 (π x))
          = (θ0 (π x) + θ0 (π x)) + φ2 (π x) := by abel
        _ = φ2 (π x) := by rw [f2_add_self]; simp
    rw [heq]
    exact hcomp_ne φ2 hφ2ne
  have hf12 : f1 + f2 ≠ 0 := by
    have heq : f1 + f2 = (φ1 + φ2).comp π := by
      apply LinearMap.ext
      intro x
      simp only [f1, f2, LinearMap.add_apply, LinearMap.comp_apply]
      calc (θ0 (π x) + φ1 (π x)) + (θ0 (π x) + φ2 (π x))
          = (θ0 (π x) + θ0 (π x)) + φ1 (π x) + φ2 (π x) := by abel
        _ = φ1 (π x) + φ2 (π x) := by rw [f2_add_self]; simp
    rw [heq]
    exact hcomp_ne (φ1 + φ2) hφ12ne
  have hcorners : AffinePlaneCornersGen f0 f1 f2 f3 :=
    ⟨hsum, hf0, hf1, hf2, hf3, hf01, hf02, hf12⟩
  have hcover : ∀ θ : Module.Dual F2 (Fin 3 → F2), θ b = 1 →
      θ.comp π = f0 ∨ θ.comp π = f1 ∨
        θ.comp π = f2 ∨ θ.comp π = f3 := by
    intro θ hθ
    have hmem : (θ - θ0) b = 0 := by
      simp only [LinearMap.sub_apply, hθ, hθ0]
      norm_num
    obtain ⟨c1, c2, hdec⟩ := hspan (θ - θ0) hmem
    rcases f2_eq_zero_or_one c1 with hc1 | hc1 <;>
      rcases f2_eq_zero_or_one c2 with hc2 | hc2
    · have hθeq : θ = θ0 := by
        have := hdec
        rw [hc1, hc2] at this
        simp only [zero_smul, add_zero] at this
        calc θ = (θ - θ0) + θ0 := by abel
          _ = θ0 := by rw [this, zero_add]
      left; rw [hθeq]
    · have hθeq : θ = θ0 + φ2 := by
        have := hdec
        rw [hc1, hc2] at this
        simp only [zero_smul, one_smul, zero_add] at this
        calc θ = (θ - θ0) + θ0 := by abel
          _ = φ2 + θ0 := by rw [this]
          _ = θ0 + φ2 := by abel
      right; right; left; rw [hθeq]
    · have hθeq : θ = θ0 + φ1 := by
        have := hdec
        rw [hc1, hc2] at this
        simp only [zero_smul, one_smul, add_zero] at this
        calc θ = (θ - θ0) + θ0 := by abel
          _ = φ1 + θ0 := by rw [this]
          _ = θ0 + φ1 := by abel
      right; left; rw [hθeq]
    · have hθeq : θ = θ0 + φ1 + φ2 := by
        have := hdec
        rw [hc1, hc2] at this
        simp only [one_smul] at this
        calc θ = (θ - θ0) + θ0 := by abel
          _ = (φ1 + φ2) + θ0 := by rw [this]
          _ = θ0 + φ1 + φ2 := by abel
      right; right; right; rw [hθeq]
  exact ⟨f0, f1, f2, f3, hcorners, hcover⟩

/-! ## The embedding `K_S → V_K` and rank preservation -/

/-- Pad a vector in `F₂⁵` by two zeros to a vector in `F₂⁷`. -/
def pad5to7 : (Fin 5 → F2) →ₗ[F2] (Fin 7 → F2) where
  toFun v i := if h : i.val < 5 then v ⟨i.val, h⟩ else 0
  map_add' v w := by
    funext i
    by_cases h : i.val < 5
    · simp only [Pi.add_apply, dif_pos h]
    · simp only [Pi.add_apply, dif_neg h, add_zero]
  map_smul' a v := by
    funext i
    by_cases h : i.val < 5
    · simp only [Pi.smul_apply, smul_eq_mul, dif_pos h, RingHom.id_apply]
    · simp only [Pi.smul_apply, smul_eq_mul, dif_neg h, mul_zero, RingHom.id_apply]

@[simp] lemma pad5to7_apply (v : Fin 5 → F2) (i : Fin 7) :
    pad5to7 v i = if h : i.val < 5 then v ⟨i.val, h⟩ else 0 := rfl

@[simp] lemma emb5_apply (C : Mat5 F2) (i j : Fin 7) :
    emb5 F2 C i j =
      if h : i.val < 5 ∧ j.val < 5 then C ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0 := rfl

lemma pad5to7_zero : pad5to7 (0 : Fin 5 → F2) = 0 := by
  funext i
  by_cases h : i.val < 5
  · simp only [pad5to7_apply, h, dite_true, Pi.zero_apply]
  · simp only [pad5to7_apply, h, dite_false, Pi.zero_apply]

lemma pad5to7_injective : Function.Injective pad5to7 := by
  intro v w h
  funext i
  have hi := congrFun h (fin5to7 i)
  change pad5to7 v (fin5to7 i) = pad5to7 w (fin5to7 i) at hi
  rw [pad5to7_apply, pad5to7_apply] at hi
  have hlt : (fin5to7 i).val < 5 := i.isLt
  rw [dite_eq_left hlt, dite_eq_left hlt] at hi
  exact hi

lemma emb5_row_eq (C : Mat5 F2) (i : Fin 7) :
    (emb5 F2 C).row i =
      if h : i.val < 5 then pad5to7 (C.row ⟨i.val, h⟩) else 0 := by
  funext j
  by_cases hi : i.val < 5
  · rw [dite_eq_left hi]
    by_cases hj : j.val < 5
    · simp only [Matrix.row_apply, emb5_apply, hi, hj, and_self, dite_true,
        pad5to7_apply]
    · simp only [Matrix.row_apply, emb5_apply, hi, hj, and_false, dite_false,
        dite_false, pad5to7_apply, Pi.zero_apply]
  · simp only [Matrix.row_apply, emb5_apply, hi, false_and, dite_false,
      dite_false, Pi.zero_apply]

/-- Embedding a `5 × 5` matrix in the top-left corner does not increase its rank. -/
lemma rank_emb5_le (C : Mat5 F2) : (emb5 F2 C).rank ≤ C.rank := by
  classical
  let U : Submodule F2 (Fin 5 → F2) := Submodule.span F2 (Set.range C.row)
  let f : U →ₗ[F2] (Fin 7 → F2) := pad5to7.comp U.subtype
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply pad5to7_injective
    exact hab
  have hdim : Module.finrank F2 (LinearMap.range f) = Module.finrank F2 U :=
    LinearMap.finrank_range_of_inj hfinj
  have hle : Submodule.span F2 (Set.range (emb5 F2 C).row) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    rintro v ⟨i, rfl⟩
    by_cases hi : i.val < 5
    · let i5 : Fin 5 := ⟨i.val, hi⟩
      refine ⟨⟨C.row i5, ?_⟩, ?_⟩
      · exact Submodule.subset_span ⟨i5, rfl⟩
      · change pad5to7 (C.row i5) = (emb5 F2 C).row i
        rw [emb5_row_eq, dif_pos hi]
    · refine ⟨⟨0, U.zero_mem⟩, ?_⟩
      change pad5to7 (0 : Fin 5 → F2) = (emb5 F2 C).row i
      rw [pad5to7_zero, emb5_row_eq, dif_neg hi]
  have hfr : Module.finrank F2 (Submodule.span F2 (Set.range (emb5 F2 C).row)) ≤
      Module.finrank F2 (LinearMap.range f) := Submodule.finrank_mono hle
  rw [Matrix.finrank_span_range_row] at hfr
  rw [hdim] at hfr
  have hU : Module.finrank F2 U = C.rank := by
    rw [Matrix.finrank_span_range_row]
  rw [hU] at hfr
  exact hfr

/-- The embedding `K_S → V_K`, `C ↦ diag(C,0)`. -/
def embKLin : KSpace F2 →ₗ[F2] Vmon F2 :=
  ((emb5Linear F2).comp (KSpace F2).subtype).codRestrict (Vmon F2) (fun C => by
    change emb5 F2 C.1 ∈ Vmon F2
    rw [emb5_mem_Vmon_iff]
    exact C.2)

@[simp] lemma embKLin_apply_coe (C : KSpace F2) :
    ((embKLin C : Vmon F2) : Mat7 F2) = emb5 F2 C.1 := rfl

/-- A matrix in `K_Λ` for a three-dimensional `Λ` has rank at most two. -/
lemma rank_le_two_of_mem_KLambda {Lam : Submodule F2 V5} (hLam : IsThreeSpace Lam)
    {C : KSpace F2} (hC : C ∈ KLambda Lam) : C.1.rank ≤ 2 := by
  have hker : Lam ≤ LinearMap.ker C.1.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker]
    exact hC v hv
  have hkerdim : 3 ≤ Module.finrank F2 (LinearMap.ker C.1.mulVecLin) := by
    rw [← hLam]
    exact Submodule.finrank_mono hker
  have hsum0 := LinearMap.finrank_range_add_finrank_ker C.1.mulVecLin
  rw [Matrix.finrank_range_mulVecLin] at hsum0
  have hV5 : Module.finrank F2 V5 = 5 := by
    change Module.finrank F2 (Fin 5 → F2) = 5
    exact Module.finrank_fin_fun (R := F2) (n := 5)
  have hsum : C.1.rank + Module.finrank F2 (LinearMap.ker C.1.mulVecLin) = 5 :=
    hsum0.trans hV5
  have hle : C.1.rank + 3 ≤ 5 := by
    calc C.1.rank + 3
        ≤ C.1.rank + Module.finrank F2 (LinearMap.ker C.1.mulVecLin) :=
          Nat.add_le_add_left hkerdim _
      _ = 5 := hsum
  have hle' : C.1.rank ≤ 5 - 3 := Nat.le_sub_of_add_le hle
  have hsub : (5 - 3 : ℕ) = 2 := by norm_num
  rwa [hsub] at hle'

/-! ## Lemma `lem:s0-reduction` -/

/-- The image of `K_Λ` under a linear map `π : K_S → F₂³`. -/
noncomputable def imageKLambda (π : KSpace F2 →ₗ[F2] (Fin 3 → F2))
    (Lam : Submodule F2 V5) : Submodule F2 (Fin 3 → F2) :=
  LinearMap.range (π.comp (KLambda Lam).subtype)

lemma mem_imageKLambda {π : KSpace F2 →ₗ[F2] (Fin 3 → F2)}
    {Lam : Submodule F2 V5} {y : Fin 3 → F2} :
    y ∈ imageKLambda π Lam ↔ ∃ C : KSpace F2, C ∈ KLambda Lam ∧ π C = y := by
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨C.1, C.2, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨⟨C, hC⟩, rfl⟩

lemma kills_of_vanishes_imageKLambda {π : KSpace F2 →ₗ[F2] (Fin 3 → F2)}
    {Lam : Submodule F2 V5} {θ : Module.Dual F2 (Fin 3 → F2)}
    (hθ : ∀ y ∈ imageKLambda π Lam, θ y = 0) :
    Kills (θ.comp π) Lam := by
  intro C hC
  apply hθ
  rw [mem_imageKLambda]
  exact ⟨C, hC, rfl⟩

/-- `lem:s0-reduction`: a codimension-three fibre `{C ∈ K_S : π C = b}`
avoiding rank at most two produces four corners of an affine plane of
functionals in `K_S^*` that kill every `K_Λ`. -/
theorem s0_reduction
    (π : KSpace F2 →ₗ[F2] (Fin 3 → F2)) (hπ : Function.Surjective π)
    {b : Fin 3 → F2} (hb : b ≠ 0)
    (havoid : ∀ C : KSpace F2, π C = b → ¬ C.1.rank ≤ 2) :
    ∃ f0 f1 f2 f3 : Module.Dual F2 (KSpace F2),
      AffinePlaneCorners f0 f1 f2 f3 ∧
      ∀ Lam : Submodule F2 V5, IsThreeSpace Lam →
        Kills f0 Lam ∨ Kills f1 Lam ∨ Kills f2 Lam ∨
          Kills f3 Lam := by
  obtain ⟨f0, f1, f2, f3, hcorners, hcover⟩ :=
    exists_four_corners_of_surj π hπ hb
  refine ⟨f0, f1, f2, f3, hcorners, ?_⟩
  intro Lam hLam
  by_cases hbimg : b ∈ imageKLambda π Lam
  · exfalso
    rw [mem_imageKLambda] at hbimg
    obtain ⟨C, hC, hπC⟩ := hbimg
    exact havoid C hπC (rank_le_two_of_mem_KLambda hLam hC)
  · obtain ⟨θ, hθb, hθvanish⟩ :=
      exists_dual_eq_one_of_not_mem (imageKLambda π Lam) hbimg
    have hkills : Kills (θ.comp π) Lam :=
      kills_of_vanishes_imageKLambda hθvanish
    rcases hcover θ hθb with h | h | h | h
    · left; rw [← h]; exact hkills
    · right; left; rw [← h]; exact hkills
    · right; right; left; rw [← h]; exact hkills
    · right; right; right; rw [← h]; exact hkills

/-! ## The stratum `s = 0` and Proposition `prop:monomial-s0` -/

/-- The stratum `s = 0` for a surjective quotient of `V_K`: the quotient
vanishes on the border `U`. -/
def StratumS0 (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) : Prop :=
  Function.Surjective π ∧
    ∀ B : borderU F2, π ⟨B.1, borderU_le_Vmon B.2⟩ = 0

/-- The quotient `π : V_K → F₂³` descends to `K_S`. -/
def quotientKSpace (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    KSpace F2 →ₗ[F2] (Fin 3 → F2) :=
  π.comp embKLin

lemma quotientKSpace_surjective (π : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (hπ : Function.Surjective π)
    (hs0 : ∀ B : borderU F2, π ⟨B.1, borderU_le_Vmon B.2⟩ = 0) :
    Function.Surjective (quotientKSpace π) := by
  intro y
  obtain ⟨M, hM⟩ := hπ y
  let C : KSpace F2 := ⟨topLeftLin F2 M.1, (mem_Vmon_iff M.1).mp M.2⟩
  have hD : M.1 - emb5 F2 C.1 ∈ borderU F2 := by
    change topLeftLin F2 (M.1 - emb5 F2 C.1) = 0
    rw [map_sub, topLeft_emb5, sub_self]
  let Dv : Vmon F2 := ⟨M.1 - emb5 F2 C.1, borderU_le_Vmon hD⟩
  have hdecomp : M = embKLin C + Dv := by
    apply Subtype.ext
    change M.1 = emb5 F2 C.1 + (M.1 - emb5 F2 C.1)
    abel
  have hDzero : π Dv = 0 := hs0 ⟨M.1 - emb5 F2 C.1, hD⟩
  refine ⟨C, ?_⟩
  change π (embKLin C) = y
  rw [← hM, hdecomp, map_add, hDzero, add_zero]

/-- The main consequence of Lemma `lem:s0-reduction`: assuming
`NoAffinePlaneCover`, every `s = 0` fibre over `V_K` contains a matrix of
rank at most two. -/
theorem prop_monomial_s0_fibre
    (hcover : NoAffinePlaneCover)
    (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (hs0 : StratumS0 π)
    {b : Fin 3 → F2} (hb : b ≠ 0) :
    ∃ M : Vmon F2, π M = b ∧ M.1.rank ≤ 2 := by
  classical
  by_contra hno
  have havoid : ∀ M : Vmon F2, π M = b → ¬ M.1.rank ≤ 2 := by
    intro M hM hrank
    exact hno ⟨M, hM, hrank⟩
  let πK : KSpace F2 →ₗ[F2] (Fin 3 → F2) := quotientKSpace π
  have hπK : Function.Surjective πK :=
    quotientKSpace_surjective π hs0.1 hs0.2
  have havoidK : ∀ C : KSpace F2, πK C = b → ¬ C.1.rank ≤ 2 := by
    intro C hC hrank
    have hM : π (embKLin C) = b := hC
    have hle : (embKLin C).1.rank ≤ C.1.rank := by
      change (emb5 F2 C.1).rank ≤ C.1.rank
      exact rank_emb5_le C.1
    exact havoid (embKLin C) hM (le_trans hle hrank)
  obtain ⟨f0, f1, f2, f3, hcorners, hcoverall⟩ :=
    s0_reduction πK hπK hb havoidK
  obtain ⟨Lam, hLam, hnot⟩ := hcover f0 f1 f2 f3 hcorners
  exact hnot (hcoverall Lam hLam)

/-- A codimension-three affine subspace of `V_K` in stratum `s = 0`. -/
def IsS0Affine (T : AffineSubspace F2 (Mat7 F2)) : Prop :=
  ∃ (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2),
    StratumS0 π ∧ b ≠ 0 ∧
      ∀ M : Mat7 F2, M ∈ T ↔ ∃ hM : M ∈ Vmon F2, π ⟨M, hM⟩ = b

/-- `prop:monomial-s0` (conditional on the finite-geometry assertion
`NoAffinePlaneCover`). -/
theorem prop_monomial_s0
    (hcover : NoAffinePlaneCover)
    (T : AffineSubspace F2 (Mat7 F2)) (hT : IsS0Affine T) :
    ∃ M : Mat7 F2, M ∈ T ∧ M.rank ≤ 2 := by
  obtain ⟨π, b, hs0, hb, hTmemb⟩ := hT
  obtain ⟨M, hπM, hrank⟩ := prop_monomial_s0_fibre hcover π hs0 hb
  refine ⟨M.1, ?_, hrank⟩
  rw [hTmemb]
  exact ⟨M.2, hπM⟩

end

end Monomial
end ZpdAffineRank
