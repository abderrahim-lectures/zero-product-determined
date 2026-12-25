import Research.Zpd.AffineRankN11

/-!
# The four-corner reduction for `zpd-affine-rank-n11.tex`

This module proves the statement-level steps of the `s = 0` analysis that do
not depend on a finite computer enumeration:

* the corrected four-corner statement `prop:no-cover` implies `cor:no-s0`
  (no affine codimension-three subspace of `K_nf(F₂)` avoids matrices of
  rank at most two);
* elementary dual-separation lemmas reused by the `s = 1` analysis.

The statement `prop:no-cover` of the paper is about four **nonzero** corners
of an affine plane in the dual space.  `AffineRankN11.AffinePlaneCorners` is
corrected accordingly: without excluding the zero functional a "plane"
containing `0` would be killed by `0` on every `L_V` and the statement would
be false.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdAffineRank
namespace N11

noncomputable section

/-! ## Elementary rank and dual-separation lemmas -/

/-- A `6 × 6` matrix whose column space is contained in a linear subspace
`V` of dimension at most two has rank at most two. -/
lemma rank_le_two_of_col_mem {V : Submodule F2 (Fin 6 → F2)}
    (hV : Module.finrank F2 V = 2) {A : Mat6 F2}
    (hA : ∀ j : Fin 6, A.col j ∈ V) : A.rank ≤ 2 := by
  rw [← Matrix.finrank_span_range_col]
  have hspan : Submodule.span F2 (Set.range A.col) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hA j
  calc Module.finrank F2 ↥(Submodule.span F2 (Set.range A.col))
      ≤ Module.finrank F2 V := Submodule.finrank_mono hspan
    _ = 2 := hV

/-- If `b` is not in a subspace `W` of an `F₂`-vector space, there is a
linear functional equal to `1` at `b` and vanishing on `W`. -/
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

/-- Every element of `F₂ = ZMod 2` is `0` or `1`. -/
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
  have hpp : p + p + p + p = 0 := by
    rw [show p + p + p + p = (p + p) + (p + p) by abel, hp]
    rw [zero_add]
  have hq := f2_add_self q
  have hr := f2_add_self r
  calc p + (p + q) + (p + r) + (p + q + r)
      = (p + p + p + p) + (q + q) + (r + r) := by abel
    _ = 0 := by rw [hpp, hq, hr]; simp

/-! ## The four corners of a codimension-three slice -/

/-- The subspace of `K_nf` of matrices whose columns lie in a fixed subspace
`V ≤ F₂⁶`, i.e. the paper's `L_V`. -/
def LVSub (V : Submodule F2 (Fin 6 → F2)) : Submodule F2 (KNf F2) where
  carrier := {A : KNf F2 | ∀ j : Fin 6, A.1.col j ∈ V}
  add_mem' := by
    intro A B hA hB j
    have h : (A + B).1.col j = A.1.col j + B.1.col j := by
      ext i
      rfl
    rw [h]
    exact V.add_mem (hA j) (hB j)
  zero_mem' := by
    intro j
    exact V.zero_mem
  smul_mem' := by
    intro a A hA j
    have h : (a • A).1.col j = a • A.1.col j := by
      ext i
      rfl
    rw [h]
    exact V.smul_mem a (hA j)

@[simp]
lemma mem_LVSub {V : Submodule F2 (Fin 6 → F2)} {A : KNf F2} :
    A ∈ LVSub V ↔ ∀ j : Fin 6, A.1.col j ∈ V := Iff.rfl

/-- The image of `L_V` under a linear map. -/
noncomputable def imageLV (π : KNf F2 →ₗ[F2] (Fin 3 → F2))
    (V : Submodule F2 (Fin 6 → F2)) : Submodule F2 (Fin 3 → F2) :=
  LinearMap.range (π.comp (LVSub V).subtype)

lemma mem_imageLV {π : KNf F2 →ₗ[F2] (Fin 3 → F2)}
    {V : Submodule F2 (Fin 6 → F2)} {y : Fin 3 → F2} :
    y ∈ imageLV π V ↔ ∃ A : KNf F2, A ∈ LVSub V ∧ π A = y := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.1, A.2, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨⟨A, hA⟩, rfl⟩

/-- If `θ` vanishes on `π(L_V)` then `θ ∘ π` vanishes on `L_V`. -/
lemma kills_of_vanishes_imageLV {π : KNf F2 →ₗ[F2] (Fin 3 → F2)}
    {V : Submodule F2 (Fin 6 → F2)}
    {θ : Module.Dual F2 (Fin 3 → F2)}
    (hθ : ∀ y ∈ imageLV π V, θ y = 0) :
    Kills (θ.comp π) V := by
  intro A hA
  apply hθ
  rw [mem_imageLV]
  exact ⟨A, hA, rfl⟩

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

/-- Addition in any `F₂`-vector space is of exponent two. -/
lemma add_self_eq_zero_of_f2 {V : Type*} [AddCommGroup V] [Module F2 V]
    (x : V) : x + x = 0 := by
  have h2 : (2 : F2) = 0 := rfl
  calc x + x = (2 : F2) • x := by
        rw [two_smul]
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
  -- One coordinate of `b` is `1`.
  have hex : ∃ i : Fin 3, b i = 1 := by
    by_contra h
    apply hb
    funext i
    rcases f2_eq_zero_or_one (b i) with h0 | h1
    · exact h0
    · exact (h ⟨i, h1⟩).elim
  obtain ⟨i0, hi0⟩ := hex
  -- The three cases for the position of the `1` in `b`.
  have hcase : i0 = 0 ∨ i0 = 1 ∨ i0 = 2 := by
    fin_cases i0 <;> simp
  rcases hcase with rfl | rfl | rfl
  · -- `b 0 = 1`
    let φ1 : Module.Dual F2 (Fin 3 → F2) :=
      coord3 1 + b 1 • coord3 0
    let φ2 : Module.Dual F2 (Fin 3 → F2) :=
      coord3 2 + b 2 • coord3 0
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
      -- `hθ` says the three terms at `b` sum to zero.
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
  · -- `b 1 = 1`
    let φ1 : Module.Dual F2 (Fin 3 → F2) :=
      coord3 0 + b 0 • coord3 1
    let φ2 : Module.Dual F2 (Fin 3 → F2) :=
      coord3 2 + b 2 • coord3 1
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
  · -- `b 2 = 1`
    let φ1 : Module.Dual F2 (Fin 3 → F2) :=
      coord3 0 + b 0 • coord3 2
    let φ2 : Module.Dual F2 (Fin 3 → F2) :=
      coord3 1 + b 1 • coord3 2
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
map `π : K_nf → F₂³` with the four functionals `θ` satisfying `θ b = 1` for a
fixed nonzero `b`.  They are the four corners of an affine plane in `K_nf^*`
and any functional `θ` with `θ b = 1` is one of these four. -/
lemma exists_four_corners_of_nonzero
    (π : KNf F2 →ₗ[F2] (Fin 3 → F2)) (hπ : Function.Surjective π)
    {b : Fin 3 → F2} (hb : b ≠ 0) :
    ∃ f0 f1 f2 f3 : Module.Dual F2 (KNf F2),
      AffinePlaneCorners f0 f1 f2 f3 ∧
      (∀ θ : Module.Dual F2 (Fin 3 → F2), θ b = 1 →
        θ.comp π = f0 ∨ θ.comp π = f1 ∨
          θ.comp π = f2 ∨ θ.comp π = f3) := by
  obtain ⟨θ0, φ1, φ2, hθ0, hφ1b, hφ2b, hφ1ne, hφ2ne, hφ12ne, hspan⟩ :=
    exists_theta_coords b hb
  let f0 : Module.Dual F2 (KNf F2) := θ0.comp π
  let f1 : Module.Dual F2 (KNf F2) := (θ0 + φ1).comp π
  let f2 : Module.Dual F2 (KNf F2) := (θ0 + φ2).comp π
  let f3 : Module.Dual F2 (KNf F2) := (θ0 + φ1 + φ2).comp π
  have hadd_self_dual : ∀ g : Module.Dual F2 (Fin 3 → F2), g + g = 0 :=
    fun g => add_self_eq_zero_of_f2 g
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
      have hx0 : (g.comp π) x = (0 : Module.Dual F2 (KNf F2)) x := by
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
  have hcorners : AffinePlaneCorners f0 f1 f2 f3 :=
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

/-! ## `prop:no-cover` implies `cor:no-s0` -/

/-- The direction of an affine subspace contained in a linear subspace is
contained in that subspace. -/
lemma direction_le_of_subset {V : Type*} [AddCommGroup V] [Module F2 V]
    {S : AffineSubspace F2 V}
    {W : Submodule F2 V} (hS : (↑S : Set V) ⊆ ↑W)
    (hne : (↑S : Set V).Nonempty) :
    S.direction ≤ W := by
  rcases hne with ⟨x0, hx0⟩
  intro v hv
  have hx0W : x0 ∈ W := hS hx0
  have hv' : x0 + v ∈ S := by
    have hvadd := AffineSubspace.vadd_mem_of_mem_direction hv hx0
    have heq : v +ᵥ x0 = v + x0 := vadd_eq_add v x0
    rw [heq] at hvadd
    have hcomm : v + x0 = x0 + v := add_comm v x0
    rwa [hcomm] at hvadd
  have hx0vW : x0 + v ∈ W := hS hv'
  have hsub := W.sub_mem hx0vW hx0W
  convert hsub using 1
  abel

/-- `prop:no-cover` implies `cor:no-s0`: if an affine codimension-three
subspace `S` of `K_nf` avoided rank at most two, its defining surjection
`π : K_nf → F₂³` would produce four corners of an affine plane in `K_nf^*`
killing every `L_V`, contradicting `prop:no-cover`. -/
theorem prop_no_cover_implies_cor_no_s0 (hcover : prop_no_cover) : cor_no_s0 := by
  intro S hSsub hSne hdim havoid
  rcases hSne with ⟨x0, hx0⟩
  have hdir_le : S.direction ≤ KNf F2 :=
    direction_le_of_subset hSsub ⟨x0, hx0⟩
  let D : Submodule F2 (KNf F2) :=
    S.direction.comap (KNf F2).subtype
  have hDfin : Module.finrank F2 D = 28 := by
    have hEq := LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hdir_le)
    rw [hEq, hdim]
  have hKNf : Module.finrank F2 (KNf F2) = 31 := finrank_KNf
  have hquot : Module.finrank F2 (KNf F2 ⧸ D) = 3 := by
    have h := Submodule.finrank_quotient_add_finrank D
    rw [hKNf, hDfin] at h
    linarith
  let eQ : (KNf F2 ⧸ D) ≃ₗ[F2] (Fin 3 → F2) :=
    LinearEquiv.ofFinrankEq (KNf F2 ⧸ D) (Fin 3 → F2)
      (by rw [hquot, Module.finrank_fin_fun])
  let π : KNf F2 →ₗ[F2] (Fin 3 → F2) :=
    eQ.toLinearMap.comp (Submodule.mkQ D)
  have hπsurj : Function.Surjective π := by
    intro y
    obtain ⟨q, hq⟩ := eQ.surjective y
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective D q
    exact ⟨v, by simpa [π] using hq⟩
  have hπker : LinearMap.ker π = D := by
    ext v
    constructor
    · intro hv
      have h0 : eQ (Submodule.mkQ D v) = 0 := by
        have hv0 : π v = 0 := LinearMap.mem_ker.mp hv
        simpa [π] using hv0
      have hq0 : Submodule.mkQ D v = 0 := eQ.map_eq_zero_iff.mp h0
      exact (Submodule.Quotient.mk_eq_zero D).mp hq0
    · intro hv
      change π v = 0
      have hq0 : Submodule.mkQ D v = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hv
      simp [π, hq0]
  let x0K : KNf F2 := ⟨x0, hSsub hx0⟩
  let b : Fin 3 → F2 := π x0K
  have hb : b ≠ 0 := by
    intro hb0
    have hx0ker : x0K ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker]
      exact hb0
    have hx0D : x0K ∈ D := by
      rw [← hπker]
      exact hx0ker
    have hx0dir : x0 ∈ S.direction := hx0D
    have hmem0 : (0 : Mat6 F2) ∈ S := by
      have hv := AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.neg_mem _ hx0dir) hx0
      have heq : (-x0) +ᵥ x0 = (0 : Mat6 F2) := by
        rw [vadd_eq_add]
        exact neg_add_cancel x0
      rwa [heq] at hv
    have h3 := havoid (0 : Mat6 F2) hmem0
    rw [Matrix.rank_zero] at h3
    exact (by norm_num : ¬ (3 : ℕ) ≤ 0) h3
  -- Four corners from the affine hyperplane `{θ | θ b = 1}`.
  obtain ⟨f0, f1, f2, f3, hcorners, hθcover⟩ :=
    exists_four_corners_of_nonzero π hπsurj hb
  apply hcover f0 f1 f2 f3 hcorners
  intro V hV
  by_cases hbV : b ∈ imageLV π V
  · -- Then `S` contains a matrix of rank at most two, contradiction.
    exfalso
    rw [mem_imageLV] at hbV
    obtain ⟨A, hAcol, hπA⟩ := hbV
    have hker : A - x0K ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker]
      simp only [map_sub, hπA, b]
      exact sub_self (π x0K)
    have hmemD : A - x0K ∈ D := by
      rw [← hπker]
      exact hker
    have hdir : A.1 - x0 ∈ S.direction := hmemD
    have hmemS : A.1 ∈ S := by
      have hv := AffineSubspace.vadd_mem_of_mem_direction hdir hx0
      have heq : (A.1 - x0) +ᵥ x0 = A.1 := by
        rw [vadd_eq_add]
        abel
      rwa [heq] at hv
    have hrank3 : 3 ≤ A.1.rank := havoid A.1 hmemS
    have hrank2 : A.1.rank ≤ 2 := by
      apply rank_le_two_of_col_mem hV
      intro j
      exact hAcol j
    linarith
  · -- Otherwise a dual functional separates `b` from `π(L_V)`.
    obtain ⟨θ, hθb, hθvanish⟩ :=
      exists_dual_eq_one_of_not_mem (imageLV π V) hbV
    have hkills : Kills (θ.comp π) V :=
      kills_of_vanishes_imageLV hθvanish
    rcases hθcover θ hθb with h | h | h | h
    · left; rw [← h]; exact hkills
    · right; left; rw [← h]; exact hkills
    · right; right; left; rw [← h]; exact hkills
    · right; right; right; rw [← h]; exact hkills

end

end N11
end ZpdAffineRank
