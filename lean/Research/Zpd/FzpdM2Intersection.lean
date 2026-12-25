import Research.Zpd.FzpdM2Statements

/-!
# Proof of `lem:intersection` (`Statement_intersection`)

Coordinate algebra for the intersection `I(α) = ⋂_s (F α + K_s)` in
`P_3(F) = F^6`.  All arguments are valid over an arbitrary field.
-/

open scoped BigOperators
open Matrix
open LinearMap
open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2

variable {F : Type*} [Field F]

/-- The vector `(a₀, …, a₅) ∈ F^6` written as a function on `Fin 6`. -/
def vec6 (a0 a1 a2 a3 a4 a5 : F) : Fin 6 → F
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | _ => a5

@[simp] lemma vec6_0 (a0 a1 a2 a3 a4 a5 : F) : vec6 a0 a1 a2 a3 a4 a5 0 = a0 := rfl
@[simp] lemma vec6_1 (a0 a1 a2 a3 a4 a5 : F) : vec6 a0 a1 a2 a3 a4 a5 1 = a1 := rfl
@[simp] lemma vec6_2 (a0 a1 a2 a3 a4 a5 : F) : vec6 a0 a1 a2 a3 a4 a5 2 = a2 := rfl
@[simp] lemma vec6_3 (a0 a1 a2 a3 a4 a5 : F) : vec6 a0 a1 a2 a3 a4 a5 3 = a3 := rfl
@[simp] lemma vec6_4 (a0 a1 a2 a3 a4 a5 : F) : vec6 a0 a1 a2 a3 a4 a5 4 = a4 := rfl
@[simp] lemma vec6_5 (a0 a1 a2 a3 a4 a5 : F) : vec6 a0 a1 a2 a3 a4 a5 5 = a5 := rfl

/-- Every vector in `F^6` is `vec6` of its coordinates. -/
lemma vec6_eta (α : Fin 6 → F) : α = vec6 (α 0) (α 1) (α 2) (α 3) (α 4) (α 5) := by
  funext i
  fin_cases i <;> rfl

/-- The coordinates of the `K_s` bases in `F^6`. -/
@[simp] lemma k0a : vec6 (1 : F) (-1) 0 0 0 0 = ![1, -1, 0, 0, 0, 0] := by
  funext i; fin_cases i <;> rfl
@[simp] lemma k0b : vec6 (0 : F) 0 0 1 0 (-1) = ![0, 0, 0, 1, 0, -1] := by
  funext i; fin_cases i <;> rfl
@[simp] lemma k1a : vec6 (0 : F) 0 1 (-1) 0 0 = ![0, 0, 1, -1, 0, 0] := by
  funext i; fin_cases i <;> rfl
@[simp] lemma k1b : vec6 (0 : F) 1 0 0 (-1) 0 = ![0, 1, 0, 0, -1, 0] := by
  funext i; fin_cases i <;> rfl
@[simp] lemma k2a : vec6 (1 : F) 0 (-1) 0 0 0 = ![1, 0, -1, 0, 0, 0] := by
  funext i; fin_cases i <;> rfl
@[simp] lemma k2b : vec6 (0 : F) 0 0 0 1 (-1) = ![0, 0, 0, 0, 1, -1] := by
  funext i; fin_cases i <;> rfl

/-- Membership in `K₀ = span{e₀-e₁, e₃-e₅}`. -/
lemma mem_Kspace0_iff (z : P3c F) :
    z ∈ Kspace F 0 ↔ z 2 = 0 ∧ z 4 = 0 ∧ z 0 + z 1 = 0 ∧ z 3 + z 5 = 0 := by
  have hK : Kspace F 0 = Submodule.span F
      {vec6 (1 : F) (-1) 0 0 0 0, vec6 (0 : F) 0 0 1 0 (-1)} := by
    simp only [Kspace, ← k0a, ← k0b]
  constructor
  · intro hz
    rw [hK, Submodule.mem_span_pair] at hz
    obtain ⟨a, b, rfl⟩ := hz
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> ring
  · rintro ⟨h2, h4, h01, h35⟩
    rw [hK, Submodule.mem_span_pair]
    refine ⟨z 0, z 3, ?_⟩
    funext i
    fin_cases i
    · change (z 0 • vec6 (1 : F) (-1) 0 0 0 0 + z 3 • vec6 (0 : F) 0 0 1 0 (-1)) 0 = z 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_0, vec6_3]
      ring
    · change (z 0 • vec6 (1 : F) (-1) 0 0 0 0 + z 3 • vec6 (0 : F) 0 0 1 0 (-1)) 1 = z 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_1, vec6_3]
      rw [eq_neg_of_add_eq_zero_left h01]
      ring
    · change (z 0 • vec6 (1 : F) (-1) 0 0 0 0 + z 3 • vec6 (0 : F) 0 0 1 0 (-1)) 2 = z 2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_2, vec6_3]
      ring_nf
      exact h2.symm
    · change (z 0 • vec6 (1 : F) (-1) 0 0 0 0 + z 3 • vec6 (0 : F) 0 0 1 0 (-1)) 3 = z 3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_3]
      ring
    · change (z 0 • vec6 (1 : F) (-1) 0 0 0 0 + z 3 • vec6 (0 : F) 0 0 1 0 (-1)) 4 = z 4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_3, vec6_4]
      ring_nf
      exact h4.symm
    · change (z 0 • vec6 (1 : F) (-1) 0 0 0 0 + z 3 • vec6 (0 : F) 0 0 1 0 (-1)) 5 = z 5
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_3, vec6_5]
      rw [eq_neg_of_add_eq_zero_left h35]
      ring

/-- Membership in `K₁ = span{e₂-e₃, e₁-e₄}`. -/
lemma mem_Kspace1_iff (z : P3c F) :
    z ∈ Kspace F 1 ↔ z 0 = 0 ∧ z 5 = 0 ∧ z 2 + z 3 = 0 ∧ z 1 + z 4 = 0 := by
  have hK : Kspace F 1 = Submodule.span F
      {vec6 (0 : F) 0 1 (-1) 0 0, vec6 (0 : F) 1 0 0 (-1) 0} := by
    simp only [Kspace, ← k1a, ← k1b]
  constructor
  · intro hz
    rw [hK, Submodule.mem_span_pair] at hz
    obtain ⟨a, b, rfl⟩ := hz
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> ring
  · rintro ⟨h0, h5, h23, h14⟩
    rw [hK, Submodule.mem_span_pair]
    refine ⟨z 2, z 1, ?_⟩
    funext i
    fin_cases i
    · change (z 2 • vec6 (0 : F) 0 1 (-1) 0 0 + z 1 • vec6 (0 : F) 1 0 0 (-1) 0) 0 = z 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_0, vec6_2]
      ring_nf
      exact h0.symm
    · change (z 2 • vec6 (0 : F) 0 1 (-1) 0 0 + z 1 • vec6 (0 : F) 1 0 0 (-1) 0) 1 = z 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_1, vec6_2]
      ring
    · change (z 2 • vec6 (0 : F) 0 1 (-1) 0 0 + z 1 • vec6 (0 : F) 1 0 0 (-1) 0) 2 = z 2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_1, vec6_2]
      ring
    · change (z 2 • vec6 (0 : F) 0 1 (-1) 0 0 + z 1 • vec6 (0 : F) 1 0 0 (-1) 0) 3 = z 3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_1, vec6_3]
      rw [eq_neg_of_add_eq_zero_left h23]
      ring
    · change (z 2 • vec6 (0 : F) 0 1 (-1) 0 0 + z 1 • vec6 (0 : F) 1 0 0 (-1) 0) 4 = z 4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_1, vec6_4]
      rw [eq_neg_of_add_eq_zero_left h14]
      ring
    · change (z 2 • vec6 (0 : F) 0 1 (-1) 0 0 + z 1 • vec6 (0 : F) 1 0 0 (-1) 0) 5 = z 5
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_2, vec6_5]
      ring_nf
      exact h5.symm

/-- Membership in `K₂ = span{e₀-e₂, e₄-e₅}`. -/
lemma mem_Kspace2_iff (z : P3c F) :
    z ∈ Kspace F 2 ↔ z 1 = 0 ∧ z 3 = 0 ∧ z 0 + z 2 = 0 ∧ z 4 + z 5 = 0 := by
  have hK : Kspace F 2 = Submodule.span F
      {vec6 (1 : F) 0 (-1) 0 0 0, vec6 (0 : F) 0 0 0 1 (-1)} := by
    simp only [Kspace, ← k2a, ← k2b]
  constructor
  · intro hz
    rw [hK, Submodule.mem_span_pair] at hz
    obtain ⟨a, b, rfl⟩ := hz
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> ring
  · rintro ⟨h1, h3, h02, h45⟩
    rw [hK, Submodule.mem_span_pair]
    refine ⟨z 0, z 4, ?_⟩
    funext i
    fin_cases i
    · change (z 0 • vec6 (1 : F) 0 (-1) 0 0 0 + z 4 • vec6 (0 : F) 0 0 0 1 (-1)) 0 = z 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_0, vec6_4]
      ring
    · change (z 0 • vec6 (1 : F) 0 (-1) 0 0 0 + z 4 • vec6 (0 : F) 0 0 0 1 (-1)) 1 = z 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_1, vec6_4]
      ring_nf
      exact h1.symm
    · change (z 0 • vec6 (1 : F) 0 (-1) 0 0 0 + z 4 • vec6 (0 : F) 0 0 0 1 (-1)) 2 = z 2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_2, vec6_4]
      rw [eq_neg_of_add_eq_zero_left h02]
      ring
    · change (z 0 • vec6 (1 : F) 0 (-1) 0 0 0 + z 4 • vec6 (0 : F) 0 0 0 1 (-1)) 3 = z 3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_0, vec6_3, vec6_4]
      ring_nf
      exact h3.symm
    · change (z 0 • vec6 (1 : F) 0 (-1) 0 0 0 + z 4 • vec6 (0 : F) 0 0 0 1 (-1)) 4 = z 4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_0, vec6_4]
      ring
    · change (z 0 • vec6 (1 : F) 0 (-1) 0 0 0 + z 4 • vec6 (0 : F) 0 0 0 1 (-1)) 5 = z 5
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec6_0, vec6_4, vec6_5]
      rw [eq_neg_of_add_eq_zero_left h45]
      ring

/-- The vector `x(c₀,c₁,c₂)` obtained from the six fixed coordinates of
`x ∈ F α + K_s`. -/
noncomputable def xvec (α : P3c F) (c0 c1 c2 : F) : P3c F :=
  vec6 (c1 * α 0) (c2 * α 1) (c0 * α 2) (c2 * α 3) (c0 * α 4) (c1 * α 5)

@[simp] lemma xvec_0 (α : P3c F) (c0 c1 c2 : F) : xvec α c0 c1 c2 0 = c1 * α 0 := rfl
@[simp] lemma xvec_1 (α : P3c F) (c0 c1 c2 : F) : xvec α c0 c1 c2 1 = c2 * α 1 := rfl
@[simp] lemma xvec_2 (α : P3c F) (c0 c1 c2 : F) : xvec α c0 c1 c2 2 = c0 * α 2 := rfl
@[simp] lemma xvec_3 (α : P3c F) (c0 c1 c2 : F) : xvec α c0 c1 c2 3 = c2 * α 3 := rfl
@[simp] lemma xvec_4 (α : P3c F) (c0 c1 c2 : F) : xvec α c0 c1 c2 4 = c0 * α 4 := rfl
@[simp] lemma xvec_5 (α : P3c F) (c0 c1 c2 : F) : xvec α c0 c1 c2 5 = c1 * α 5 := rfl

/-- The six linear equations `N(α)(d₀,d₁) = 0`. -/
def Nrows (α : P3c F) (d0 d1 : F) : Prop :=
  (α 0 * d0 + α 1 * d1 = 0) ∧
  (α 5 * d0 + α 3 * d1 = 0) ∧
  (-(α 2 + α 3) * d0 + α 3 * d1 = 0) ∧
  (-(α 1 + α 4) * d0 + α 1 * d1 = 0) ∧
  (α 0 * d0 - (α 0 + α 2) * d1 = 0) ∧
  (α 5 * d0 - (α 4 + α 5) * d1 = 0)

/-- Characterisation of `I(α)` by the `c`-parametrisation and `Nrows`. -/
lemma mem_Ialpha_iff (α : P3c F) (x : P3c F) :
    x ∈ Ialpha F α ↔
      ∃ c0 c1 c2 : F, x = xvec α c0 c1 c2 ∧ Nrows α (c1 - c0) (c2 - c0) := by
  constructor
  · intro hx
    simp only [Ialpha, Submodule.mem_inf] at hx
    obtain ⟨hx0, hx1, hx2⟩ := hx
    obtain ⟨y0, hy0, z0, hz0, hyz0⟩ := Submodule.mem_sup.mp hx0
    obtain ⟨c0, rfl⟩ := Submodule.mem_span_singleton.mp hy0
    obtain ⟨y1, hy1, z1, hz1, hyz1⟩ := Submodule.mem_sup.mp hx1
    obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.mp hy1
    obtain ⟨y2, hy2, z2, hz2, hyz2⟩ := Submodule.mem_sup.mp hx2
    obtain ⟨c2, rfl⟩ := Submodule.mem_span_singleton.mp hy2
    obtain ⟨hz0_2, hz0_4, hz0_01, hz0_35⟩ := (mem_Kspace0_iff z0).mp hz0
    obtain ⟨hz1_0, hz1_5, hz1_23, hz1_14⟩ := (mem_Kspace1_iff z1).mp hz1
    obtain ⟨hz2_1, hz2_3, hz2_02, hz2_45⟩ := (mem_Kspace2_iff z2).mp hz2
    -- coordinate identity `x i = c_s α i + z_s i`
    have hzx : ∀ (i : Fin 6) (c : F) (z : P3c F), c • α + z = x → x i = c * α i + z i := by
      intro i c z h
      have := congrFun h i
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    have hx0e : x 0 = c0 * α 0 + z0 0 := hzx 0 c0 z0 hyz0
    have hx1e : x 1 = c0 * α 1 + z0 1 := hzx 1 c0 z0 hyz0
    have hx2e : x 2 = c0 * α 2 := by simpa only [hz0_2, add_zero] using hzx 2 c0 z0 hyz0
    have hx3e : x 3 = c0 * α 3 + z0 3 := hzx 3 c0 z0 hyz0
    have hx4e : x 4 = c0 * α 4 := by simpa only [hz0_4, add_zero] using hzx 4 c0 z0 hyz0
    have hx5e : x 5 = c0 * α 5 + z0 5 := hzx 5 c0 z0 hyz0
    have hx0f : x 0 = c1 * α 0 := by simpa only [hz1_0, add_zero] using hzx 0 c1 z1 hyz1
    have hx1f : x 1 = c1 * α 1 + z1 1 := hzx 1 c1 z1 hyz1
    have hx2f : x 2 = c1 * α 2 + z1 2 := hzx 2 c1 z1 hyz1
    have hx3f : x 3 = c1 * α 3 + z1 3 := hzx 3 c1 z1 hyz1
    have hx4f : x 4 = c1 * α 4 + z1 4 := hzx 4 c1 z1 hyz1
    have hx5f : x 5 = c1 * α 5 := by simpa only [hz1_5, add_zero] using hzx 5 c1 z1 hyz1
    have hx0g : x 0 = c2 * α 0 + z2 0 := hzx 0 c2 z2 hyz2
    have hx1g : x 1 = c2 * α 1 := by simpa only [hz2_1, add_zero] using hzx 1 c2 z2 hyz2
    have hx2g : x 2 = c2 * α 2 + z2 2 := hzx 2 c2 z2 hyz2
    have hx3g : x 3 = c2 * α 3 := by simpa only [hz2_3, add_zero] using hzx 3 c2 z2 hyz2
    have hx4g : x 4 = c2 * α 4 + z2 4 := hzx 4 c2 z2 hyz2
    have hx5g : x 5 = c2 * α 5 + z2 5 := hzx 5 c2 z2 hyz2
    refine ⟨c0, c1, c2, ?_, ?_⟩
    · funext i
      fin_cases i
      · change x 0 = xvec α c0 c1 c2 0
        rw [hx0f, xvec_0]
      · change x 1 = xvec α c0 c1 c2 1
        rw [hx1g, xvec_1]
      · change x 2 = xvec α c0 c1 c2 2
        rw [hx2e, xvec_2]
      · change x 3 = xvec α c0 c1 c2 3
        rw [hx3g, xvec_3]
      · change x 4 = xvec α c0 c1 c2 4
        rw [hx4e, xvec_4]
      · change x 5 = xvec α c0 c1 c2 5
        rw [hx5f, xvec_5]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- row 0
        have hz00 : z0 0 = (c1 - c0) * α 0 := by
          have h : c0 * α 0 + z0 0 = c1 * α 0 := by rw [← hx0e, hx0f]
          rw [sub_mul, ← h]; ring
        have hz01 : z0 1 = (c2 - c0) * α 1 := by
          have h : c0 * α 1 + z0 1 = c2 * α 1 := by rw [← hx1e, hx1g]
          rw [sub_mul, ← h]; ring
        calc
          α 0 * (c1 - c0) + α 1 * (c2 - c0)
              = (c1 - c0) * α 0 + (c2 - c0) * α 1 := by ring
          _ = z0 0 + z0 1 := by rw [hz00, hz01]
          _ = 0 := hz0_01
      · -- row 1
        have hz03 : z0 3 = (c2 - c0) * α 3 := by
          have h : c0 * α 3 + z0 3 = c2 * α 3 := by rw [← hx3e, hx3g]
          rw [sub_mul, ← h]; ring
        have hz05 : z0 5 = (c1 - c0) * α 5 := by
          have h : c0 * α 5 + z0 5 = c1 * α 5 := by rw [← hx5e, hx5f]
          rw [sub_mul, ← h]; ring
        calc
          α 5 * (c1 - c0) + α 3 * (c2 - c0)
              = (c1 - c0) * α 5 + (c2 - c0) * α 3 := by ring
          _ = z0 5 + z0 3 := by rw [hz05, hz03]
          _ = 0 := by rw [add_comm]; exact hz0_35
      · -- row 2
        have hz12 : z1 2 = -(c1 - c0) * α 2 := by
          have h : c1 * α 2 + z1 2 = c0 * α 2 := by rw [← hx2f, hx2e]
          have h' : z1 2 = c0 * α 2 - c1 * α 2 := by rw [← h]; ring
          rw [h']; ring
        have hz13 : z1 3 = (c2 - c1) * α 3 := by
          have h : c1 * α 3 + z1 3 = c2 * α 3 := by rw [← hx3f, hx3g]
          rw [sub_mul, ← h]; ring
        calc
          -(α 2 + α 3) * (c1 - c0) + α 3 * (c2 - c0)
              = -(c1 - c0) * α 2 + (c2 - c1) * α 3 := by ring
          _ = z1 2 + z1 3 := by rw [hz12, hz13]
          _ = 0 := hz1_23
      · -- row 3
        have hz11 : z1 1 = (c2 - c1) * α 1 := by
          have h : c1 * α 1 + z1 1 = c2 * α 1 := by rw [← hx1f, hx1g]
          rw [sub_mul, ← h]; ring
        have hz14 : z1 4 = -(c1 - c0) * α 4 := by
          have h : c1 * α 4 + z1 4 = c0 * α 4 := by rw [← hx4f, hx4e]
          have h' : z1 4 = c0 * α 4 - c1 * α 4 := by rw [← h]; ring
          rw [h']; ring
        calc
          -(α 1 + α 4) * (c1 - c0) + α 1 * (c2 - c0)
              = -(c1 - c0) * α 4 + (c2 - c1) * α 1 := by ring
          _ = z1 4 + z1 1 := by rw [hz14, hz11]
          _ = 0 := by rw [add_comm]; exact hz1_14
      · -- row 4
        have hz20 : z2 0 = (c1 - c2) * α 0 := by
          have h : c2 * α 0 + z2 0 = c1 * α 0 := by rw [← hx0g, hx0f]
          rw [sub_mul, ← h]; ring
        have hz22 : z2 2 = -(c2 - c0) * α 2 := by
          have h : c2 * α 2 + z2 2 = c0 * α 2 := by rw [← hx2g, hx2e]
          have h' : z2 2 = c0 * α 2 - c2 * α 2 := by rw [← h]; ring
          rw [h']; ring
        calc
          α 0 * (c1 - c0) - (α 0 + α 2) * (c2 - c0)
              = (c1 - c2) * α 0 + -(c2 - c0) * α 2 := by ring
          _ = z2 0 + z2 2 := by rw [hz20, hz22]
          _ = 0 := hz2_02
      · -- row 5
        have hz24 : z2 4 = -(c2 - c0) * α 4 := by
          have h : c2 * α 4 + z2 4 = c0 * α 4 := by rw [← hx4g, hx4e]
          have h' : z2 4 = c0 * α 4 - c2 * α 4 := by rw [← h]; ring
          rw [h']; ring
        have hz25 : z2 5 = (c1 - c2) * α 5 := by
          have h : c2 * α 5 + z2 5 = c1 * α 5 := by rw [← hx5g, hx5f]
          rw [sub_mul, ← h]; ring
        calc
          α 5 * (c1 - c0) - (α 4 + α 5) * (c2 - c0)
              = (c1 - c2) * α 5 + -(c2 - c0) * α 4 := by ring
          _ = z2 5 + z2 4 := by rw [hz25, hz24]
          _ = 0 := by rw [add_comm]; exact hz2_45
  · rintro ⟨c0, c1, c2, rfl, hN⟩
    have hcomp : ∀ (c : F) (s : Fin 3), c • α + (xvec α c0 c1 c2 - c • α) = xvec α c0 c1 c2 := by
      intro c s
      abel
    have hmem0 : xvec α c0 c1 c2 ∈ (Submodule.span F {α} ⊔ Kspace F 0) := by
      refine Submodule.mem_sup.mpr ⟨c0 • α, Submodule.mem_span_singleton.mpr ⟨c0, rfl⟩,
        xvec α c0 c1 c2 - c0 • α, ?_, ?_⟩
      · rw [mem_Kspace0_iff]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            xvec_2, xvec_4, xvec_0, xvec_1, xvec_3, xvec_5]
        · ring
        · ring
        · have h' := hN.1; ring_nf at h' ⊢; exact h'
        · have h' := hN.2.1; ring_nf at h' ⊢; exact h' 
      · abel
    have hmem1 : xvec α c0 c1 c2 ∈ (Submodule.span F {α} ⊔ Kspace F 1) := by
      refine Submodule.mem_sup.mpr ⟨c1 • α, Submodule.mem_span_singleton.mpr ⟨c1, rfl⟩,
        xvec α c0 c1 c2 - c1 • α, ?_, ?_⟩
      · rw [mem_Kspace1_iff]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            xvec_2, xvec_4, xvec_0, xvec_1, xvec_3, xvec_5]
        · ring
        · ring
        · have h' := hN.2.2.1; ring_nf at h' ⊢; exact h'
        · have h' := hN.2.2.2.1; ring_nf at h' ⊢; exact h'
      · abel
    have hmem2 : xvec α c0 c1 c2 ∈ (Submodule.span F {α} ⊔ Kspace F 2) := by
      refine Submodule.mem_sup.mpr ⟨c2 • α, Submodule.mem_span_singleton.mpr ⟨c2, rfl⟩,
        xvec α c0 c1 c2 - c2 • α, ?_, ?_⟩
      · rw [mem_Kspace2_iff]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            xvec_2, xvec_4, xvec_0, xvec_1, xvec_3, xvec_5]
        · ring
        · ring
        · have h' := hN.2.2.2.2.1; ring_nf at h' ⊢; exact h'
        · have h' := hN.2.2.2.2.2; ring_nf at h' ⊢; exact h'
      · abel
    simp only [Ialpha, Submodule.mem_inf]
    exact ⟨hmem0, hmem1, hmem2⟩


/-! ## Solving the `Nrows` equations -/

/-- The correction vector `v(d₀,d₁)` in `x = c₀ α + v`. -/
def vvec (α : P3c F) (d0 d1 : F) : P3c F :=
  vec6 (d0 * α 0) (d1 * α 1) 0 (d1 * α 3) 0 (d0 * α 5)

@[simp] lemma vvec_0 (α : P3c F) (d0 d1 : F) : vvec α d0 d1 0 = d0 * α 0 := rfl
@[simp] lemma vvec_1 (α : P3c F) (d0 d1 : F) : vvec α d0 d1 1 = d1 * α 1 := rfl
@[simp] lemma vvec_2 (α : P3c F) (d0 d1 : F) : vvec α d0 d1 2 = 0 := rfl
@[simp] lemma vvec_3 (α : P3c F) (d0 d1 : F) : vvec α d0 d1 3 = d1 * α 3 := rfl
@[simp] lemma vvec_4 (α : P3c F) (d0 d1 : F) : vvec α d0 d1 4 = 0 := rfl
@[simp] lemma vvec_5 (α : P3c F) (d0 d1 : F) : vvec α d0 d1 5 = d0 * α 5 := rfl

lemma xvec_eq_smul_add_vvec (α : P3c F) (c0 c1 c2 : F) :
    xvec α c0 c1 c2 = c0 • α + vvec α (c1 - c0) (c2 - c0) := by
  funext i
  fin_cases i <;>
    simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, xvec_0, xvec_1, xvec_2, xvec_3, xvec_4, xvec_5,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, vvec_0, vvec_1, vvec_2,
      vvec_3, vvec_4, vvec_5] <;> ring

lemma xvec_zero_smul_eq_vvec (α : P3c F) (d0 d1 : F) :
    xvec α 0 d0 d1 = vvec α d0 d1 := by
  funext i
  fin_cases i <;>
    simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, xvec_0, xvec_1, xvec_2, xvec_3, xvec_4, xvec_5,
      vvec_0, vvec_1, vvec_2, vvec_3, vvec_4, vvec_5, zero_mul, zero_add]

lemma mem_span_singleton_iff_vec (α x : P3c F) :
    x ∈ Submodule.span F {α} ↔ ∃ c : F, x = c • α := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩

lemma smul_mem_Ialpha (α : P3c F) (c : F) : c • α ∈ Ialpha F α := by
  rw [mem_Ialpha_iff]
  refine ⟨c, c, c, ?_, ?_⟩
  · funext i
    fin_cases i <;>
      simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, xvec_0, xvec_1, xvec_2, xvec_3, xvec_4, xvec_5,
        Pi.smul_apply, smul_eq_mul]
  · simp only [Nrows, sub_self, mul_zero, add_zero, zero_add, neg_zero, and_self]

lemma span_le_Ialpha (α : P3c F) :
    Submodule.span F {α} ≤ Ialpha F α := by
  intro x hx
  rw [mem_span_singleton_iff_vec] at hx
  rcases hx with ⟨c, rfl⟩
  exact smul_mem_Ialpha α c

lemma Nrows_d1_zero_vvec {α : P3c F} {d0 : F}
    (hN : Nrows α d0 0) : vvec α d0 0 = 0 := by
  rcases hN with ⟨h0, h1, h2, h3, h4, h5⟩
  by_cases hd0 : d0 = 0
  · rw [hd0]
    funext i; fin_cases i <;>
      simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vvec_0, vvec_1, vvec_2, vvec_3, vvec_4, vvec_5, zero_mul]
  · have ha : α 0 = 0 := by
      have h := h0; rw [mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hd0
    have hf : α 5 = 0 := by
      have h := h1; rw [mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hd0
    funext i; fin_cases i <;>
      simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vvec_0, vvec_1, vvec_2, vvec_3, vvec_4, vvec_5,
        ha, hf, mul_zero] <;> ring

lemma Nrows_d0_zero_vvec {α : P3c F} {d1 : F} (hd1 : d1 ≠ 0)
    (hN : Nrows α 0 d1) : vvec α 0 d1 = 0 := by
  rcases hN with ⟨h0, h1, h2, h3, h4, h5⟩
  have hb : α 1 = 0 := by
    have h := h0; rw [mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hd1
  have hd : α 3 = 0 := by
    have h := h1; rw [mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hd1
  funext i; fin_cases i <;>
    simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vvec_0, vvec_1, vvec_2, vvec_3, vvec_4, vvec_5,
      hb, hd, zero_mul] <;> ring

lemma Nrows_d0_eq_d1_vvec {α : P3c F} {d1 : F} (hd1 : d1 ≠ 0)
    (hN : Nrows α d1 d1) : vvec α d1 d1 = d1 • α := by
  rcases hN with ⟨h0, h1, h2, h3, h4, h5⟩
  have hc : α 2 = 0 := by
    have h : (-(α 2 + α 3) + α 3) * d1 = 0 := by
      calc (-(α 2 + α 3) + α 3) * d1 = -(α 2 + α 3) * d1 + α 3 * d1 := by ring
        _ = 0 := h2
    have h' : -(α 2 + α 3) + α 3 = 0 := (mul_eq_zero.mp h).resolve_right hd1
    linear_combination -h'
  have he : α 4 = 0 := by
    have h : (-(α 1 + α 4) + α 1) * d1 = 0 := by
      calc (-(α 1 + α 4) + α 1) * d1 = -(α 1 + α 4) * d1 + α 1 * d1 := by ring
        _ = 0 := h3
    have h' : -(α 1 + α 4) + α 1 = 0 := (mul_eq_zero.mp h).resolve_right hd1
    linear_combination -h'
  funext i; fin_cases i <;>
    simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vvec_0, vvec_1, vvec_2, vvec_3, vvec_4, vvec_5,
      Pi.smul_apply, smul_eq_mul, hc, he, mul_zero]

/-- The exceptional line `q ↦ (-q, 1, q-1, 1, q-1, -q)` of `lem:intersection`. -/
def excVec (q : F) : P3c F :=
  vec6 (-q) 1 (q - 1) 1 (q - 1) (-q)

@[simp] lemma excVec_0 (q : F) : excVec q 0 = -q := rfl
@[simp] lemma excVec_1 (q : F) : excVec q 1 = 1 := rfl
@[simp] lemma excVec_2 (q : F) : excVec q 2 = q - 1 := rfl
@[simp] lemma excVec_3 (q : F) : excVec q 3 = 1 := rfl
@[simp] lemma excVec_4 (q : F) : excVec q 4 = q - 1 := rfl
@[simp] lemma excVec_5 (q : F) : excVec q 5 = -q := rfl

lemma excVec_eq_bang (q : F) :
    excVec q = ![-q, 1, q - 1, 1, q - 1, -q] := by
  funext i
  fin_cases i <;> rfl

/-- Solving the first four `Nrows` equations when `d₁ ≠ 0`. -/
lemma Nrows_of_d1_ne_zero {α : P3c F} {d0 d1 r : F} (hd1 : d1 ≠ 0)
    (hr : d0 = r * d1) (hN : Nrows α d0 d1) :
    α 1 = -r * α 0 ∧ α 3 = -r * α 5 ∧
      α 2 = (r - 1) * α 0 ∧ α 4 = (r - 1) * α 5 := by
  rcases hN with ⟨h0, h1, h2, h3, h4, h5⟩
  have h0' : α 0 * (r * d1) + α 1 * d1 = 0 := by
    rw [← hr]; exact h0
  have h1' : α 5 * (r * d1) + α 3 * d1 = 0 := by
    rw [← hr]; exact h1
  have h4' : α 0 * (r * d1) - (α 0 + α 2) * d1 = 0 := by
    rw [← hr]; exact h4
  have h5' : α 5 * (r * d1) - (α 4 + α 5) * d1 = 0 := by
    rw [← hr]; exact h5
  have e0 : α 0 * r + α 1 = 0 := by
    have h : (α 0 * r + α 1) * d1 = 0 := by
      rw [← h0']; ring
    exact (mul_eq_zero.mp h).resolve_right hd1
  have e1 : α 5 * r + α 3 = 0 := by
    have h : (α 5 * r + α 3) * d1 = 0 := by
      rw [← h1']; ring
    exact (mul_eq_zero.mp h).resolve_right hd1
  have e4 : α 0 * r - (α 0 + α 2) = 0 := by
    have h : (α 0 * r - (α 0 + α 2)) * d1 = 0 := by
      rw [← h4']; ring
    exact (mul_eq_zero.mp h).resolve_right hd1
  have e5 : α 5 * r - (α 4 + α 5) = 0 := by
    have h : (α 5 * r - (α 4 + α 5)) * d1 = 0 := by
      rw [← h5']; ring
    exact (mul_eq_zero.mp h).resolve_right hd1
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination e0
  · linear_combination e1
  · have h2' : α 2 = α 0 * r - α 0 := by linear_combination -e4
    calc α 2 = α 0 * r - α 0 := h2'
      _ = (r - 1) * α 0 := by ring
  · have h4'' : α 4 = α 5 * r - α 5 := by linear_combination -e5
    calc α 4 = α 5 * r - α 5 := h4''
      _ = (r - 1) * α 5 := by ring

/-- For `d₁ ≠ 0` and `r = d₀/d₁ ∉ {0,1}` the `Nrows` equations force the
generic scaling relation `α = α₀ • (1,-r,r-1,-r,r-1,1)`. -/
lemma Nrows_generic {α : P3c F} {d0 d1 r : F} (hd1 : d1 ≠ 0)
    (hr : d0 = r * d1) (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hN : Nrows α d0 d1) :
    α = α 0 • vec6 (1 : F) (-r) (r - 1) (-r) (r - 1) 1 := by
  obtain ⟨hα1, hα3, hα2, hα4⟩ := Nrows_of_d1_ne_zero hd1 hr hN
  rcases hN with ⟨h0, h1, h2, h3, h4, h5⟩
  have h2' : -(α 2 + α 3) * r + α 3 = 0 := by
    have h2'' : -(α 2 + α 3) * (r * d1) + α 3 * d1 = 0 := by
      rw [← hr]; exact h2
    have h : (-(α 2 + α 3) * r + α 3) * d1 = 0 := by
      rw [← h2'']; ring
    exact (mul_eq_zero.mp h).resolve_right hd1
  have hkey : r * (r - 1) * (α 5 - α 0) = 0 := by
    rw [hα2, hα3] at h2'
    linear_combination h2'
  have hne : r * (r - 1) ≠ 0 := mul_ne_zero hr0 (sub_ne_zero.mpr hr1)
  have hdiff : α 5 - α 0 = 0 := (mul_eq_zero.mp hkey).resolve_left hne
  have hα5 : α 5 = α 0 := sub_eq_zero.mp hdiff
  funext i
  fin_cases i <;>
    simp only [Fin.reduceFinMk, Fin.reduceEq, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4,
      vec6_5, Pi.smul_apply, smul_eq_mul]
  · ring
  · rw [hα1]; ring
  · rw [hα2]; ring
  · rw [hα3, hα5]; ring
  · rw [hα4, hα5]; ring
  · rw [hα5]; ring

/-- The generic relation is exactly the paper's exceptional line. -/
lemma Nrows_generic_exceptional {α : P3c F} {d0 d1 r : F} (hα : α ≠ 0)
    (hd1 : d1 ≠ 0) (hr : d0 = r * d1) (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hN : Nrows α d0 d1) :
    ∃ b q : F, b ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧ α = b • excVec q := by
  have hform := Nrows_generic hd1 hr hr0 hr1 hN
  have hf : α 0 ≠ 0 := by
    intro h0
    apply hα
    rw [hform, h0]
    simp only [zero_smul]
  refine ⟨-(α 0 * r), r⁻¹, ?_, inv_ne_zero hr0, ?_, ?_⟩
  · exact neg_ne_zero.mpr (mul_ne_zero hf hr0)
  · intro hq
    have hq' : r⁻¹ * r = 1 * r := congrArg (fun x => x * r) hq
    rw [inv_mul_cancel₀ hr0, one_mul] at hq'
    exact hr1 hq'.symm
  · rw [hform]
    funext i
    fin_cases i <;>
      simp only [Fin.reduceFinMk, Fin.reduceEq, excVec_0, excVec_1, excVec_2, excVec_3,
        excVec_4, excVec_5, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
        Pi.smul_apply, smul_eq_mul] <;>
      field_simp [hr0] <;> ring

lemma exceptional_Cplus (b q : F) : Cplus (b • excVec q) = 0 := by
  simp only [Cplus, Pi.smul_apply, smul_eq_mul, excVec_0, excVec_3, excVec_4]
  ring

lemma exceptional_Cminus (b q : F) : Cminus (b • excVec q) = 0 := by
  simp only [Cminus, Pi.smul_apply, smul_eq_mul, excVec_1, excVec_2, excVec_5]
  ring

lemma sum3_eq_Cplus_add_Cminus (α : P3c F) :
    sum3 α = Cplus α + Cminus α := by
  simp only [sum3, Cplus, Cminus, Fin.sum_univ_six]
  ring

lemma exceptional_sum3 (b q : F) : sum3 (b • excVec q) = 0 := by
  rw [sum3_eq_Cplus_add_Cminus, exceptional_Cplus, exceptional_Cminus, add_zero]

lemma exceptional_Nrows (b q : F) (hq0 : q ≠ 0) :
    Nrows (b • excVec q) q⁻¹ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Pi.smul_apply, smul_eq_mul, excVec_0, excVec_1, excVec_2,
      excVec_3, excVec_4, excVec_5, one_mul, mul_one] <;>
    field_simp [hq0] <;> ring

lemma exceptional_vvec_not_mem_span {b q : F} (hb : b ≠ 0) (_hq0 : q ≠ 0)
    (hq1 : q ≠ 1) :
    vvec (b • excVec q) q⁻¹ 1 ∉ Submodule.span F {b • excVec q} := by
  intro hmem
  rw [mem_span_singleton_iff_vec] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hcoord2 : c * (b * (q - 1)) = 0 := by
    have h2 := congrFun hc 2
    simp only [Pi.smul_apply, smul_eq_mul, vvec_2, excVec_2] at h2
    exact h2.symm
  have hbq : b * (q - 1) ≠ 0 := mul_ne_zero hb (sub_ne_zero.mpr hq1)
  have hc0 : c = 0 := (mul_eq_zero.mp hcoord2).resolve_right hbq
  have h1 := congrFun hc 1
  simp only [Pi.smul_apply, smul_eq_mul, vvec_1, excVec_1] at h1
  rw [hc0, zero_mul] at h1
  have hb0 : b = 0 := by
    simpa only [one_mul, mul_one] using h1
  exact hb hb0

lemma Ialpha_le_span_of_vvec {α : P3c F}
    (hv : ∀ d0 d1 : F, Nrows α d0 d1 → vvec α d0 d1 ∈ Submodule.span F {α}) :
    Ialpha F α ≤ Submodule.span F {α} := by
  intro x hx
  rw [mem_Ialpha_iff] at hx
  obtain ⟨c0, c1, c2, rfl, hN⟩ := hx
  rw [xvec_eq_smul_add_vvec]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ c0 (Submodule.subset_span (Set.mem_singleton α)))
    (hv _ _ hN)

lemma Ialpha_eq_span_iff (α : P3c F) :
    Ialpha F α = Submodule.span F {α} ↔
      ∀ d0 d1 : F, Nrows α d0 d1 → vvec α d0 d1 ∈ Submodule.span F {α} := by
  constructor
  · intro h d0 d1 hN
    have hmem : vvec α d0 d1 ∈ Ialpha F α := by
      rw [mem_Ialpha_iff]
      refine ⟨0, d0, d1, ?_, ?_⟩
      · exact (xvec_zero_smul_eq_vvec α d0 d1).symm
      · simpa only [sub_zero] using hN
    rw [h] at hmem
    exact hmem
  · intro hv
    exact le_antisymm (Ialpha_le_span_of_vvec hv) (span_le_Ialpha α)

lemma vvec_mem_span_of_Nrows_or_exceptional {α : P3c F} (hα : α ≠ 0)
    (hno : ¬ ∃ b q : F, b ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧ α = b • excVec q)
    (d0 d1 : F) (hN : Nrows α d0 d1) :
    vvec α d0 d1 ∈ Submodule.span F {α} := by
  by_cases hd1 : d1 = 0
  · subst hd1
    rw [Nrows_d1_zero_vvec hN]
    exact Submodule.zero_mem _
  · let r : F := d0 / d1
    have hr : d0 = r * d1 := by
      dsimp only [r]
      exact (div_mul_cancel₀ d0 hd1).symm
    by_cases hr0 : r = 0
    · have hd0 : d0 = 0 := by
        rw [hr, hr0]
        simp only [zero_mul]
      have hN0 : Nrows α 0 d1 := by rwa [hd0] at hN
      rw [hd0, Nrows_d0_zero_vvec hd1 hN0]
      exact Submodule.zero_mem _
    · by_cases hr1 : r = 1
      · have hd0 : d0 = d1 := by
          rw [hr, hr1]
          simp only [one_mul]
        have hN1 : Nrows α d1 d1 := by rwa [hd0] at hN
        rw [hd0, Nrows_d0_eq_d1_vvec hd1 hN1]
        exact Submodule.smul_mem _ d1
          (Submodule.subset_span (Set.mem_singleton α))
      · exact absurd (Nrows_generic_exceptional hα hd1 hr hr0 hr1 hN) hno

lemma Ialpha_eq_span_of_not_exceptional {α : P3c F} (hα : α ≠ 0)
    (hno : ¬ ∃ b q : F, b ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧ α = b • excVec q) :
    Ialpha F α = Submodule.span F {α} := by
  rw [Ialpha_eq_span_iff]
  intro d0 d1 hN
  exact vvec_mem_span_of_Nrows_or_exceptional hα hno d0 d1 hN

lemma Ialpha_ne_span_iff_exceptional {α : P3c F} (hα : α ≠ 0) :
    Ialpha F α ≠ Submodule.span F {α} ↔
      ∃ b q : F, b ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧ α = b • excVec q := by
  constructor
  · intro hne
    by_contra hno
    exact hne (Ialpha_eq_span_of_not_exceptional hα hno)
  · rintro ⟨b, q, hb, hq0, hq1, rfl⟩
    intro heq
    have hmem := (Ialpha_eq_span_iff (b • excVec q)).mp heq q⁻¹ 1
      (exceptional_Nrows b q hq0)
    exact exceptional_vvec_not_mem_span hb hq0 hq1 hmem

/-- On the exceptional line, `I(α)` is spanned by `α` and one vector `v` with
`v₂ = 0 ≠ α₂`; hence its dimension is two. -/
lemma exceptional_finrank {b q : F} (hb : b ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    finrank F (Ialpha F (b • excVec q)) = 2 := by
  let v : P3c F := vvec (b • excVec q) q⁻¹ 1
  have hline : ∀ d0 d1 : F, Nrows (b • excVec q) d0 d1 → d0 = q⁻¹ * d1 := by
    intro d0 d1 hN'
    have h0 := hN'.1
    have h0' : b * (-q * d0 + d1) = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, excVec_0, excVec_1] at h0
      linear_combination h0
    have hd1 : d1 = q * d0 := by
      have hlin : -q * d0 + d1 = 0 := (mul_eq_zero.mp h0').resolve_left hb
      linear_combination hlin
    calc d0 = (q⁻¹ * q) * d0 := by rw [inv_mul_cancel₀ hq0, one_mul]
      _ = q⁻¹ * (q * d0) := by ring
      _ = q⁻¹ * d1 := by rw [← hd1]
  have hmemα : (b • excVec q) ∈ Ialpha F (b • excVec q) := by
    have h := smul_mem_Ialpha (b • excVec q) (1 : F)
    simpa only [one_smul] using h
  have hmemv : v ∈ Ialpha F (b • excVec q) := by
    rw [mem_Ialpha_iff]
    refine ⟨0, q⁻¹, 1, ?_, ?_⟩
    · dsimp only [v]
      exact (xvec_zero_smul_eq_vvec (b • excVec q) q⁻¹ 1).symm
    · have hN := exceptional_Nrows b q hq0
      simpa only [sub_zero] using hN
  have hI : Ialpha F (b • excVec q) = Submodule.span F {b • excVec q, v} := by
    apply le_antisymm
    · intro x hx
      rw [mem_Ialpha_iff] at hx
      obtain ⟨c0, c1, c2, rfl, hNx⟩ := hx
      rw [xvec_eq_smul_add_vvec]
      have hd0 : c1 - c0 = q⁻¹ * (c2 - c0) := hline (c1 - c0) (c2 - c0) hNx
      have hv_eq : vvec (b • excVec q) (c1 - c0) (c2 - c0) = (c2 - c0) • v := by
        rw [hd0]
        dsimp only [v]
        funext i
        fin_cases i <;>
          simp only [Fin.reduceFinMk, Fin.reduceEq, vvec_0, vvec_1, vvec_2, vvec_3, vvec_4,
            vvec_5, Pi.smul_apply, smul_eq_mul] <;> ring
      rw [hv_eq]
      have hαspan : (b • excVec q) ∈
          Submodule.span F ({b • excVec q, v} : Set (P3c F)) :=
        Submodule.subset_span (by
          rw [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact Or.inl rfl)
      have hvspan : v ∈ Submodule.span F ({b • excVec q, v} : Set (P3c F)) :=
        Submodule.subset_span (by
          rw [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact Or.inr rfl)
      exact Submodule.add_mem _
        (Submodule.smul_mem _ c0 hαspan)
        (Submodule.smul_mem _ (c2 - c0) hvspan)
    · apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hmemα
      · exact hmemv
  rw [hI]
  let x1 : P3c F := b • excVec q
  have hx2 : x1 2 = b * (q - 1) := by
    dsimp only [x1]
    simp only [Pi.smul_apply, smul_eq_mul, excVec_2]
  have hx1 : x1 1 = b := by
    dsimp only [x1]
    simp only [Pi.smul_apply, smul_eq_mul, excVec_1, mul_one]
  have hv2 : v 2 = 0 := by
    dsimp only [v]
    exact vvec_2 _ _ _
  have hv1 : v 1 = b := by
    dsimp only [v]
    simp only [vvec_1, Pi.smul_apply, smul_eq_mul, excVec_1, mul_one,
      one_mul]
  have hli : LinearIndependent F ![x1, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum := hg
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    have hc2 := congrArg (fun z : P3c F => z 2) hsum
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hx2, hv2, mul_zero, add_zero] at hc2
    have hbq : b * (q - 1) ≠ 0 := mul_ne_zero hb (sub_ne_zero.mpr hq1)
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hc2).resolve_right hbq
    have hc1 := congrArg (fun z : P3c F => z 1) hsum
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hx1, hv1] at hc1
    rw [hg0, zero_mul, zero_add] at hc1
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hc1).resolve_right hb
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hrange : (Submodule.span F ({x1, v} : Set (P3c F))) =
      Submodule.span F (Set.range ![x1, v]) := by
    congr 1
    ext z
    constructor
    · intro hz
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, by simp only [Matrix.cons_val_zero]⟩
      · exact ⟨1, by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · rw [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact Or.inl rfl
      · rw [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact Or.inr rfl
  rw [hrange]
  rw [finrank_span_eq_card hli]
  rw [Fintype.card_fin]

/-- `lem:intersection`. -/
theorem paper_lem_intersection : Statement_intersection := by
  intro F _ α hα
  refine ⟨?_, ?_, ?_⟩
  · intro hsum
    by_contra hne
    obtain ⟨b, q, hb, hq0, hq1, rfl⟩ :=
      (Ialpha_ne_span_iff_exceptional hα).mp hne
    exact hsum (exceptional_sum3 b q)
  · intro hsum hCplus
    by_contra hne
    obtain ⟨b, q, hb, hq0, hq1, rfl⟩ :=
      (Ialpha_ne_span_iff_exceptional hα).mp hne
    exact hCplus (exceptional_Cplus b q)
  · intro hsum hCplus hCminus
    have hiff := Ialpha_ne_span_iff_exceptional (F := F) hα
    simp only [excVec_eq_bang] at hiff
    refine ⟨hiff, ?_⟩
    rintro ⟨b, q, hb, hq0, hq1, rfl⟩
    have h := exceptional_finrank (F := F) hb hq0 hq1
    rw [excVec_eq_bang q] at h
    exact h

end Zpd.FzpdM2
