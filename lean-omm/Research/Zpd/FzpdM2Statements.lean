import Research.Zpd.Foundation
import Research.Zpd.MultilinearNullstellensatz
import Research.Zpd.MultilinearNullstellensatzM2Deg4

/-!
# Low-Degree f-Zero-Product-Determined Forms on M₂(F)

Definitions and statements formalising the paper
"Low-Degree f-Zero-Product-Determined Forms on M_2(F)".

This module contains:
* the general coefficient-vector definitions for `P_m(F)`, evaluation,
  `E_f`, `U_f`, `r_f` and `IsFZPDGen`;
* the general rank criterion (`lem:rank-criterion`) and the degree-three
  image rank lemmas;
* faithful statement declarations for every numbered item of the paper.
-/

open scoped BigOperators
open Matrix
open LinearMap
open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2

/-- `M₂(F)` as `Matrix (Fin 2) (Fin 2) F`. -/
abbrev M2 (F : Type*) [Field F] := Matrix (Fin 2) (Fin 2) F

/-! ## General multilinear words and evaluation -/

section General

variable {F : Type*} [Field F]
variable {m : ℕ}

/-- The `σ`-th word map `(x_i) ↦ x_{σ 0} ⋯ x_{σ (m-1)}` as a multilinear map. -/
noncomputable def wordMap (σ : Equiv.Perm (Fin m)) :
    MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F) :=
  MultilinearMap.domDomCongr σ (MultilinearMap.mkPiAlgebraFin F m (M2 F))

@[simp] lemma wordMap_apply (σ : Equiv.Perm (Fin m)) (x : Fin m → M2 F) :
    wordMap (F := F) σ x = (List.ofFn fun i : Fin m => x (σ i)).prod := by
  simp [wordMap]

/-- Evaluation of a coefficient vector `f : Perm (Fin m) → F` as a multilinear map. -/
noncomputable def evalMap (f : Equiv.Perm (Fin m) → F) :
    MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F) :=
  ∑ σ : Equiv.Perm (Fin m), f σ • wordMap (F := F) σ

@[simp] lemma evalMap_apply (f : Equiv.Perm (Fin m) → F) (x : Fin m → M2 F) :
    evalMap f x = ∑ σ : Equiv.Perm (Fin m),
      f σ • (List.ofFn fun i : Fin m => x (σ i)).prod := by
  simp [evalMap]

/-- The space `P_m(F)` of multilinear forms in the paper's sense, as a
multilinear map applied to `M₂(F)^m`. -/
abbrev IsFZPDGen (f : Equiv.Perm (Fin m) → F) : Prop :=
  Zpd.IsFZPD (K := F) (A := M2 F) m (evalMap f)

/-- The vector space of `m`-linear functionals `M₂(F)^m → F`. -/
abbrev WGen (F : Type*) [Field F] (m : ℕ) :=
  MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) F

/-- Evaluation at a tuple as a linear functional on `WGen`. -/
noncomputable def evAt (x : Fin m → M2 F) : Module.Dual F (WGen F m) where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evAt_apply (x : Fin m → M2 F) (φ : WGen F m) : evAt x φ = φ x := rfl

/-- `E_f = span { a_1 ⊗ ⋯ ⊗ a_m : f(a_1, …, a_m) = 0 }`, realised as a
subspace of the dual of the space of multilinear forms via the evaluation map. -/
noncomputable def Ef (f : Equiv.Perm (Fin m) → F) :
    Submodule F (Module.Dual F (WGen F m)) :=
  Submodule.span F (Set.range fun x : {x : Fin m → M2 F // evalMap f x = 0} => evAt x)

/-- `U_f = { τ ∘ f : τ ∈ A^* }` as a subspace of `WGen`. -/
noncomputable def Uf (f : Equiv.Perm (Fin m) → F) : Submodule F (WGen F m) :=
  Submodule.span F (Set.range fun τ : M2 F →ₗ[F] F => τ.compMultilinearMap (evalMap f))

/-- The linear map `τ ↦ τ ∘ f`. -/
noncomputable def ufMap (f : Equiv.Perm (Fin m) → F) :
    (M2 F →ₗ[F] F) →ₗ[F] WGen F m where
  toFun τ := τ.compMultilinearMap (evalMap f)
  map_add' τ₁ τ₂ := by
    ext x
    simp
  map_smul' c τ := by
    ext x
    simp

lemma ufMap_apply (f : Equiv.Perm (Fin m) → F) (τ : M2 F →ₗ[F] F)
    (x : Fin m → M2 F) :
    ufMap f τ x = τ (evalMap f x) := rfl

lemma Uf_eq_range (f : Equiv.Perm (Fin m) → F) :
    Uf f = LinearMap.range (ufMap f) := by
  apply le_antisymm
  · rw [Uf, Submodule.span_le]
    rintro _ ⟨τ, rfl⟩
    exact ⟨τ, rfl⟩
  · rintro _ ⟨τ, rfl⟩
    exact Submodule.subset_span ⟨τ, rfl⟩

lemma mem_dualCoannihilator_Ef_iff (f : Equiv.Perm (Fin m) → F) (φ : WGen F m) :
    φ ∈ (Ef f).dualCoannihilator ↔ ∀ x, evalMap f x = 0 → φ x = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h x hx
    have hmem : evAt x ∈ Ef f :=
      Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    exact h (evAt x) hmem
  · intro h ψ hψ
    -- `ψ` lies in the span of evaluation maps at zeros
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      exact h x hx
    · simp
    · intro a b _ _ ha hb
      simp [ha, hb]
    · intro c a _ ha
      simp [ha]

/-- The rank criterion `lem:rank-criterion`: `f` is `f`-zpd on `M₂(F)` if and
only if `E_f = U_f^⊥`. -/
theorem isFZPDGen_iff_Ef_eq_dualAnnihilator (f : Equiv.Perm (Fin m) → F) :
    IsFZPDGen f ↔ Ef f = (Uf f).dualAnnihilator := by
  have hcoann : IsFZPDGen f ↔ (Ef f).dualCoannihilator = Uf f := by
    constructor
    · intro h
      apply le_antisymm
      · intro φ hφ
        have hzero : ∀ x, evalMap f x = 0 → φ x = 0 :=
          (mem_dualCoannihilator_Ef_iff f φ).mp hφ
        obtain ⟨τ, hτ⟩ := h φ hzero
        have hφ' : φ = τ.compMultilinearMap (evalMap f) := by
          apply MultilinearMap.ext
          intro x
          exact hτ x
        rw [hφ']
        exact Submodule.subset_span ⟨τ, rfl⟩
      · rw [Uf, Submodule.span_le]
        rintro _ ⟨τ, rfl⟩
        exact (mem_dualCoannihilator_Ef_iff f _).mpr
          (fun x hx => by simp [hx])
    · intro h φ hzero
      have hmem : φ ∈ (Ef f).dualCoannihilator :=
        (mem_dualCoannihilator_Ef_iff f φ).mpr hzero
      rw [h] at hmem
      rw [Uf_eq_range] at hmem
      obtain ⟨τ, rfl⟩ := hmem
      exact ⟨τ, fun x => rfl⟩
  constructor
  · intro h
    have h := (hcoann.mp h)
    rw [← h]
    exact (Subspace.dualCoannihilator_dualAnnihilator_eq (W := Ef f)).symm
  · intro h
    apply hcoann.mpr
    rw [h]
    exact Subspace.dualAnnihilator_dualCoannihilator_eq

lemma finrank_M2 (F : Type*) [Field F] : finrank F (M2 F) = 4 := by
  rw [Module.finrank_matrix]
  simp

lemma finrank_WGen (m : ℕ) : finrank F (WGen F m) = 4 ^ m := by
  induction m with
  | zero =>
      have e : WGen F 0 ≃ₗ[F] F :=
        (MultilinearMap.constLinearEquivOfIsEmpty
          (S := F) (M₁ := fun _ : Fin 0 => M2 F) (N₂ := F) (σ₁₂ := RingHom.id F)).symm
      rw [LinearEquiv.finrank_eq e]
      simp [Module.finrank_self]
  | succ n ih =>
      let e := multilinearCurryLeftEquiv (σ := RingHom.id F)
        (M := fun _ : Fin (n+1) => M2 F) (M₂ := F)
      have h := LinearEquiv.finrank_eq e
      -- e : WGen F (n+1) ≃ₗ (M2 F →ₗ[F] WGen F n)
      rw [h, Module.finrank_linearMap, finrank_M2, ih]
      ring

/-- The image rank `r_f = dim span im f`. -/
noncomputable def rf (f : Equiv.Perm (Fin m) → F) : ℕ :=
  finrank F (Submodule.span F (Set.range (evalMap f)))

lemma rf_eq_finrank_Uf (f : Equiv.Perm (Fin m) → F) :
    rf f = finrank F (Uf f) := by
  have hker : LinearMap.ker (ufMap f) =
      (Submodule.span F (Set.range (evalMap f))).dualAnnihilator := by
    ext τ
    constructor
    · intro hτ
      rw [LinearMap.mem_ker] at hτ
      rw [Submodule.mem_dualAnnihilator]
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨x, rfl⟩
        have h0 : (ufMap f τ) x = 0 := by rw [hτ]; rfl
        simpa only [ufMap_apply] using h0
      · simp
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro c a _ ha
        simp [ha]
    · intro hτ
      rw [LinearMap.mem_ker]
      apply MultilinearMap.ext
      intro x
      have hx : evalMap f x ∈ Submodule.span F (Set.range (evalMap f)) :=
        Submodule.subset_span ⟨x, rfl⟩
      exact (Submodule.mem_dualAnnihilator τ).mp hτ _ hx
  have hsum := LinearMap.finrank_range_add_finrank_ker (ufMap f)
  rw [hker] at hsum
  have hspan := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (Submodule.span F (Set.range (evalMap f)))
  have hdual : finrank F (M2 F →ₗ[F] F) = finrank F (M2 F) :=
    Subspace.dual_finrank_eq (K := F) (V := M2 F)
  have hM := finrank_M2 F
  have hsum' : finrank F (LinearMap.range (ufMap f)) +
      finrank F ((Submodule.span F (Set.range (evalMap f))).dualAnnihilator) = 4 := by
    rw [hsum, hdual, hM]
  have hspan' : finrank F (Submodule.span F (Set.range (evalMap f))) +
      finrank F ((Submodule.span F (Set.range (evalMap f))).dualAnnihilator) = 4 := by
    rw [hspan, hM]
  have hrange : finrank F (LinearMap.range (ufMap f)) =
      finrank F (Submodule.span F (Set.range (evalMap f))) :=
    Nat.add_right_cancel (hsum'.trans hspan'.symm)
  rw [rf, Uf_eq_range]
  exact hrange.symm

lemma Ef_le_dualAnnihilator_Uf (f : Equiv.Perm (Fin m) → F) :
    Ef f ≤ (Uf f).dualAnnihilator := by
  rw [Ef, Submodule.span_le]
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  change evAt x ∈ (Uf f).dualAnnihilator
  refine (Submodule.mem_dualAnnihilator (evAt x)).mpr ?_
  intro φ hφ
  change φ x = 0
  rw [Uf] at hφ
  exact (by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨τ, rfl⟩; simp [hx]
    · simp
    · intro a b _ _ ha hb; simp [ha, hb]
    · intro c a _ ha; simp [ha])

/-- The rank criterion in dimension form: `f` is `f`-zpd iff
`dim E_f = 4^m - r_f`. -/
theorem isFZPDGen_iff_finrank_Ef (f : Equiv.Perm (Fin m) → F) :
    IsFZPDGen f ↔ finrank F (Ef f) = 4 ^ m - rf f := by
  rw [isFZPDGen_iff_Ef_eq_dualAnnihilator]
  constructor
  · intro h
    rw [h, rf_eq_finrank_Uf]
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (Uf f)
    have hdual := Subspace.dual_finrank_eq (K := F) (V := WGen F m)
    have hW := finrank_WGen (F := F) (m := m)
    omega
  · intro h
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (Uf f)
    have hdual := Subspace.dual_finrank_eq (K := F) (V := WGen F m)
    have hW := finrank_WGen (F := F) (m := m)
    have hrf := rf_eq_finrank_Uf f
    have hdim : finrank F ((Uf f).dualAnnihilator) = finrank F (Ef f) := by omega
    exact Submodule.eq_of_le_of_finrank_eq (Ef_le_dualAnnihilator_Uf f) hdim.symm

end General

/-! ## Paper-specific coefficient vectors and elementary invariants -/

section PaperDefs

/-- The coefficient vector space `P_3(F) = F^6` in the paper's lexicographic
word order `123,132,213,231,312,321`. -/
abbrev P3c (F : Type*) [Field F] := Fin 6 → F

/-- `P_4(F) = F^24` in lexicographic order of `S_4` (existing `M2Deg4.P4`). -/
abbrev P4c (F : Type*) [Field F] := Zpd.M2Deg4.P4 F

/-- Map from the existing permutation enumeration `w` to the paper's
lexicographic order. -/
def lexPos3 : Fin 6 → Fin 6 := ![0, 1, 4, 5, 3, 2]

/-- Convert a paper coefficient vector (lexicographic) into a function on
`Equiv.Perm (Fin 3)`. -/
noncomputable def coeffP3 {F : Type*} [Field F] (α : P3c F) :
    Equiv.Perm (Fin 3) → F :=
  fun σ => α (lexPos3 (Zpd.w.symm σ))

/-- Degree-three evaluation in the paper's coefficient convention. -/
noncomputable def eval3 {F : Type*} [Field F] (α : P3c F) (x : Fin 3 → M2 F) : M2 F :=
  Zpd.evalP3 (coeffP3 α) x

lemma eval3_eq_sum {F : Type*} [Field F] (α : P3c F) (x : Fin 3 → M2 F) :
    eval3 α x = ∑ i : Fin 6, α (lexPos3 i) • Zpd.wordEval F (Zpd.w i) x := by
  rw [eval3, Zpd.evalP3,
    ← Equiv.sum_comp Zpd.w (fun σ => coeffP3 α σ • Zpd.wordEval F σ x)]
  simp [coeffP3]

/-- Degree-four evaluation in the paper's convention (existing `evalP4`). -/
abbrev eval4 {F : Type*} [Field F] (α : P4c F) (x : Fin 4 → M2 F) : M2 F :=
  Zpd.M2Deg4.evalP4 α x

@[simp] lemma eval4_eq_evalP4 {F : Type*} [Field F] (α : P4c F) (x : Fin 4 → M2 F) :
    eval4 α x = Zpd.M2Deg4.evalP4 α x := rfl

/-- `f` is `f`-zpd on `M₂(F)` (degree three coefficient convention). -/
abbrev IsFZPD3 {F : Type*} [Field F] (α : P3c F) : Prop := IsFZPDGen (coeffP3 α)

/-- `f` is `f`-zpd on `M₂(F)` in degree four. -/
def IsFZPD4 {F : Type*} [Field F] (α : P4c F) : Prop :=
  ∀ φ : MultilinearMap (RingHom.id F) (fun _ : Fin 4 => M2 F) F,
    (∀ x : Fin 4 → M2 F, eval4 α x = 0 → φ x = 0) →
    ∃ τ : M2 F →ₗ[F] F, ∀ x : Fin 4 → M2 F, φ x = τ (eval4 α x)

/-- `r_f` in degree three. -/
noncomputable def rf3 {F : Type*} [Field F] (α : P3c F) : ℕ := rf (coeffP3 α)

/-- The coefficient sum `S = ∑_σ α_σ` in degree three. -/
def sum3 {F : Type*} [Field F] (α : P3c F) : F := ∑ i : Fin 6, α i

/-- The cyclic coefficient sums `C_+` and `C_-` in degree three. -/
def Cplus {F : Type*} [Field F] (α : P3c F) : F := α 0 + α 3 + α 4
def Cminus {F : Type*} [Field F] (α : P3c F) : F := α 1 + α 2 + α 5

/-- The trace-zero plane `T`: `α = (A,B,C,D,-A-D,-B-C)`. -/
def traceZeroAlpha {F : Type*} [Field F] (A B C D : F) : P3c F :=
  ![A, B, C, D, -A - D, -B - C]

def MemT {F : Type*} [Field F] (α : P3c F) : Prop :=
  ∃ A B C D : F, α = traceZeroAlpha A B C D

/-- The characteristic-two family `α(t) = (1,t,1+t,t,1+t,1)`. -/
def char2Alpha {F : Type*} [Field F] (t : F) : P3c F :=
  ![1, t, 1 + t, t, 1 + t, 1]

/-- The Lie plane coefficient vector `α(a,b) = (a,b,a+b,b,a+b,a)`. -/
def lieAlpha {F : Type*} [Field F] (a b : F) : P3c F :=
  ![a, b, a + b, b, a + b, a]

def MemLiePlane {F : Type*} [Field F] (α : P3c F) : Prop :=
  ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ α = lieAlpha a b

/-- The identity matrix `I = E_11 + E_22`. -/
abbrev I2 (F : Type*) [Field F] : M2 F := 1

/-- `F` has more than two elements (in the form used for characteristic two). -/
def MoreThanTwo {F : Type*} [Field F] : Prop := ∃ t : F, t ≠ 0 ∧ t ≠ 1

/-- The coefficient sum in degree four. -/
def sum4 {F : Type*} [Field F] (α : P4c F) : F := ∑ j : Fin 24, α j

/-- `S_4` standard polynomial coefficients `s4`. -/
abbrev s4Coeff (F : Type*) [Field F] : P4c F := Zpd.M2Deg4.s4 F

/-- The even-permutation sum `s_4^+` over `A_4` in `P_4(F_2)` (coeff indices of
even permutations in lexicographic order). -/
def s4plusCoeff (F : Type*) [Field F] : P4c F :=
  ![1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1]

/-- The explicit `P_4(F_2)` form with coefficient vector from
Proposition `prop:core-not-enough`. -/
def coreNotEnoughCoeff (F : Type*) [Field F] : P4c F :=
  ![0,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,0,0,0,0,0]

/-- Double contraction `B_ij(x,y)` of a degree-four form: put `x` and `y` in
slots `i,j` and `I` in the other two slots. -/
noncomputable def doubleContraction4 {F : Type*} [Field F] (α : P4c F)
    (i j : Fin 4) (x y : M2 F) : M2 F :=
  eval4 α (fun k => if k = i then x else if k = j then y else I2 F)

/-- Single contraction of a degree-four form at slot `i`, as a ternary form
evaluated on `x : Fin 3 → M2 F` filling the other three slots. -/
noncomputable def singleContraction4 {F : Type*} [Field F] (α : P4c F)
    (i : Fin 4) (x : Fin 3 → M2 F) : M2 F :=
  eval4 α (fun k => if k = i then I2 F else
    x ⟨if k.val < i.val then k.val else k.val - 1, by
      have hk : k.val < 4 := k.isLt
      have hi : i.val < 4 := i.isLt
      split_ifs with h
      · omega
      · omega⟩)

end PaperDefs

/-! ## Equivalence relations for projective points and symmetry orbits -/

section CountingDefs

variable {F : Type*} [Field F]

/-- Scalar (projective) equivalence of coefficient vectors. -/
def projSetoid3 (F : Type*) [Field F] : Setoid (P3c F) where
  r α β := ∃ c : F, c ≠ 0 ∧ β = c • α
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro α; exact ⟨1, one_ne_zero, by simp⟩
    · rintro α β ⟨c, hc, rfl⟩
      refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
      simp [smul_smul, inv_mul_cancel₀ hc]
    · rintro α β γ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
      refine ⟨d * c, mul_ne_zero hd hc, ?_⟩
      simp [smul_smul]

/-- Variable relabelling on degree-three coefficient vectors. -/
noncomputable def relabel3 (π : Equiv.Perm (Fin 3)) (α : P3c F) : P3c F :=
  fun i => α (lexPos3 (Zpd.w.symm (Zpd.w i * π)))

/-- Word reversal on degree-three coefficient vectors. -/
noncomputable def rev3 (α : P3c F) : P3c F :=
  fun i => α (lexPos3 (Zpd.w.symm (Zpd.w i * Fin.revPerm)))

/-- One-step relation generating the `G_3 = S_3 × C_2` action together with
projective scaling. -/
def g3Step (F : Type*) [Field F] (α β : P3c F) : Prop :=
  (∃ c : F, c ≠ 0 ∧ β = c • α) ∨
  (∃ π : Equiv.Perm (Fin 3), β = relabel3 π α) ∨
  β = rev3 α

/-- `G_3`-orbit equivalence (with projective scaling). -/
def SameG3Orbit (α β : P3c F) : Prop :=
  Relation.EqvGen (g3Step F) α β

/-- The `G_3` orbit setoid. -/
def g3OrbitSetoid (F : Type*) [Field F] : Setoid (P3c F) :=
  Relation.EqvGen.setoid (g3Step F)

/-- Number of negative projective points of `P_3(F)`. -/
noncomputable def negProjCount3 (F : Type*) [Field F] : ℕ :=
  Nat.card { x : Quotient (projSetoid3 F) //
    ∃ α : P3c F, α ≠ 0 ∧ Quotient.mk (projSetoid3 F) α = x ∧ ¬ IsFZPD3 α }

/-- Number of negative projective points inside the Lie plane. -/
noncomputable def negLieProjCount (F : Type*) [Field F] : ℕ :=
  Nat.card { x : Quotient (projSetoid3 F) //
    ∃ α : P3c F, MemLiePlane α ∧ Quotient.mk (projSetoid3 F) α = x ∧ ¬ IsFZPD3 α }

/-- Number of projective `G_3`-orbits on `P_3(F) \ {0}`. -/
noncomputable def g3ProjOrbitCount (F : Type*) [Field F] : ℕ :=
  Nat.card { x : Quotient (g3OrbitSetoid F) //
    ∃ α : P3c F, α ≠ 0 ∧ Quotient.mk (g3OrbitSetoid F) α = x }

/-- The two exceptional `F_2` representatives of `thm:f2-deg3`. -/
def repA3 (F : Type*) [Field F] : P3c F := ![1, 1, 0, 0, 0, 0]
def repB3 (F : Type*) [Field F] : P3c F := ![0, 1, 1, 0, 1, 1]

end CountingDefs

/-! ## Faithful statements for degree-three results -/

section Deg3Statements

/-- `thm:char2-family`. -/
def Statement_char2_family : Prop :=
  ∀ (F : Type*) [Field F] [CharP F 2] (t : F), t ≠ 0 → t ≠ 1 →
    ¬ IsFZPD3 (char2Alpha t)

/-- `thm:lie-plane`. -/
def Statement_lie_plane : Prop :=
  ∀ (F : Type*) [Field F] [CharP F 2] (a b : F), (a ≠ 0 ∨ b ≠ 0) →
    (¬ IsFZPD3 (lieAlpha a b) ↔ a ≠ 0 ∧ b ≠ 0 ∧ a + b ≠ 0)

/-- `cor:lie-count`. -/
def Statement_lie_count : Prop :=
  ∀ (F : Type*) [Field F] [CharP F 2] [Fintype F],
    negLieProjCount F = Fintype.card F - 2

/-- `thm:f2-deg3`. -/
def Statement_f2_deg3 : Prop :=
  ∀ (F : Type*) [Field F] [CharP F 2], Nat.card F = 2 →
    ∀ α : P3c F, α ≠ 0 →
      (¬ IsFZPD3 α ↔ SameG3Orbit α (repA3 F) ∨ SameG3Orbit α (repB3 F))

/-- `prop:f2-extend`. -/
def Statement_f2_extend : Prop :=
  ∀ (F : Type*) [Field F] [CharP F 2], MoreThanTwo (F := F) →
    ∀ α : P3c F,
      (SameG3Orbit α (repA3 F) ∨ SameG3Orbit α (repB3 F)) → IsFZPD3 α

private instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `thm:small-fields-deg3`. -/
def Statement_small_fields_deg3 : Prop :=
  negProjCount3 (ZMod 3) = 0 ∧
  negProjCount3 (GaloisField 2 2) = 2 ∧
  negProjCount3 (ZMod 5) = 0

end Deg3Statements

/-! ## Trace forms, word space, and universal zeros -/

section TraceHelpers

variable {F : Type*} [Field F]

/-- Trace of a `2 × 2` matrix. -/
def traceM (X : M2 F) : F := X 0 0 + X 1 1

/-- The trace as a linear functional on `M₂(F)`. -/
noncomputable def traceLM (F : Type*) [Field F] : M2 F →ₗ[F] F where
  toFun := traceM
  map_add' X Y := by simp [traceM]; ring
  map_smul' c X := by simp [traceM]; ring

@[simp] lemma traceLM_apply (X : M2 F) : traceLM F X = traceM X := rfl

/-- The linear functional `X ↦ tr(S X)`. -/
noncomputable def traceMulLM (S : M2 F) : M2 F →ₗ[F] F where
  toFun X := traceM (S * X)
  map_add' X Y := by simp [traceM, Matrix.mul_add, Matrix.add_apply]; ring
  map_smul' c X := by simp [traceM, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]; ring

/-- The contraction `x ↦ tr(w_σ(x))` as a trilinear form. -/
noncomputable def wordForm3 (σ : Equiv.Perm (Fin 3)) : WGen F 3 :=
  (traceLM F).compMultilinearMap (wordMap (F := F) σ)

/-- `T_+(a,b,c) = tr(abc)`. -/
noncomputable def TplusForm : WGen F 3 :=
  wordForm3 (1 : Equiv.Perm (Fin 3))

/-- `T_-(a,b,c) = tr(acb)`. -/
noncomputable def TminusForm : WGen F 3 :=
  wordForm3 (Equiv.swap 1 2)

/-- Evaluation of a degree-three form at a triple of matrices. -/
noncomputable def eval3At (α : P3c F) (a b c : M2 F) : M2 F :=
  eval3 α ![a, b, c]

/-- Evaluation of a degree-four form at a quadruple of matrices. -/
noncomputable def eval4At (α : P4c F) (a b c d : M2 F) : M2 F :=
  eval4 α ![a, b, c, d]

/-- The pointwise trace pair `(T_+(a,b,c), T_-(a,b,c))`. -/
noncomputable def tracePair (a b c : M2 F) : F × F :=
  (traceM (a * b * c), traceM (a * c * b))

/-- A triple is a universal zero when all six words vanish. -/
def UniversalZero3 (x : Fin 3 → M2 F) : Prop :=
  ∀ i : Fin 6, Zpd.wordEval F (Zpd.w i) x = 0

/-- The word space `W = span { τ ∘ w_σ } ⊆ (A^*)^{⊗ 3}`. -/
noncomputable def WordSpace3 (F : Type*) [Field F] : Submodule F (WGen F 3) :=
  Submodule.span F (Set.range fun p : Fin 6 × (M2 F →ₗ[F] F) =>
    p.2.compMultilinearMap (wordMap (F := F) (Zpd.w p.1)))

/-- The traceless-contraction subspace `W_2`. -/
noncomputable def W2space (F : Type*) [Field F] : Submodule F (WGen F 3) :=
  Submodule.span F (Set.range fun p : Fin 6 × {S : M2 F // traceM S = 0} =>
    (traceMulLM p.2.1).compMultilinearMap (wordMap (F := F) (Zpd.w p.1)))

/-- The annihilator `V` of the pure tensors of universal-zero triples. -/
def V2sub (F : Type*) [Field F] : Submodule F (WGen F 3) where
  carrier := {φ | ∀ x : Fin 3 → M2 F, UniversalZero3 x → φ x = 0}
  add_mem' := by
    intro a b ha hb x hx
    simp [ha x hx, hb x hx]
  zero_mem' := by intro x hx; simp
  smul_mem' := by
    intro c a ha x hx
    simp [ha x hx]

@[simp] lemma mem_V2sub {φ : WGen F 3} :
    φ ∈ V2sub F ↔ ∀ x : Fin 3 → M2 F, UniversalZero3 x → φ x = 0 := Iff.rfl

/-- The three subspaces `K_s` of Lemma `lem:diagonal-slices`. -/
def Kspace (F : Type*) [Field F] (s : Fin 3) : Submodule F (P3c F) :=
  match s with
  | 0 => Submodule.span F {![1, -1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, -1]}
  | 1 => Submodule.span F {![0, 0, 1, -1, 0, 0], ![0, 1, 0, 0, -1, 0]}
  | 2 => Submodule.span F {![1, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 1, -1]}

/-- `I(α) = ⋂_s (F α + K_s)` of Lemma `lem:intersection`. -/
noncomputable def Ialpha (F : Type*) [Field F] (α : P3c F) : Submodule F (P3c F) :=
  (Submodule.span F {α} ⊔ Kspace F 0) ⊓
    ((Submodule.span F {α} ⊔ Kspace F 1) ⊓ (Submodule.span F {α} ⊔ Kspace F 2))

/-- The traceless matrices `sl_2(F)`. -/
noncomputable abbrev Sl2 (F : Type*) [Field F] := LinearMap.ker (traceLM F)

/-- The bilinear form `g(X,Y) = tr(XY)` on `sl_2(F)`. -/
noncomputable def sl2g (x y : Sl2 F) : F := traceM ((x : M2 F) * (y : M2 F))

/-- The form `F_c(x,y,z) = c_1 g(y,z)x + c_2 g(x,z)y + c_3 g(x,y)z` on `sl_2`. -/
noncomputable def FcFn (c1 c2 c3 : F) (x y z : Sl2 F) : Sl2 F :=
  (c1 * sl2g y z) • x + (c2 * sl2g x z) • y + (c3 * sl2g x y) • z

end TraceHelpers

/-! ## Statements: trace-zero plane and characteristic not two or three -/

section TraceZeroAndOddStatements

/-- `lem:trace-identity`. -/
def Statement_trace_identity : Prop :=
  ∀ (F : Type*) [Field F], ¬ CharP F 2 →
    ∀ (A B C D : F), traceZeroAlpha A B C D ≠ 0 →
    ∀ (a b c : M2 F) (a0 b0 c0 : F) (x y z : M2 F),
      a = a0 • (1 : M2 F) + x → b = b0 • (1 : M2 F) + y →
      c = c0 • (1 : M2 F) + z →
      traceM x = 0 → traceM y = 0 → traceM z = 0 →
      let c1 : F := A - C + D
      let c2 : F := -A + B + C
      let c3 : F := -B - D
      let l1 : F := A + C + D
      let l2 : F := A + B + C
      let l3 : F := B - D
      c1 + c2 + c3 = 0 ∧ l1 - l2 + l3 = 0 ∧
      eval3 (traceZeroAlpha A B C D) ![a, b, c] =
        (c1 * traceM (y * z)) • x + (c2 * traceM (x * z)) • y +
          (c3 * traceM (x * y)) • z +
          (a0 * l1) • (y * z - z * y) +
          (b0 * l2) • (x * z - z * x) +
          (c0 * l3) • (x * y - y * x)

/-- `lem:orth-triple`. -/
def Statement_orth_triple : Prop :=
  ∀ (F : Type*) [Field F], ¬ CharP F 2 →
    ∀ (ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F),
      (∀ x y z : Sl2 F, sl2g x y = 0 → sl2g x z = 0 → sl2g y z = 0 →
        ψ ![x, y, z] = 0) →
      ∃ U V W : Sl2 F →ₗ[F] F, (∀ x y z : Sl2 F,
        ψ ![x, y, z] = sl2g y z * U x + sl2g x z * V y + sl2g x y * W z) ∧
        ∀ U' V' W' : Sl2 F →ₗ[F] F, (∀ x y z : Sl2 F,
          ψ ![x, y, z] = sl2g y z * U' x + sl2g x z * V' y + sl2g x y * W' z) →
          U' = U ∧ V' = V ∧ W' = W

/-- `lem:F0-form`. -/
def Statement_F0_form : Prop :=
  ∀ (F : Type*) [Field F], ¬ CharP F 2 →
    ∀ (c1 c2 c3 : F), (c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) → c1 + c2 + c3 = 0 →
    ∀ (ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F),
      (∀ x y z : Sl2 F, FcFn c1 c2 c3 x y z = 0 → ψ ![x, y, z] = 0) →
      ∃ τ : Sl2 F →ₗ[F] F, ∀ x y z : Sl2 F,
        ψ ![x, y, z] = τ (FcFn c1 c2 c3 x y z)

/-- `prop:trace-zero-odd`. -/
def Statement_trace_zero_odd : Prop :=
  ∀ (F : Type*) [Field F], ¬ CharP F 2 →
    ∀ α : P3c F, MemT α → α ≠ 0 → IsFZPD3 α

/-- `prop:trace-zero-char2`. -/
def Statement_trace_zero_char2 : Prop :=
  ∀ (F : Type*) [Field F] [CharP F 2] (α : P3c F), MemT α → α ≠ 0 →
    (¬ IsFZPD3 α ↔ ∃ (t : F) (c : F), t ≠ 0 ∧ t ≠ 1 ∧ c ≠ 0 ∧
      α = c • char2Alpha t)

/-- `lem:word-space`. -/
def Statement_word_space : Prop :=
  ∀ (F : Type*) [Field F],
    finrank F (WordSpace3 F) = 20 ∧
    (¬ CharP F 2 →
      WordSpace3 F = Submodule.span F {TplusForm (F := F), TminusForm (F := F)} ⊔
          W2space F ∧ finrank F (W2space F) = 18) ∧
    (¬ CharP F 2 ∧ ¬ CharP F 3 → V2sub F = WordSpace3 F)

/-- `lem:diagonal-slices` (coefficient-vector conclusion). -/
def Statement_diagonal_slices : Prop :=
  ∀ (F : Type*) [Field F] (α : P3c F), α ≠ 0 →
    ∀ (lam mu : F) (S : Fin 6 → M2 F),
      (∀ i : Fin 6, traceM (S i) = 0) →
      (∀ x : Fin 3 → M2 F, eval3 α x = 0 →
        lam * traceM (x 0 * x 1 * x 2) + mu * traceM (x 0 * x 2 * x 1) +
          ∑ i : Fin 6, traceM (S i * Zpd.wordEval F (Zpd.w i) x) = 0) →
      ∀ (s : Fin 3) (E : M2 F), (E = Zpd.E 0 1 ∨ E = Zpd.E 1 0) →
        ∃ c : F, (fun i : Fin 6 => traceM (S i * E)) - c • α ∈ Kspace F s

/-- `lem:intersection`. -/
def Statement_intersection : Prop :=
  ∀ (F : Type*) [Field F] (α : P3c F), α ≠ 0 →
    (sum3 α ≠ 0 → Ialpha F α = Submodule.span F {α}) ∧
    (sum3 α = 0 → Cplus α ≠ 0 → Ialpha F α = Submodule.span F {α}) ∧
    (sum3 α = 0 → Cplus α = 0 → Cminus α = 0 →
      ((Ialpha F α ≠ Submodule.span F {α}) ↔
        ∃ b q : F, b ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧
          α = b • ![-q, 1, q - 1, 1, q - 1, -q]) ∧
      ((∃ b q : F, b ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧
          α = b • ![-q, 1, q - 1, 1, q - 1, -q]) →
        finrank F (Ialpha F α) = 2))

/-- `thm:theoremB`. -/
def Statement_theoremB : Prop :=
  ∀ (F : Type*) [Field F], ¬ CharP F 2 → ¬ CharP F 3 →
    ∀ α : P3c F, α ≠ 0 → rf3 α = 4 →
      (Ef (coeffP3 α)).dualCoannihilator ≤
        Uf (coeffP3 α) ⊔
          Submodule.span F {TplusForm (F := F), TminusForm (F := F)}

/-- `cor:theoremB-consequence`. -/
def Statement_theoremB_consequence : Prop :=
  ∀ (F : Type*) [Field F], ¬ CharP F 2 → ¬ CharP F 3 →
    ∀ α : P3c F, α ≠ 0 → rf3 α = 4 →
      (IsFZPD3 α ↔ ∃ a b c : M2 F, eval3At α a b c = 0 ∧ tracePair a b c ≠ (0, 0))

/-- `thm:zero-trace-pair`. -/
def Statement_zero_trace_pair : Prop :=
  ∀ (F : Type*) [Field F] (α : P3c F), α ≠ 0 →
    (sum3 α = 0 → ¬ CharP F 2 →
      eval3At α (1 : M2 F) (1 : M2 F) (1 : M2 F) = 0 ∧
        tracePair (1 : M2 F) (1 : M2 F) (1 : M2 F) = (2, 2)) ∧
    (sum3 α ≠ 0 →
      ∃ a b c : M2 F, eval3At α a b c = 0 ∧ tracePair a b c ≠ (0, 0))

/-- `cor:positive-odd`. -/
def Statement_positive_odd : Prop :=
  ∀ (F : Type*) [Field F], ¬ CharP F 2 → ¬ CharP F 3 →
    ∀ α : P3c F, α ≠ 0 → IsFZPD3 α

/-- `prop:char3-all`. -/
def Statement_char3_all : Prop :=
  ∀ (F : Type*) [Field F] [CharP F 3] (α : P3c F), α ≠ 0 → IsFZPD3 α

end TraceZeroAndOddStatements

/-! ## Degree-four helpers, coefficient conversions, and orbit relations -/

section Deg4Helpers

variable {F : Type*} [Field F]

/-- Index lookup for the lexicographic enumeration `w4` of `S_4`. -/
noncomputable def w4idx (f : Fin 4 → Fin 4) : Fin 24 :=
  if h : ∃ j : Fin 24, Zpd.M2Deg4.w4 j = f then Classical.choose h else 0

/-- Convert a degree-four coefficient vector to a function on `Equiv.Perm (Fin 4)`. -/
noncomputable def coeffP4 (α : P4c F) : Equiv.Perm (Fin 4) → F :=
  fun σ => α (w4idx (σ : Fin 4 → Fin 4))

/-- General degree-four `f`-zpd predicate via `coeffP4` (notation convenience). -/
abbrev IsFZPD4Gen (α : P4c F) : Prop := IsFZPDGen (coeffP4 α)

/-- Variable relabelling on degree-four coefficient vectors. -/
noncomputable def relabel4 (π : Equiv.Perm (Fin 4)) (α : P4c F) : P4c F :=
  fun j => α (w4idx (fun i => Zpd.M2Deg4.w4 j (π i)))

/-- Word reversal on degree-four coefficient vectors. -/
noncomputable def rev4 (α : P4c F) : P4c F :=
  fun j => α (w4idx (fun i => Zpd.M2Deg4.w4 j (Fin.revPerm i)))

/-- One-step relation generating the degree-four symmetry group
`G_4 = S_4 × C_2` together with projective scaling and addition of `s_4`. -/
def g4Step (F : Type*) [Field F] (α β : P4c F) : Prop :=
  (∃ c : F, c ≠ 0 ∧ β = c • α) ∨
  (∃ π : Equiv.Perm (Fin 4), β = relabel4 π α) ∨
  (β = rev4 α) ∨
  (β = α + s4Coeff F)

def g4OrbitSetoid (F : Type*) [Field F] : Setoid (P4c F) :=
  Relation.EqvGen.setoid (g4Step F)

/-- Number of `G_4`-orbits on all of `P_4(F)`. -/
noncomputable def g4OrbitCount (F : Type*) [Field F] : ℕ :=
  Nat.card (Quotient (g4OrbitSetoid F))

/-- Number of negative `G_4`-orbits in `P_4(F)`. -/
noncomputable def g4NegOrbitCount (F : Type*) [Field F] : ℕ :=
  Nat.card { x : Quotient (g4OrbitSetoid F) //
    ∃ α : P4c F, Quotient.mk (g4OrbitSetoid F) α = x ∧ ¬ IsFZPD4 α }

/-- Scalar (projective) equivalence in degree four. -/
def projSetoid4 (F : Type*) [Field F] : Setoid (P4c F) where
  r α β := ∃ c : F, c ≠ 0 ∧ β = c • α
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro α; exact ⟨1, one_ne_zero, by simp⟩
    · rintro α β ⟨c, hc, rfl⟩
      refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
      simp [smul_smul, inv_mul_cancel₀ hc]
    · rintro α β γ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
      refine ⟨d * c, mul_ne_zero hd hc, ?_⟩
      simp [smul_smul]

/-- Number of nonzero entries of a degree-four coefficient vector. -/
noncomputable def supportSize4 (α : P4c F) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin 24 => α j ≠ 0).card

/-- Embed `F_2`-coefficient vectors into any characteristic-two field. -/
noncomputable def embedF2 {F : Type*} [Field F] [CharP F 2]
    (α : P4c (ZMod 2)) : P4c F :=
  fun j => if α j = 0 then 0 else 1

/-- The `f_C = [x_1,x_2][x_3,x_4]` coefficient vector over `F_3`. -/
def fCcoeff (F : Type*) [Field F] : P4c F :=
  ![1, 2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The `f_{s3}` coefficient vector. -/
def fs3coeff (F : Type*) [Field F] : P4c F :=
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- The `f_{s6}` coefficient vector. -/
def fs6coeff (F : Type*) [Field F] : P4c F :=
  ![1, 1, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2]

/-- The `f_{dense}` coefficient vector. -/
def fdensecoeff (F : Type*) [Field F] : P4c F :=
  ![1, 2, 1, 1, 2, 1, 1, 1, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1, 1, 1, 2, 1, 2]

/-- The `f_S` coefficient vector (indices `{3,4,6,7,11,15,16,19,20,21}`). -/
def fScoeff (F : Type*) [Field F] : P4c F :=
  ![0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0]

/-- The `f_S'` coefficient vector with parameter `ω` (added at indices 0 and 8). -/
def fSprimecoeff (F : Type*) [Field F] (ω : F) : P4c F :=
  fScoeff F + ![ω, 0, 0, 0, 0, 0, 0, 0, ω, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The scalar-blind subspace `V_0`: forms whose four single contractions vanish. -/
def MemV0 (F : Type*) [Field F] (α : P4c F) : Prop :=
  ∀ (i : Fin 4) (x : Fin 3 → M2 F), singleContraction4 α i x = 0

noncomputable def V0Space (F : Type*) [Field F] : Submodule F (P4c F) where
  carrier := {α | MemV0 F α}
  add_mem' := by
    intro a b ha hb i x
    have ha' := ha i x
    have hb' := hb i x
    simp only [singleContraction4, eval4_eq_evalP4] at ha' hb' ⊢
    rw [Zpd.M2Deg4.evalP4_add, ha', hb', add_zero]
  zero_mem' := by
    intro i x
    simp only [singleContraction4, eval4_eq_evalP4]
    rw [Zpd.M2Deg4.evalP4_zero]
  smul_mem' := by
    intro c a ha i x
    have ha' := ha i x
    simp only [singleContraction4, eval4_eq_evalP4] at ha' ⊢
    rw [Zpd.M2Deg4.evalP4_smul, ha', smul_zero]

/-- The regular-zero predicate of Definition `def:regular-zero`. -/
def IsRegularZero4 (α : P4c F) (a : Fin 4 → M2 F) : Prop :=
  eval4 α a = 0 ∧
    LinearIndependent F (fun i : Fin 4 => eval4 α (Function.update a i (I2 F)))

/-- The quotient `A / FI` of `M₂(F)` by scalar matrices. -/
noncomputable abbrev Vquot (F : Type*) [Field F] :=
  M2 F ⧸ Submodule.span F {(1 : M2 F)}

noncomputable def qmap (F : Type*) [Field F] : M2 F →ₗ[F] Vquot F :=
  Submodule.mkQ (Submodule.span F {(1 : M2 F)})

/-- The core condition `C_f = V^{⊗ 4}`, expressed by its equivalent
annihilator formulation on the quotient `V = A/FI`. -/
def CoreLemma4 (α : P4c F) : Prop :=
  ∀ ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 4 => Vquot F) F,
    (∀ a : Fin 4 → M2 F, eval4 α a = 0 →
      ψ (fun i => qmap F (a i)) = 0) → ψ = 0

/-- One-step relation defining the `G_4`-orbits inside `V_0 / F s_4`. -/
def g4StepV0 (F : Type*) [Field F] (α β : V0Space F) : Prop :=
  (∃ c : F, c ≠ 0 ∧ (β : P4c F) = c • (α : P4c F)) ∨
  (∃ π : Equiv.Perm (Fin 4), (β : P4c F) = relabel4 π (α : P4c F)) ∨
  ((β : P4c F) = rev4 (α : P4c F)) ∨
  ((β : P4c F) = (α : P4c F) + s4Coeff F)

def g4OrbitSetoidV0 (F : Type*) [Field F] : Setoid (V0Space F) :=
  Relation.EqvGen.setoid (g4StepV0 F)

noncomputable def v0OrbitCount (F : Type*) [Field F] : ℕ :=
  Nat.card (Quotient (g4OrbitSetoidV0 F))

noncomputable def v0NegOrbitCount (F : Type*) [Field F] : ℕ :=
  Nat.card { x : Quotient (g4OrbitSetoidV0 F) //
    ∃ α : V0Space F, Quotient.mk (g4OrbitSetoidV0 F) α = x ∧ ¬ IsFZPD4 (α : P4c F) }

end Deg4Helpers

/-! ## Statements: characteristic two, characteristic three and degree four -/

section Deg4Statements

/-- `prop:char2-all`. -/
def Statement_char2_all : Prop :=
  ∀ (F : Type*) [Field F] [CharP F 2], MoreThanTwo (F := F) →
    ∀ α : P3c F, rf3 α = 4 → IsFZPD3 α

/-- `thm:uniform-deg3`. -/
def Statement_uniform_deg3 : Prop :=
  ∀ (F : Type*) [Field F] (α : P3c F), α ≠ 0 →
    (¬ IsFZPD3 α ↔
      (CharP F 2 ∧ Nat.card F = 2 ∧
        (SameG3Orbit α (repA3 F) ∨ SameG3Orbit α (repB3 F))) ∨
      (CharP F 2 ∧ MoreThanTwo (F := F) ∧
        ∃ (t : F) (c : F), t ≠ 0 ∧ t ≠ 1 ∧ c ≠ 0 ∧ α = c • char2Alpha t))

/-- `lem:deg3-negative-sum`. -/
def Statement_deg3_negative_sum : Prop :=
  ∀ (F : Type*) [Field F] (α : P3c F), α ≠ 0 → ¬ IsFZPD3 α → sum3 α = 0

/-- `thm:f2-deg4`. -/
def Statement_f2_deg4 : Prop :=
  g4OrbitCount (ZMod 2) = 178216 ∧ g4NegOrbitCount (ZMod 2) = 467

/-- `prop:s4plus`. -/
def Statement_s4plus : Prop :=
  ¬ IsFZPD4Gen (s4plusCoeff (ZMod 2)) ∧
    rf (coeffP4 (s4plusCoeff (ZMod 2))) = 3 ∧
    finrank (ZMod 2) (Ef (coeffP4 (s4plusCoeff (ZMod 2)))) = 250

/-- `thm:f4-lift`. -/
def Statement_f4_lift : Prop :=
  (∃ f : Quotient (g4OrbitSetoid (ZMod 2)) → Quotient (g4OrbitSetoid (GaloisField 2 2)),
      Function.Injective f ∧
        ∀ α : P4c (ZMod 2),
          f (Quotient.mk (g4OrbitSetoid (ZMod 2)) α) =
            Quotient.mk (g4OrbitSetoid (GaloisField 2 2)) (embedF2 α)) ∧
  Nat.card { x : Quotient (g4OrbitSetoid (GaloisField 2 2)) //
      (∃ α : P4c (ZMod 2), Quotient.mk (g4OrbitSetoid (GaloisField 2 2)) (embedF2 α) = x) ∧
      (∃ β : P4c (GaloisField 2 2),
        Quotient.mk (g4OrbitSetoid (GaloisField 2 2)) β = x ∧ ¬ IsFZPD4 β) } = 432

/-- `prop:examples-f3`. -/
def Statement_examples_f3 : Prop :=
  (¬ IsFZPD4 (fCcoeff (ZMod 3)) ∧
    finrank (ZMod 3) (Ef (coeffP4 (fCcoeff (ZMod 3)))) = 251 ∧
    finrank (ZMod 3) (Uf (coeffP4 (fCcoeff (ZMod 3)))) = 4) ∧
  (¬ IsFZPD4 (fs3coeff (ZMod 3)) ∧
    finrank (ZMod 3) (Ef (coeffP4 (fs3coeff (ZMod 3)))) = 251 ∧
    finrank (ZMod 3) (Uf (coeffP4 (fs3coeff (ZMod 3)))) = 4) ∧
  (¬ IsFZPD4 (fs6coeff (ZMod 3)) ∧
    finrank (ZMod 3) (Ef (coeffP4 (fs6coeff (ZMod 3)))) = 250 ∧
    finrank (ZMod 3) (Uf (coeffP4 (fs6coeff (ZMod 3)))) = 4) ∧
  (¬ IsFZPD4 (fdensecoeff (ZMod 3)) ∧
    finrank (ZMod 3) (Ef (coeffP4 (fdensecoeff (ZMod 3)))) = 251 ∧
    finrank (ZMod 3) (Uf (coeffP4 (fdensecoeff (ZMod 3)))) = 4)

/-- `prop:examples-f4`. -/
def Statement_examples_f4 : Prop :=
  ∀ (F : Type*) [Field F] [CharP F 2] [Fintype F] (ω : F),
    Fintype.card F = 4 → ω ^ 2 + ω + 1 = 0 →
    (¬ IsFZPD4 (fScoeff F) ∧
      finrank F (Ef (coeffP4 (fScoeff F))) = 251 ∧
      finrank F (Uf (coeffP4 (fScoeff F))) = 4) ∧
    (¬ IsFZPD4 (fSprimecoeff F ω) ∧
      finrank F (Ef (coeffP4 (fSprimecoeff F ω))) = 251 ∧
      finrank F (Uf (coeffP4 (fSprimecoeff F ω))) = 4)

/-- `lem:v0-dim`. -/
def Statement_v0_dim : Prop :=
  ∀ (F : Type*) [Field F], Nat.card F = 3 ∨ Nat.card F = 4 →
    finrank F (V0Space F) = 9 ∧ s4Coeff F ∈ V0Space F

/-- `lem:v0-criterion`. -/
def Statement_v0_criterion : Prop :=
  ∀ (F : Type*) [Field F] (α : P4c F), α ∈ V0Space F →
    (IsFZPD4 α ↔ finrank F (Ef (coeffP4 α)) = 175 + (81 - rf (coeffP4 α)))

/-- `thm:v0-f3`. -/
def Statement_v0_f3 : Prop :=
  v0OrbitCount (ZMod 3) = 129 ∧ v0NegOrbitCount (ZMod 3) = 13

/-- `thm:v0-f4`. -/
def Statement_v0_f4 : Prop :=
  v0OrbitCount (GaloisField 2 2) = 691 ∧ v0NegOrbitCount (GaloisField 2 2) = 230

/-- `thm:support3-f3`. -/
def Statement_support3_f3 : Prop :=
  Nat.card { x : Quotient (projSetoid4 (ZMod 3)) //
      ∃ α : P4c (ZMod 3), α ≠ 0 ∧ supportSize4 α ≤ 3 ∧
        Quotient.mk (projSetoid4 (ZMod 3)) α = x } = 8672 ∧
  Nat.card { x : Quotient (projSetoid4 (ZMod 3)) //
      ∃ α : P4c (ZMod 3), α ≠ 0 ∧ supportSize4 α ≤ 3 ∧
        Quotient.mk (projSetoid4 (ZMod 3)) α = x ∧ ¬ IsFZPD4 α } = 24

/-- `thm:support4-f3`. -/
def Statement_support4_f3 : Prop :=
  Nat.card { x : Quotient (projSetoid4 (ZMod 3)) //
      ∃ α : P4c (ZMod 3), α ≠ 0 ∧ supportSize4 α = 4 ∧
        Quotient.mk (projSetoid4 (ZMod 3)) α = x } = 85008 ∧
  Nat.card { x : Quotient (projSetoid4 (ZMod 3)) //
      ∃ α : P4c (ZMod 3), α ≠ 0 ∧ supportSize4 α = 4 ∧
        Quotient.mk (projSetoid4 (ZMod 3)) α = x ∧ ¬ IsFZPD4 α } = 6

end Deg4Statements

/-! ## Section 2/3 remaining statements, trace condition, and algebraic closure -/

section MoreStatements

variable {F : Type*} [Field F]

/-- General coefficient sum over `S_m`. -/
def sumGen {m : ℕ} (f : Equiv.Perm (Fin m) → F) : F := ∑ σ, f σ

/-- Polynomial identity of `M₂(F)`: the multilinear form vanishes identically. -/
def IsPI {m : ℕ} (f : Equiv.Perm (Fin m) → F) : Prop := ∀ x, evalMap f x = 0

/-- `lem:image-rank`. -/
def Statement_image_rank : Prop :=
  ∀ (F : Type*) [Field F] (α : P3c F), α ≠ 0 →
    (Cplus α = 0 ∧ Cminus α = 0 → rf3 α = 3) ∧
    (¬ (Cplus α = 0 ∧ Cminus α = 0) → rf3 α = 4)

/-- `lem:monotonicity`. -/
def Statement_monotonicity : Prop :=
  ∀ (K L : Type*) [Field K] [Field L] [Algebra K L] (m : ℕ)
    (f : Equiv.Perm (Fin m) → K),
    IsFZPDGen f → IsFZPDGen (fun σ => algebraMap K L (f σ))

/-- `lem:symmetry`. -/
def Statement_symmetry : Prop :=
  ∀ (F : Type*) [Field F] (m : ℕ) (f : Equiv.Perm (Fin m) → F),
    (∀ c : F, c ≠ 0 → (IsFZPDGen (c • f) ↔ IsFZPDGen f)) ∧
    (∀ π : Equiv.Perm (Fin m),
      (IsFZPDGen (fun σ => f (σ * π)) ↔ IsFZPDGen f)) ∧
    (IsFZPDGen (fun σ => f (σ * Fin.revPerm)) ↔ IsFZPDGen f) ∧
    (∀ h : Equiv.Perm (Fin m) → F, IsPI h → (IsFZPDGen (f + h) ↔ IsFZPDGen f))

/-- `prop:orbit-deg3`. -/
def Statement_orbit_deg3 : Prop :=
  g3ProjOrbitCount (ZMod 2) = 12 ∧
  g3ProjOrbitCount (ZMod 3) = 51 ∧
  g3ProjOrbitCount (GaloisField 2 2) = 145 ∧
  g3ProjOrbitCount (ZMod 5) = 388

/-- `prop:orbit-deg4`. -/
def Statement_orbit_deg4 : Prop :=
  g4OrbitCount (ZMod 3) = 981225500 ∧
  g4OrbitCount (GaloisField 2 2) = 488696076899

/-- `lem:recall-pi24` (already proved in the existing M2Deg4 module). -/
theorem recall_pi24 (F : Type*) [Field F] :
    Zpd.M2Deg4.PI24 F = Submodule.span F {Zpd.M2Deg4.s4 F} :=
  Zpd.M2Deg4.PI24_eq_span_s4 F

/-- Direct `f`-zpd predicate for a ternary evaluation function. -/
def IsFZPD3Fun (g : (Fin 3 → M2 F) → M2 F) : Prop :=
  ∀ φ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => M2 F) F,
    (∀ x : Fin 3 → M2 F, g x = 0 → φ x = 0) →
    ∃ τ : M2 F →ₗ[F] F, ∀ x : Fin 3 → M2 F, φ x = τ (g x)

/-- Fill slot `i` with `I` and the other slots with `x`. -/
noncomputable def fillSlot4 (i : Fin 4) (x : Fin 3 → M2 F) : Fin 4 → M2 F :=
  fun k => if k = i then I2 F else
    x ⟨if k.val < i.val then k.val else k.val - 1, by
      have hk : k.val < 4 := k.isLt
      have hi : i.val < 4 := i.isLt
      split_ifs with h
      · omega
      · omega⟩

lemma singleContraction4_eq (α : P4c F) (i : Fin 4) (x : Fin 3 → M2 F) :
    singleContraction4 α i x = eval4 α (fillSlot4 i x) := rfl

/-- `lem:deg4-trace-equiv`. -/
def Statement_deg4_trace_equiv : Prop :=
  ∀ (F : Type*) [Field F] (α : P4c F),
    (eval4At α (I2 F) (I2 F) (I2 F) (I2 F) = 0 ↔ sum4 α = 0) ∧
    (sum4 α = 0 ↔ ∀ (i j : Fin 4), i ≠ j → ∀ x : M2 F,
      doubleContraction4 α i j x x = 0)

/-- `lem:deg4-scalar`. -/
def Statement_deg4_scalar : Prop :=
  ∀ (F : Type*) [Field F] (m : ℕ), (m = 3 ∨ m = 4) →
    ∀ (f : Equiv.Perm (Fin m) → F) (i : Fin m) (a : M2 F),
      evalMap f (Function.update (fun _ : Fin m => I2 F) i a) = sumGen f • a

/-- `cor:deg4-rf4`. -/
def Statement_deg4_rf4 : Prop :=
  ∀ (F : Type*) [Field F] (m : ℕ), (m = 3 ∨ m = 4) →
    ∀ (f : Equiv.Perm (Fin m) → F), sumGen f ≠ 0 → rf f = 4

/-- `lem:slice-positivity`. -/
def Statement_slice_positivity : Prop :=
  ∀ (F : Type*) [Field F] (α : P4c F), sum4 α ≠ 0 → ∀ i : Fin 4,
    IsFZPD3Fun (fun x => singleContraction4 α i x) ∧
    finrank F (Submodule.span F (Set.range (fun x : Fin 3 → M2 F =>
      singleContraction4 α i x))) = 4

/-- `lem:slice-agreement`. -/
def Statement_slice_agreement : Prop :=
  ∀ (F : Type*) [Field F] (α : P4c F), sum4 α ≠ 0 →
    ∀ φ : MultilinearMap (RingHom.id F) (fun _ : Fin 4 => M2 F) F,
      (∀ x : Fin 4 → M2 F, eval4 α x = 0 → φ x = 0) →
      ∃ τ : M2 F →ₗ[F] F,
        (∀ (i : Fin 4) (x : Fin 3 → M2 F),
          φ (fillSlot4 i x) = τ (singleContraction4 α i x)) ∧
        (∀ (i : Fin 4) (τ' : M2 F →ₗ[F] F),
          (∀ x : Fin 3 → M2 F, φ (fillSlot4 i x) = τ' (singleContraction4 α i x)) →
            τ' = τ)

/-- `thm:core-reduction`. -/
def Statement_core_reduction : Prop :=
  ∀ (F : Type*) [Field F] (α : P4c F), sum4 α ≠ 0 →
    (IsFZPD4 α ↔ CoreLemma4 α)

/-- `thm:f2-trace-zero`. -/
def Statement_f2_trace_zero : Prop :=
  ∀ α : P4c (ZMod 2), ¬ IsFZPD4 α → sum4 α = 0

/-- `cor:f2-trace-extension`. -/
def Statement_f2_trace_extension : Prop :=
  ∀ α : P4c (ZMod 2), sum4 α ≠ 0 →
    ∀ (F : Type*) [Field F] [CharP F 2], IsFZPD4 (embedF2 (F := F) α)

/-- `prop:core-not-enough`. -/
def Statement_core_not_enough : Prop :=
  sum4 (coreNotEnoughCoeff (ZMod 2)) = 0 ∧
    CoreLemma4 (coreNotEnoughCoeff (ZMod 2)) ∧
    ¬ IsFZPD4 (coreNotEnoughCoeff (ZMod 2))

/-- `conj:trace` (trace conjecture, open in general). -/
def Conjecture_trace : Prop :=
  ∀ (F : Type*) [Field F] (α : P4c F), ¬ IsFZPD4 α → sum4 α = 0

/-- `thm:deg4-regular-zero`. -/
def Statement_deg4_regular_zero : Prop :=
  ∀ (K : Type*) [Field K] [IsAlgClosed K] (α : P4c K),
    (∃ a : Fin 4 → M2 K, IsRegularZero4 α a) → CoreLemma4 α

/-- `cor:deg4-regular-zero-positive`. -/
def Statement_deg4_regular_zero_positive : Prop :=
  ∀ (K : Type*) [Field K] [IsAlgClosed K] (α : P4c K),
    sum4 α ≠ 0 → (∃ a : Fin 4 → M2 K, IsRegularZero4 α a) → IsFZPD4 α

end MoreStatements

/-! ## Polynomial determinants for the squarefree criteria -/

section PolyDeterminants

/-- Variables for the three matrices `a,b,c` in degree-four `D_f`. -/
abbrev PolyIdx3 := Fin 3 × Fin 2 × Fin 2
/-- Variables for `(b,c)` in the degree-three determinant `D(b,c)`. -/
abbrev PolyIdx2 := Fin 2 × Fin 2 × Fin 2

/-- Word product over an arbitrary commutative semiring. -/
def word4R {R : Type*} [CommSemiring R] (j : Fin 24) (x : Fin 4 → Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  x (Zpd.M2Deg4.w4 j 0) * x (Zpd.M2Deg4.w4 j 1) *
    x (Zpd.M2Deg4.w4 j 2) * x (Zpd.M2Deg4.w4 j 3)

/-- Degree-four evaluation over an algebra `R`. -/
noncomputable def eval4R {K R : Type*} [Field K] [CommSemiring R] [Algebra K R]
    (α : P4c K) (x : Fin 4 → Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  ∑ j : Fin 24, algebraMap K R (α j) • word4R j x

/-- Degree-three word product over an arbitrary commutative semiring. -/
def word3R {R : Type*} [CommSemiring R] (σ : Equiv.Perm (Fin 3))
    (x : Fin 3 → Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  x (σ 0) * x (σ 1) * x (σ 2)

/-- Degree-three evaluation over an algebra `R`. -/
noncomputable def eval3R {K R : Type*} [Field K] [CommSemiring R] [Algebra K R]
    (α : P3c K) (x : Fin 3 → Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  ∑ i : Fin 6, algebraMap K R (α (lexPos3 i)) • word3R (Zpd.w i) x

/-- Basis matrix `E_{r}` of `M₂(R)` for `r : Fin 4`. -/
def basisMat4 {R : Type*} [CommSemiring R] (r : Fin 4) : Matrix (Fin 2) (Fin 2) R :=
  fun i j => if i.val * 2 + j.val = r.val then 1 else 0

/-- Coordinate extraction from a `2 × 2` matrix in row-major order. -/
def coord4 {R : Type*} (X : Matrix (Fin 2) (Fin 2) R) (r : Fin 4) : R :=
  X ⟨r.val / 2, by have := r.isLt; omega⟩
    ⟨r.val % 2, by have := r.isLt; omega⟩

/-- Variable matrix for degree-four `D_f`. -/
noncomputable def polyMat3Var {K : Type*} [Field K] (k : Fin 3) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial PolyIdx3 K) :=
  fun i j => MvPolynomial.X (k, i, j)

/-- The matrix of `d ↦ f(a,b,c,d)` with `a,b,c` variable matrices. -/
noncomputable def Tpoly {K : Type*} [Field K] (α : P4c K) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial PolyIdx3 K) :=
  fun r s => coord4
    (eval4R α ![polyMat3Var (K := K) 0, polyMat3Var 1, polyMat3Var 2,
      basisMat4 s]) r

/-- The degree-four determinant polynomial `D_f(a,b,c)`. -/
noncomputable def DfPoly {K : Type*} [Field K] (α : P4c K) :
    MvPolynomial PolyIdx3 K := Matrix.det (Tpoly α)

/-- Variable matrix for `(b,c)` in degree-three `D(b,c)`. -/
noncomputable def polyMat2Var {K : Type*} [Field K] (k : Fin 2) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial PolyIdx2 K) :=
  fun i j => MvPolynomial.X (k, i, j)

/-- The matrix of `a ↦ f(a,b,c)` with `b,c` variable matrices. -/
noncomputable def Mpoly {F : Type*} [Field F] (α : P3c F) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial PolyIdx2 F) :=
  fun r s => coord4
    (eval3R α ![basisMat4 s, polyMat2Var (K := F) 0, polyMat2Var 1]) r

/-- The degree-three determinant polynomial `D(b,c)`. -/
noncomputable def D3Poly {F : Type*} [Field F] (α : P3c F) :
    MvPolynomial PolyIdx2 F := Matrix.det (Mpoly α)

/-- Evaluation of `D_f(a,b,c)` on concrete matrices `a,b,c`. -/
noncomputable def DfEval {F : Type*} [Field F] (α : P4c F)
    (a b c : M2 F) : F :=
  MvPolynomial.eval (fun q : PolyIdx3 =>
    match q with
    | (0, i, j) => a i j
    | (1, i, j) => b i j
    | (2, i, j) => c i j) (DfPoly α)

/-- Evaluation of `D(b,c)` on concrete matrices `b,c`. -/
noncomputable def D3Eval {F : Type*} [Field F] (α : P3c F)
    (b c : M2 F) : F :=
  MvPolynomial.eval (fun q : PolyIdx2 =>
    match q with
    | (0, i, j) => b i j
    | (1, i, j) => c i j) (D3Poly α)

/-- The concrete matrix of `a ↦ f(a,b,c)` at `(b,c)`. -/
noncomputable def M3Eval {F : Type*} [Field F] (α : P3c F)
    (b c : M2 F) : Matrix (Fin 4) (Fin 4) F :=
  fun r s => coord4 (eval3 α ![basisMat4 s, b, c]) r

/-- Rank-three points of `D=0` are Zariski dense (for the degree-three
squarefree criterion). -/
def RankThreeDense3 (F : Type*) [Field F] (α : P3c F) : Prop :=
  ∀ P : MvPolynomial PolyIdx2 F,
    (∀ b c : M2 F, D3Eval α b c = 0 → Matrix.rank (M3Eval α b c) = 3 →
      MvPolynomial.eval (fun q : PolyIdx2 =>
        match q with
        | (0, i, j) => b i j
        | (1, i, j) => c i j) P = 0) →
    ∀ b c : M2 F, D3Eval α b c = 0 →
      MvPolynomial.eval (fun q : PolyIdx2 =>
        match q with
        | (0, i, j) => b i j
        | (1, i, j) => c i j) P = 0

/-- `thm:squarefree` (degree three). -/
def Statement_squarefree : Prop :=
  ∀ (F : Type*) [Field F] [IsAlgClosed F] (α : P3c F),
    D3Poly α ≠ 0 → Squarefree (D3Poly α) → RankThreeDense3 F α → IsFZPD3 α

/-- `thm:deg4-squarefree`. -/
def Statement_deg4_squarefree : Prop :=
  ∀ (K : Type*) [Field K] [IsAlgClosed K] (α : P4c K),
    sum4 α ≠ 0 → Squarefree (DfPoly α) → IsFZPD4 α

end PolyDeterminants

end Zpd.FzpdM2
