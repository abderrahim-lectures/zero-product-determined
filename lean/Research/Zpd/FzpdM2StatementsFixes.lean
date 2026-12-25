import Research.Zpd.FzpdM2Statements

/-!
# Ledger extensions and corrected orbit actions for `zpd-fzpd-m2`

The original `FzpdM2Statements` module is kept byte-identical so that the
existing compiled `FzpdM2*` modules built on it remain valid.  This extension
module records the corrected symmetry actions and the missing statement:

* `paperRelabel3` / `paperRev3` and `paperRelabel4` implement the paper's
  left relabelling action `σ ↦ π⁻¹ * σ` (through the lexicographic index
  `paperPerm3 i = w (lexInv3 i)`) together with right word reversal
  `σ ↦ σ * Fin.revPerm`; together they generate `G_3 = S_3 × C_2` (order 12)
  and `G_4 = S_4 × C_2` (order 48), rather than the collapsed right actions
  in the original definitions.
* `g4ProjOrbitCountPaper` and `v0ProjOrbitCountPaper` exclude the zero class
  of `P_4/F s_4` (resp. `V_0/F s_4`), matching the paper's projective orbit
  counts for `prop:orbit-deg4` and `thm:v0-f3/f4`.
* `Statement_char2_invariant` is the missing statement `cor:char2-invariant`,
  using the base change `V2base` of the annihilator of universal-zero tensors
  and the conjugation action `conjForm3`.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2

variable {F : Type*} [Field F]

/-! ## Corrected `G_3` action on lexicographic coefficients -/

/-- Inverse of `lexPos3`. -/
def lexInv3 : Fin 6 → Fin 6 := ![0, 1, 5, 4, 2, 3]

lemma lexPos3_lexInv3 (i : Fin 6) : lexPos3 (lexInv3 i) = i := by
  fin_cases i <;> rfl

lemma lexInv3_lexPos3 (i : Fin 6) : lexInv3 (lexPos3 i) = i := by
  fin_cases i <;> rfl

/-- The permutation corresponding to the paper's `i`-th lexicographic word. -/
noncomputable def paperPerm3 (i : Fin 6) : Equiv.Perm (Fin 3) :=
  Zpd.w (lexInv3 i)

/-- Corrected variable relabelling: left multiplication `σ ↦ π⁻¹ * σ` on
coefficient functions, transported to the paper's lexicographic indexing. -/
noncomputable def paperRelabel3 (π : Equiv.Perm (Fin 3)) (α : P3c F) : P3c F :=
  fun i => α (lexPos3 (Zpd.w.symm (π⁻¹ * paperPerm3 i)))

/-- Corrected word reversal: `α'_i = α_{σ_i ∘ Fin.revPerm}` with
`σ_i = paperPerm3 i`. -/
noncomputable def paperRev3 (α : P3c F) : P3c F :=
  fun i => α (lexPos3 (Zpd.w.symm (paperPerm3 i * Fin.revPerm)))

/-- Corrected one-step relation for projective `G_3 = S_3 × C_2` orbits. -/
def g3StepPaper (F : Type*) [Field F] (α β : P3c F) : Prop :=
  (∃ c : F, c ≠ 0 ∧ β = c • α) ∨
  (∃ π : Equiv.Perm (Fin 3), β = paperRelabel3 π α) ∨
  β = paperRev3 α

/-- Corrected `G_3`-orbit equivalence. -/
def SameG3OrbitPaper (α β : P3c F) : Prop :=
  Relation.EqvGen (g3StepPaper F) α β

/-- Corrected number of projective `G_3`-orbits on `P_3(F) \ {0}`. -/
noncomputable def g3ProjOrbitCountPaper (F : Type*) [Field F] : ℕ :=
  Nat.card { x : Quotient (Relation.EqvGen.setoid (g3StepPaper F)) //
    ∃ α : P3c F, α ≠ 0 ∧
      Quotient.mk (Relation.EqvGen.setoid (g3StepPaper F)) α = x }

/-- `prop:orbit-deg3` with the corrected `G_3` action. -/
def Statement_orbit_deg3_fixed : Prop :=
  g3ProjOrbitCountPaper (ZMod 2) = 12 ∧
  g3ProjOrbitCountPaper (ZMod 3) = 51 ∧
  g3ProjOrbitCountPaper (GaloisField 2 2) = 145 ∧
  g3ProjOrbitCountPaper (ZMod 5) = 388

/-- `thm:f2-deg3` with the corrected `G_3` action. -/
def Statement_f2_deg3_fixed : Prop :=
  ∀ (F : Type*) [Field F] [CharP F 2], Nat.card F = 2 →
    ∀ α : P3c F, α ≠ 0 →
      (¬ IsFZPD3 α ↔ SameG3OrbitPaper α (repA3 F) ∨ SameG3OrbitPaper α (repB3 F))

/-- `prop:f2-extend` with the corrected `G_3` action. -/
def Statement_f2_extend_fixed : Prop :=
  ∀ (F : Type*) [Field F] [CharP F 2], MoreThanTwo (F := F) →
    ∀ α : P3c F,
      (SameG3OrbitPaper α (repA3 F) ∨ SameG3OrbitPaper α (repB3 F)) → IsFZPD3 α

/-- `thm:uniform-deg3` with the corrected `G_3` action. -/
def Statement_uniform_deg3_fixed : Prop :=
  ∀ (F : Type*) [Field F] (α : P3c F), α ≠ 0 →
    (¬ IsFZPD3 α ↔
      (CharP F 2 ∧ Nat.card F = 2 ∧
        (SameG3OrbitPaper α (repA3 F) ∨ SameG3OrbitPaper α (repB3 F))) ∨
      (CharP F 2 ∧ MoreThanTwo (F := F) ∧
        ∃ (t : F) (c : F), t ≠ 0 ∧ t ≠ 1 ∧ c ≠ 0 ∧ α = c • char2Alpha t))

/-! ## Corrected `G_4` action and projective orbit counts -/

/-- Corrected variable relabelling in degree four: left multiplication
`σ ↦ π⁻¹ * σ` on `coeffP4` coefficients. -/
noncomputable def paperRelabel4 (π : Equiv.Perm (Fin 4)) (α : P4c F) : P4c F :=
  fun j => α (w4idx (fun i => π⁻¹ (Zpd.M2Deg4.w4 j i)))

/-- Corrected one-step relation for projective `G_4 = S_4 × C_2` orbits. -/
def g4StepPaper (F : Type*) [Field F] (α β : P4c F) : Prop :=
  (∃ c : F, c ≠ 0 ∧ β = c • α) ∨
  (∃ π : Equiv.Perm (Fin 4), β = paperRelabel4 π α) ∨
  (β = rev4 α) ∨
  (β = α + s4Coeff F)

/-- Corrected `G_4`-orbit setoid on `P_4(F)`. -/
def g4OrbitSetoidPaper (F : Type*) [Field F] : Setoid (P4c F) :=
  Relation.EqvGen.setoid (g4StepPaper F)

/-- Number of all corrected `G_4`-orbits on `P_4(F)` (including the zero
class `{0, F s_4}`); this is the count of Theorem `thm:f2-deg4` over `F_2`. -/
noncomputable def g4OrbitCountPaper (F : Type*) [Field F] : ℕ :=
  Nat.card (Quotient (g4OrbitSetoidPaper F))

/-- Number of negative corrected `G_4`-orbits on `P_4(F)`. -/
noncomputable def g4NegOrbitCountPaper (F : Type*) [Field F] : ℕ :=
  Nat.card { x : Quotient (g4OrbitSetoidPaper F) //
    ∃ α : P4c F, Quotient.mk (g4OrbitSetoidPaper F) α = x ∧ ¬ IsFZPD4 α }

/-- Number of projective corrected `G_4`-orbits in `V = P_4(F)/F s_4`: the
orbits not contained in `F s_4`. -/
noncomputable def g4ProjOrbitCountPaper (F : Type*) [Field F] : ℕ :=
  Nat.card { x : Quotient (g4OrbitSetoidPaper F) //
    ∃ α : P4c F, α ∉ Submodule.span F {s4Coeff F} ∧
      Quotient.mk (g4OrbitSetoidPaper F) α = x }

/-- `prop:orbit-deg4` with corrected `G_4` action and projective count. -/
def Statement_orbit_deg4_fixed : Prop :=
  g4ProjOrbitCountPaper (ZMod 3) = 981225500 ∧
  g4ProjOrbitCountPaper (GaloisField 2 2) = 488696076899

/-- `thm:f2-deg4` with corrected `G_4` action. -/
def Statement_f2_deg4_fixed : Prop :=
  g4OrbitCountPaper (ZMod 2) = 178216 ∧
    g4NegOrbitCountPaper (ZMod 2) = 467

/-- Corrected one-step relation on the scalar-blind subspace `V_0`. -/
def g4StepV0Paper (F : Type*) [Field F] (α β : V0Space F) : Prop :=
  (∃ c : F, c ≠ 0 ∧ (β : P4c F) = c • (α : P4c F)) ∨
  (∃ π : Equiv.Perm (Fin 4), (β : P4c F) = paperRelabel4 π (α : P4c F)) ∨
  ((β : P4c F) = rev4 (α : P4c F)) ∨
  ((β : P4c F) = (α : P4c F) + s4Coeff F)

/-- Corrected `G_4`-orbit setoid on `V_0`. -/
def g4OrbitSetoidV0Paper (F : Type*) [Field F] : Setoid (V0Space F) :=
  Relation.EqvGen.setoid (g4StepV0Paper F)

/-- Number of projective corrected `G_4`-orbits in `V_0/F s_4`. -/
noncomputable def v0OrbitCountPaper (F : Type*) [Field F] : ℕ :=
  Nat.card { x : Quotient (g4OrbitSetoidV0Paper F) //
    ∃ α : V0Space F, (α : P4c F) ∉ Submodule.span F {s4Coeff F} ∧
      Quotient.mk (g4OrbitSetoidV0Paper F) α = x }

/-- Number of negative corrected `G_4`-orbits in `V_0`. -/
noncomputable def v0NegOrbitCountPaper (F : Type*) [Field F] : ℕ :=
  Nat.card { x : Quotient (g4OrbitSetoidV0Paper F) //
    ∃ α : V0Space F, Quotient.mk (g4OrbitSetoidV0Paper F) α = x ∧
      ¬ IsFZPD4 (α : P4c F) }

/-- `thm:v0-f3` with the corrected projective count. -/
def Statement_v0_f3_fixed : Prop :=
  v0OrbitCountPaper (ZMod 3) = 129 ∧ v0NegOrbitCountPaper (ZMod 3) = 13

/-- `thm:v0-f4` with the corrected projective count. -/
def Statement_v0_f4_fixed : Prop :=
  v0OrbitCountPaper (GaloisField 2 2) = 691 ∧
    v0NegOrbitCountPaper (GaloisField 2 2) = 230

/-! ## Characteristic-two conjugation action and `cor:char2-invariant` -/

/-- The unipotent matrix `g_t = [[1,t],[0,1]]`; in characteristic two it is
its own inverse. -/
def gMat (t : F) : M2 F := !![1, t; 0, 1]

/-- Conjugation `X ↦ P * X * Q` as a linear map of `M₂(F)`. -/
noncomputable def conjLM (P Q : M2 F) : M2 F →ₗ[F] M2 F where
  toFun X := P * X * Q
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- Simultaneous conjugation action `g · φ = φ ∘ (x ↦ P x Q)` on ternary
functionals. -/
noncomputable def conjForm3 (P Q : M2 F) (φ : WGen F 3) : WGen F 3 :=
  φ.compLinearMap (fun _ : Fin 3 => conjLM P Q)

@[simp] lemma conjForm3_apply (P Q : M2 F) (φ : WGen F 3) (x : Fin 3 → M2 F) :
    conjForm3 P Q φ x = φ (fun i => P * x i * Q) := rfl

/-- The base change `V_2 ⊗ F` inside `(M₂(F)^*)^{⊗3}`: functionals vanishing
on all pure tensors of universal-zero triples whose matrix entries lie in
`{0,1}` (the image of `M₂(𝔽₂)`). -/
def V2base (F : Type*) [Field F] : Submodule F (WGen F 3) where
  carrier := {φ | ∀ x : Fin 3 → M2 F,
    (∀ k i j, x k i j = 0 ∨ x k i j = 1) → UniversalZero3 x → φ x = 0}
  add_mem' := by
    intro a b ha hb x hx01 hx
    simp only [MultilinearMap.add_apply, ha x hx01 hx, hb x hx01 hx, add_zero]
  zero_mem' := by
    intro x _ _
    simp only [MultilinearMap.zero_apply]
  smul_mem' := by
    intro c a ha x hx01 hx
    simp only [MultilinearMap.smul_apply, smul_eq_mul, ha x hx01 hx, mul_zero]

@[simp] lemma mem_V2base {φ : WGen F 3} :
    φ ∈ V2base F ↔ ∀ x : Fin 3 → M2 F,
      (∀ k i j, x k i j = 0 ∨ x k i j = 1) → UniversalZero3 x → φ x = 0 :=
  Iff.rfl

/-- `cor:char2-invariant`: for characteristic two and `t ∉ {0,1}`, the
functionals in `V_2 ⊗ F` invariant under conjugation by `g_t` are exactly
those in the word space `W ⊗ F`. -/
def Statement_char2_invariant : Prop :=
  ∀ (F : Type*) [Field F] [CharP F 2] (t : F), t ≠ 0 → t ≠ 1 →
    ∀ v : WGen F 3,
      (v ∈ V2base F ∧ conjForm3 (gMat t) (gMat t) v ∈ V2base F) ↔
        v ∈ WordSpace3 F

/-- `lem:symmetry` with the corrected left relabelling action. -/
def Statement_symmetry_fixed : Prop :=
  ∀ (F : Type*) [Field F] (m : ℕ) (f : Equiv.Perm (Fin m) → F),
    (∀ c : F, c ≠ 0 → (IsFZPDGen (c • f) ↔ IsFZPDGen f)) ∧
    (∀ π : Equiv.Perm (Fin m),
      (IsFZPDGen (fun σ => f (π⁻¹ * σ)) ↔ IsFZPDGen f)) ∧
    (IsFZPDGen (fun σ => f (σ * Fin.revPerm)) ↔ IsFZPDGen f) ∧
    (∀ h : Equiv.Perm (Fin m) → F, IsPI h → (IsFZPDGen (f + h) ↔ IsFZPDGen f))


/-- Corrected `lem:diagonal-slices`.  The literal `Statement_diagonal_slices`
in `FzpdM2Statements` pairs `S i` with the internal word order `Zpd.w i`,
whereas `α` and `Kspace` are in the paper's lexicographic order; the two orders
differ by `lexPos3`.  Machine checks over `F_2` show the literal statement is
false (56 of 63 nonzero forms fail), while this lexicographically reindexed
statement passes all 63 and is the one matching the paper's proof. -/
def Statement_diagonal_slices_fixed : Prop :=
  ∀ (F : Type*) [Field F] (α : P3c F), α ≠ 0 →
    ∀ (lam mu : F) (S : Fin 6 → M2 F),
      (∀ i : Fin 6, traceM (S i) = 0) →
      (∀ x : Fin 3 → M2 F, eval3 α x = 0 →
        lam * traceM (x 0 * x 1 * x 2) + mu * traceM (x 0 * x 2 * x 1) +
          ∑ i : Fin 6, traceM (S i * Zpd.wordEval F (Zpd.w (lexInv3 i)) x) = 0) →
      ∀ (s : Fin 3) (E : M2 F), (E = Zpd.E 0 1 ∨ E = Zpd.E 1 0) →
        ∃ c : F, (fun i : Fin 6 => traceM (S i * E)) - c • α ∈ Kspace F s

end Zpd.FzpdM2
