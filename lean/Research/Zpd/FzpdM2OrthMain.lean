import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Deg3
import Research.Zpd.FzpdM2OrthSetup
import Research.Zpd.FzpdM2OrthTriple
import Research.Zpd.FzpdM2OrthRel

/-!
# `lem:orth-triple`

Proof of `Zpd.FzpdM2.Statement_orth_triple`: a trilinear form on `sl₂(F)`
(char ≠ 2) vanishing on all `g`-orthogonal triples has the form
`g(y,z)U(x)+g(x,z)V(y)+g(x,y)W(z)`.
-/

open Matrix

namespace Zpd.FZPDM2.M8

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperDeg3

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

variable {F : Type*} [Field F]

/-- The diagonal matrix of `g` in the basis `eb0, eb1, eb2`, divided by `2`
(`g(eᵢ,eⱼ) = 2 G0ᵢⱼ` with `G0 = diag(1,1,-1)`). -/
def G0 : Fin 3 → Fin 3 → F
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 2 => -1
  | _, _ => 0

/-- The `u`-coefficients read off from the free entries of a coefficient
array satisfying the relations of `orth_relations`. -/
def cU0 (C : Fin 3 → Fin 3 → Fin 3 → F) : Fin 3 → F
  | 0 => - C 0 2 2
  | 1 => - C 1 2 2
  | _ => C 2 1 1

/-- The `v`-coefficients read off from the free entries. -/
def cV0 (C : Fin 3 → Fin 3 → Fin 3 → F) : Fin 3 → F
  | 0 => - C 2 0 2
  | 1 => - C 2 1 2
  | _ => C 1 2 1

/-- The `w`-coefficients read off from the free entries. -/
def cW0 (C : Fin 3 → Fin 3 → Fin 3 → F) : Fin 3 → F
  | 0 => - C 2 2 0
  | 1 => - C 2 2 1
  | _ => - C 2 2 2 - C 2 1 1 - C 1 2 1

/-- Coefficient formula: once the 18 linear relations of `orth_relations`
hold, all 27 coefficients of `C` are given by the `g`-contraction formula
with the `u, v, w` read off above. -/
lemma coeff_formula (C : Fin 3 → Fin 3 → Fin 3 → F)
    (r0 : C 0 0 0 + C 0 2 2 + C 2 0 2 + C 2 2 0 = 0)
    (r1 : C 0 0 1 + C 2 2 1 = 0)
    (r2 : C 0 0 2 + C 1 2 1 + C 2 1 1 + C 2 2 2 = 0)
    (r3 : C 0 1 0 + C 2 1 2 = 0)
    (r4 : C 0 1 1 + C 0 2 2 = 0)
    (r5 : C 0 1 2 = 0)
    (r6 : C 0 2 0 - C 1 2 1 = 0)
    (r7 : C 0 2 1 = 0)
    (r8 : C 1 0 0 + C 1 2 2 = 0)
    (r9 : C 1 0 1 + C 2 0 2 = 0)
    (r10 : C 1 0 2 = 0)
    (r11 : C 1 1 0 + C 2 2 0 = 0)
    (r12 : C 1 1 1 + C 1 2 2 + C 2 1 2 + C 2 2 1 = 0)
    (r13 : C 1 1 2 + C 1 2 1 + C 2 1 1 + C 2 2 2 = 0)
    (r14 : C 1 2 0 = 0)
    (r15 : C 2 0 0 - C 2 1 1 = 0)
    (r16 : C 2 0 1 = 0)
    (r17 : C 2 1 0 = 0) :
    ∀ i j k : Fin 3,
      C i j k = G0 j k * cU0 C i + G0 i k * cV0 C j + G0 i j * cW0 C k := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    simp only [G0, cU0, cV0, cW0, Fin.reduceFinMk, Fin.reduceEq]
  · -- (0,0,0)
    linear_combination (1) * r0
  · -- (0,0,1)
    linear_combination (1) * r1
  · -- (0,0,2)
    linear_combination (1) * r2
  · -- (0,1,0)
    linear_combination (1) * r3
  · -- (0,1,1)
    linear_combination (1) * r4
  · -- (0,1,2)
    linear_combination (1) * r5
  · -- (0,2,0)
    linear_combination (1) * r6
  · -- (0,2,1)
    linear_combination (1) * r7
  · -- (0,2,2)
    linear_combination 0
  · -- (1,0,0)
    linear_combination (1) * r8
  · -- (1,0,1)
    linear_combination (1) * r9
  · -- (1,0,2)
    linear_combination (1) * r10
  · -- (1,1,0)
    linear_combination (1) * r11
  · -- (1,1,1)
    linear_combination (1) * r12
  · -- (1,1,2)
    linear_combination (1) * r13
  · -- (1,2,0)
    linear_combination (1) * r14
  · -- (1,2,1)
    linear_combination 0
  · -- (1,2,2)
    linear_combination 0
  · -- (2,0,0)
    linear_combination (1) * r15
  · -- (2,0,1)
    linear_combination (1) * r16
  · -- (2,0,2)
    linear_combination 0
  · -- (2,1,0)
    linear_combination (1) * r17
  · -- (2,1,1)
    linear_combination 0
  · -- (2,1,2)
    linear_combination 0
  · -- (2,2,0)
    linear_combination 0
  · -- (2,2,1)
    linear_combination 0
  · -- (2,2,2)
    linear_combination 0

/-- Entry extraction `X ↦ X i j` as a linear functional on `M₂(F)`. -/
def entryLM (i j : Fin 2) : Zpd.M2 F →ₗ[F] F where
  toFun X := X i j
  map_add' X Y := by simp only [Matrix.add_apply]
  map_smul' c X := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]

@[simp] lemma entryLM_apply (i j : Fin 2) (X : Zpd.M2 F) :
    entryLM i j X = X i j := rfl

/-- The three coordinate functionals of `sl₂(F)` in the basis `eb0, eb1, eb2`. -/
noncomputable def coordLM (i : Fin 3) : Sl2 F →ₗ[F] F :=
  match i with
  | 0 => (entryLM 0 0).comp (Submodule.subtype (Sl2 F))
  | 1 => (2 : F)⁻¹ • ((entryLM 0 1).comp (Submodule.subtype (Sl2 F)) +
      (entryLM 1 0).comp (Submodule.subtype (Sl2 F)))
  | _ => (2 : F)⁻¹ • ((entryLM 0 1).comp (Submodule.subtype (Sl2 F)) -
      (entryLM 1 0).comp (Submodule.subtype (Sl2 F)))

@[simp] lemma coordLM_apply (i : Fin 3) (x : Sl2 F) :
    coordLM i x = coords x i := by
  fin_cases i <;>
    simp only [coordLM, coords_zero, coords_one, coords_two, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      entryLM_apply, Submodule.coe_subtype,
      smul_eq_mul, Matrix.add_apply, Matrix.sub_apply, Fin.reduceFinMk,
      Fin.reduceEq]
  all_goals ring

/-- Linear form on `sl₂(F)` with coefficient vector `a` in the basis `eb`. -/
noncomputable def linFormFrom (a : Fin 3 → F) : Sl2 F →ₗ[F] F :=
  ∑ i : Fin 3, a i • coordLM i

lemma linFormFrom_apply (a : Fin 3 → F) (x : Sl2 F) :
    linFormFrom a x = ∑ i : Fin 3, a i * coords x i := by
  rw [linFormFrom, Fin.sum_univ_three]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, coordLM_apply,
    smul_eq_mul, Fin.sum_univ_three]

/-- Coordinates of the basis vectors are the standard basis vectors. -/
lemma coords_eb (h2 : (2 : F) ≠ 0) (i : Fin 3) :
    coords (eb i) = Pi.single i (1 : F) := by
  have h : eb i = linComb (Pi.single i (1 : F)) := by
    fin_cases i <;> simp [eb, linComb, Pi.single, eb0, eb1, eb2]
  rw [h, coords_linComb h2]

/-- The value of `g` on the basis `eb`. -/
lemma sl2g_eb (h2 : (2 : F) ≠ 0) (i j : Fin 3) :
    sl2g (F := F) (eb i) (eb j) = (2 : F) * G0 (F := F) i j := by
  rw [sl2g_coords h2, coords_eb h2, coords_eb h2]
  fin_cases i <;> fin_cases j <;>
    simp only [G0, Pi.single, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk,
      Fin.reduceEq, ite_true, ite_false]
  all_goals norm_num

/-- `lem:orth-triple`. -/
theorem paper_lem_orth_triple : Statement_orth_triple := by
  intro F _ hchar ψ horth
  have h2 : (2 : F) ≠ 0 := by
    intro hz
    exact hchar ((CharP.charP_iff_prime_eq_zero (R := F) Nat.prime_two).mpr hz)
  have hrel := orth_relations h2 ψ horth
  dsimp only at hrel
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
    r15, r16, r17⟩ := hrel
  have hformula := coeff_formula (psiCoeff ψ) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
    r10 r11 r12 r13 r14 r15 r16 r17
  -- the linear forms
  let U : Sl2 F →ₗ[F] F := linFormFrom (fun i => cU0 (psiCoeff ψ) i * (2 : F)⁻¹)
  let V : Sl2 F →ₗ[F] F := linFormFrom (fun j => cV0 (psiCoeff ψ) j * (2 : F)⁻¹)
  let W : Sl2 F →ₗ[F] F := linFormFrom (fun k => cW0 (psiCoeff ψ) k * (2 : F)⁻¹)
  have hmain : ∀ x y z : Sl2 F,
      ψ ![x, y, z] = sl2g y z * U x + sl2g x z * V y + sl2g x y * W z := by
    intro x y z
    rw [psi_expand h2, sl2g_coords h2 y z, sl2g_coords h2 x z,
      sl2g_coords h2 x y]
    simp only [linFormFrom_apply, U, V, W]
    simp only [hformula]
    simp only [G0, Fin.sum_univ_three]
    field_simp
    ring
  refine ⟨U, V, W, hmain, ?_⟩
  intro U' V' W' hUVW
  -- differences of the three linear forms
  have hdiff : ∀ x y z : Sl2 F,
      sl2g y z * (U' x - U x) + sl2g x z * (V' y - V y) +
        sl2g x y * (W' z - W z) = 0 := by
    intro x y z
    have h1 := hUVW x y z
    have hm := hmain x y z
    rw [hm] at h1
    linear_combination -h1
  have hUbasis : ∀ i : Fin 3, U' (eb i) - U (eb i) = 0 := by
    intro i
    fin_cases i
    · have h := hdiff (eb (0 : Fin 3)) (eb (1 : Fin 3)) (eb (1 : Fin 3))
      simp only [sl2g_eb h2, G0] at h
      norm_num at h
      exact h.resolve_left h2
    · have h := hdiff (eb (1 : Fin 3)) (eb (0 : Fin 3)) (eb (0 : Fin 3))
      simp only [sl2g_eb h2, G0] at h
      norm_num at h
      exact h.resolve_left h2
    · have h := hdiff (eb (2 : Fin 3)) (eb (0 : Fin 3)) (eb (0 : Fin 3))
      simp only [sl2g_eb h2, G0] at h
      norm_num at h
      exact h.resolve_left h2
  have hVbasis : ∀ j : Fin 3, V' (eb j) - V (eb j) = 0 := by
    intro j
    fin_cases j
    · have h := hdiff (eb (1 : Fin 3)) (eb (0 : Fin 3)) (eb (1 : Fin 3))
      simp only [sl2g_eb h2, G0] at h
      norm_num at h
      exact h.resolve_left h2
    · have h := hdiff (eb (0 : Fin 3)) (eb (1 : Fin 3)) (eb (0 : Fin 3))
      simp only [sl2g_eb h2, G0] at h
      norm_num at h
      exact h.resolve_left h2
    · have h := hdiff (eb (0 : Fin 3)) (eb (2 : Fin 3)) (eb (0 : Fin 3))
      simp only [sl2g_eb h2, G0] at h
      norm_num at h
      exact h.resolve_left h2
  have hWbasis : ∀ k : Fin 3, W' (eb k) - W (eb k) = 0 := by
    intro k
    fin_cases k
    · have h := hdiff (eb (1 : Fin 3)) (eb (1 : Fin 3)) (eb (0 : Fin 3))
      simp only [sl2g_eb h2, G0] at h
      norm_num at h
      exact h.resolve_left h2
    · have h := hdiff (eb (0 : Fin 3)) (eb (0 : Fin 3)) (eb (1 : Fin 3))
      simp only [sl2g_eb h2, G0] at h
      norm_num at h
      exact h.resolve_left h2
    · have h := hdiff (eb (0 : Fin 3)) (eb (0 : Fin 3)) (eb (2 : Fin 3))
      simp only [sl2g_eb h2, G0] at h
      norm_num at h
      exact h.resolve_left h2
  have hspan : ∀ x : Sl2 F, x = ∑ i : Fin 3, coords x i • eb i := by
    intro x
    rw [Fin.sum_univ_three]
    simp only [eb_zero, eb_one, eb_two]
    exact (eq_linComb_coords h2 x).symm
  have hUeq : U' = U := by
    apply LinearMap.ext
    intro x
    have hx := hspan x
    have hsub : (U' - U) x = 0 := by
      rw [hx, map_sum]
      simp only [map_smul, LinearMap.sub_apply, hUbasis, smul_zero,
        Finset.sum_const_zero]
    simpa only [LinearMap.sub_apply, sub_eq_zero] using hsub
  have hVeq : V' = V := by
    apply LinearMap.ext
    intro y
    have hy := hspan y
    have hsub : (V' - V) y = 0 := by
      rw [hy, map_sum]
      simp only [map_smul, LinearMap.sub_apply, hVbasis, smul_zero,
        Finset.sum_const_zero]
    simpa only [LinearMap.sub_apply, sub_eq_zero] using hsub
  have hWeq : W' = W := by
    apply LinearMap.ext
    intro z
    have hz := hspan z
    have hsub : (W' - W) z = 0 := by
      rw [hz, map_sum]
      simp only [map_smul, LinearMap.sub_apply, hWbasis, smul_zero,
        Finset.sum_const_zero]
    simpa only [LinearMap.sub_apply, sub_eq_zero] using hsub
  exact ⟨hUeq, hVeq, hWeq⟩

end Zpd.FZPDM2.M8
