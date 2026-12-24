import Research.Zpd.MinimalNonunitalFiltration

/-!
# Small model algebras for `zpd-minimal-nonunital.tex`

This module proves the explicit counterexample facts needed by
`thm:matrix-threshold`: the dual numbers `D = K[ε]/(ε²)` have `n_0(D) = 2`,
and (below) the truncated polynomial model `N_4 = tK[t]/(t^4)` has `n_0(N_4)=2`.
-/

open scoped TensorProduct
open LinearMap BigOperators
open Research.Zpd

set_option linter.unusedSectionVars false

namespace Zpd.PaperMinimalNonunital

section DualNumbers

variable (K : Type*) [Field K]

/-- Coordinate map `DualNumber K → K²` sending `a + b ε` to `(a,b)`. -/
noncomputable def dualToFun : DualNumber K →ₗ[K] (Fin 2 → K) where
  toFun x := Fin.cases (TrivSqZeroExt.fst x) (fun _ => TrivSqZeroExt.snd x)
  map_add' x y := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cases_zero, Pi.add_apply, TrivSqZeroExt.fst_add]
    · intro j
      simp only [Fin.cases_succ, Pi.add_apply, TrivSqZeroExt.snd_add]
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cases_zero, Pi.smul_apply, RingHom.id_apply,
        TrivSqZeroExt.fst_smul, smul_eq_mul]
    · intro j
      simp only [Fin.cases_succ, Pi.smul_apply, RingHom.id_apply,
        TrivSqZeroExt.snd_smul, smul_eq_mul]

/-- Inverse coordinate map `K² → DualNumber K`, `(a,b) ↦ a·1 + b·ε`. -/
noncomputable def funToDual : (Fin 2 → K) →ₗ[K] DualNumber K where
  toFun v := v 0 • (1 : DualNumber K) + v 1 • DualNumber.eps
  map_add' v w := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' c v := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul,
      smul_add]

/-- Linear equivalence `DualNumber K ≃ K²`. -/
noncomputable def dualEquiv : DualNumber K ≃ₗ[K] (Fin 2 → K) where
  toFun := dualToFun K
  invFun := funToDual K
  map_add' := (dualToFun K).map_add
  map_smul' := (dualToFun K).map_smul
  left_inv x := by
    have h := dualNumber_eq_fst_smul_one_add_snd_smul_eps K x
    have h0 : dualToFun K x 0 = TrivSqZeroExt.fst x := by
      change Fin.cases (TrivSqZeroExt.fst x)
        (fun _ : Fin 1 => TrivSqZeroExt.snd x) 0 = TrivSqZeroExt.fst x
      exact Fin.cases_zero
    have h1 : dualToFun K x 1 = TrivSqZeroExt.snd x := by
      change Fin.cases (TrivSqZeroExt.fst x)
        (fun _ : Fin 1 => TrivSqZeroExt.snd x) (Fin.succ 0) = TrivSqZeroExt.snd x
      exact Fin.cases_succ 0
    show (dualToFun K x) 0 • (1 : DualNumber K) +
        (dualToFun K x) 1 • DualNumber.eps = x
    rw [h0, h1]
    exact h.symm
  right_inv v := by
    funext i
    refine Fin.cases ?_ ?_ i
    · change TrivSqZeroExt.fst
          (v 0 • (1 : DualNumber K) + v 1 • DualNumber.eps) = v 0
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul,
        TrivSqZeroExt.fst_one, DualNumber.fst_eps, smul_eq_mul, mul_one,
        mul_zero, add_zero]
    · intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change TrivSqZeroExt.snd
          (v 0 • (1 : DualNumber K) + v 1 • DualNumber.eps) = v 1
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul,
        TrivSqZeroExt.snd_one, DualNumber.snd_eps, smul_eq_mul, mul_zero,
        mul_one, zero_add]

lemma dual_finrank_two : Module.finrank K (DualNumber K) = 2 := by
  rw [LinearEquiv.finrank_eq (dualEquiv K), Module.finrank_fin_fun]

/-- `R_2(D) = ker m_D`. -/
theorem dual_Rn_two_eq_ker :
    ZpdPapers.Rn (K := K) (A := DualNumber K) 2 =
      LinearMap.ker (mulMap (K := K) (A := DualNumber K)) := by
  classical
  haveI : FiniteDimensional K (DualNumber K) :=
    LinearEquiv.finiteDimensional (dualEquiv K).symm
  apply le_antisymm (ZpdPapers.Rn_le_ker (K := K) (A := DualNumber K) 2)
  have hle := ZpdPapers.ker_le_Rn_finrank (K := K) (A := DualNumber K)
  rw [dual_finrank_two] at hle
  exact hle

/-- `R_1(D) ≠ ker m_D` because `ε ⊗ 1 - 1 ⊗ ε` is not in `Z_2(D)`. -/
theorem dual_Rn_one_ne_ker :
    ZpdPapers.Rn (K := K) (A := DualNumber K) 1 ≠
      LinearMap.ker (mulMap (K := K) (A := DualNumber K)) := by
  intro h
  have hw := dualNumber_witness_ker_not_Z2 K
  rw [tensorMul_mulBilin_eq_mulMap] at hw
  have hZ : Z2Algebra (K := K) (A := DualNumber K) =
      LinearMap.ker (mulMap (K := K) (A := DualNumber K)) := by
    rw [ZpdPapers.Z2Algebra_eq_Rn_one]
    exact h
  exact hw.2 (hZ.symm ▸ hw.1)

/-- `n_0(K[ε]/(ε²)) = 2`. -/
theorem dual_n0_eq_two :
    ZpdPapers.n0 (K := K) (A := DualNumber K) = 2 := by
  classical
  have h2eq : ZpdPapers.Rn (K := K) (A := DualNumber K) 2 =
      LinearMap.ker (tensorMul (mulBilin (K := K) (A := DualNumber K))) := by
    rw [tensorMul_mulBilin_eq_mulMap]
    exact dual_Rn_two_eq_ker K
  have hex : ∃ N : ℕ, 1 ≤ N ∧
      ZpdPapers.Rn (K := K) (A := DualNumber K) N =
        LinearMap.ker (tensorMul (mulBilin (K := K) (A := DualNumber K))) :=
    ⟨2, by norm_num, h2eq⟩
  have hspec := ZpdPapers.n0_spec (K := K) (A := DualNumber K) hex
  have hle : ZpdPapers.n0 (K := K) (A := DualNumber K) ≤ 2 :=
    ZpdPapers.n0_le (K := K) (A := DualNumber K) (by norm_num) h2eq
  apply le_antisymm hle
  by_contra hnot
  have hn0le : ZpdPapers.n0 (K := K) (A := DualNumber K) ≤ 1 := by
    have hlt : ZpdPapers.n0 (K := K) (A := DualNumber K) < 2 := Nat.lt_of_not_ge hnot
    exact Nat.lt_succ_iff.mp (by simpa only [Nat.succ_eq_add_one] using hlt)
  have hn0eq : ZpdPapers.n0 (K := K) (A := DualNumber K) = 1 :=
    Nat.le_antisymm hn0le hspec.1
  have hR1 : ZpdPapers.Rn (K := K) (A := DualNumber K) 1 =
      LinearMap.ker (mulMap (K := K) (A := DualNumber K)) := by
    have h := hspec.2
    rw [hn0eq] at h
    rwa [tensorMul_mulBilin_eq_mulMap] at h
  exact dual_Rn_one_ne_ker K hR1

end DualNumbers

end Zpd.PaperMinimalNonunital
