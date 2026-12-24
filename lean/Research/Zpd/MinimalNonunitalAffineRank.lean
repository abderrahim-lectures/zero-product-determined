import Research.Zpd.MinimalNonunitalFiltration
import Research.Zpd.MinimalNonunitalMatrixSpace

/-!
# The affine-rank lower bound `thm:affine-rank`

This module proves the consequence of the de Seguins Pazzis/Rubei affine
rank theorem used in `zpd-minimal-nonunital.tex`:
if a finite-dimensional associative `K`-algebra satisfies `n_0(A) ≥ k`,
then `dim_K A² ≥ C(k+1,2) - 1`, where `A² = range m_A`.
-/

open scoped TensorProduct
open LinearMap BigOperators
open Research.Zpd ZpdPapers

set_option linter.unusedSectionVars false

namespace Zpd.PaperMinimalNonunital

section AffineRank

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

lemma n0_le_max_one_finrank [FiniteDimensional K A] :
    ZpdPapers.n0 (K := K) (A := A) ≤ max 1 (Module.finrank K A) := by
  classical
  let D := max 1 (Module.finrank K A)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hR : ZpdPapers.Rn (K := K) (A := A) D =
      LinearMap.ker (tensorMul (mulBilin (K := K) (A := A))) := by
    rw [tensorMul_mulBilin_eq_mulMap]
    apply le_antisymm (ZpdPapers.Rn_le_ker (K := K) (A := A) D)
    intro z hz
    have hz' := ZpdPapers.ker_le_Rn_finrank (K := K) (A := A) hz
    exact ZpdPapers.Rn_mono (le_max_right 1 _) hz'
  exact ZpdPapers.n0_le (K := K) (A := A) hD1 hR

lemma le_finrank_of_two_le_le_n0 [FiniteDimensional K A] {k : ℕ}
    (hk : 2 ≤ k) (hn0 : k ≤ ZpdPapers.n0 (K := K) (A := A)) :
    k ≤ Module.finrank K A := by
  have hmax := n0_le_max_one_finrank (K := K) (A := A)
  have h2max : 2 ≤ max 1 (Module.finrank K A) :=
    le_trans hk (le_trans hn0 hmax)
  have hd2 : 2 ≤ Module.finrank K A := by
    by_contra hnot
    have hlt : Module.finrank K A < 2 := Nat.lt_of_not_ge hnot
    have hdle : Module.finrank K A ≤ 1 :=
      Nat.lt_succ_iff.mp (by simpa only [Nat.succ_eq_add_one] using hlt)
    have hmaxle : max 1 (Module.finrank K A) ≤ 1 := max_le le_rfl hdle
    exact absurd (le_trans h2max hmaxle) (by norm_num : ¬ (2 : ℕ) ≤ 1)
  have hd1 : 1 ≤ Module.finrank K A := le_trans (Nat.le_succ 1) hd2
  have hmax_eq : max 1 (Module.finrank K A) = Module.finrank K A :=
    max_eq_right hd1
  exact le_trans hn0 (le_trans hmax (le_of_eq hmax_eq))

/-- Theorem `thm:affine-rank`: `n_0(A) ≥ k` forces `dim A² ≥ C(k+1,2)-1`
for `A² = range m_A`. -/
theorem affine_rank_lower_bound [FiniteDimensional K A] {k : ℕ}
    (hk : 2 ≤ k) (hn0 : k ≤ ZpdPapers.n0 (K := K) (A := A)) :
    Nat.choose (k + 1) 2 - 1 ≤
      Module.finrank K (LinearMap.range (mulMap (K := K) (A := A))) := by
  classical
  let d := Module.finrank K A
  let b : Module.Basis (Fin d) K A := Module.finBasis K A
  let e : A ⊗[K] A ≃ₗ[K] Matrix (Fin d) (Fin d) K :=
    ZpdPapers.TwoStep.tensorToMatrix (K := K) (W := A) b
  let Ksub : Submodule K (A ⊗[K] A) :=
    LinearMap.ker (mulMap (K := K) (A := A))
  let Rsub : Submodule K (A ⊗[K] A) :=
    ZpdPapers.Rn (K := K) (A := A) (k - 1)
  have hk1 : 1 ≤ k - 1 := by
    simpa using Nat.sub_le_sub_right hk 1
  have hRle : Rsub ≤ Ksub := ZpdPapers.Rn_le_ker (K := K) (A := A) (k - 1)
  have hRne : Rsub ≠ Ksub := by
    intro heq
    have hle : ZpdPapers.n0 (K := K) (A := A) ≤ k - 1 :=
      (ZpdPapers.Rn_eq_ker_iff_n0_le_fin (K := K) (A := A)
        (n := k - 1) hk1).mp heq
    have hkc : k ≤ k - 1 := le_trans hn0 hle
    have hltk : k - 1 < k :=
      Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hk) Nat.one_pos
    exact (Nat.not_le_of_gt hltk) hkc
  have hRlt : Rsub < Ksub := lt_of_le_of_ne hRle hRne
  have hnotle : ¬ Ksub ≤ Rsub := not_le_of_gt hRlt
  have hexz : ∃ z, z ∈ Ksub ∧ z ∉ Rsub := by
    by_contra h
    apply hnotle
    intro z hz
    by_contra hzR
    exact h ⟨z, hz, hzR⟩
  obtain ⟨z, hzK, hzR⟩ := hexz
  obtain ⟨f, hfz, hfmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (p := Rsub) hzR
      (inferInstance : Module.Projective K ((A ⊗[K] A) ⧸ Rsub))
  have hfR : ∀ r ∈ Rsub, f r = 0 := by
    intro r hr
    have hmem : f r ∈ Submodule.map f Rsub :=
      Submodule.mem_map.mpr ⟨r, hr, rfl⟩
    rw [hfmap] at hmem
    exact (Submodule.mem_bot K).mp hmem
  let lam : Ksub →ₗ[K] K := f.comp Ksub.subtype
  let H : Submodule K Ksub := LinearMap.ker lam
  let v0 : Ksub := ⟨z, hzK⟩
  have hlamv : lam v0 ≠ 0 := by
    simpa only [lam, v0, LinearMap.comp_apply, Submodule.coe_subtype] using hfz
  have hlam_range_top : LinearMap.range lam = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    have hne : LinearMap.range lam ≠ ⊥ := by
      intro hbot
      apply hlamv
      have hmem : lam v0 ∈ LinearMap.range lam := ⟨v0, rfl⟩
      rw [hbot] at hmem
      exact (Submodule.mem_bot K).mp hmem
    obtain ⟨y, hy, hyne⟩ : ∃ y ∈ LinearMap.range lam, y ≠ 0 := by
      by_contra h
      apply hne
      rw [Submodule.eq_bot_iff]
      intro y hy
      by_contra hy0
      exact h ⟨y, hy, hy0⟩
    obtain ⟨w, hw⟩ := hy
    have hw0 : lam w ≠ 0 := by
      rw [hw]
      exact hyne
    have hc : c = (c * (lam w)⁻¹) • lam w := by
      rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
    rw [hc]
    exact Submodule.smul_mem _ _ ⟨w, rfl⟩
  have hlam_fin : Module.finrank K (LinearMap.range lam) = 1 := by
    rw [hlam_range_top]
    rw [(Submodule.topEquiv (R := K) (M := K)).finrank_eq, Module.finrank_self]
  have hlam_null := LinearMap.finrank_range_add_finrank_ker lam
  have hHdim : 1 + Module.finrank K H = Module.finrank K Ksub := by
    simpa only [hlam_fin, H] using hlam_null
  -- The affine matrix subspace `e z + e(H)`.
  let U : Submodule K (Matrix (Fin d) (Fin d) K) :=
    (H.map Ksub.subtype).map e.toLinearMap
  let S : AffineSubspace K (Matrix (Fin d) (Fin d) K) :=
    AffineSubspace.mk' (e z) U
  have hSne : (S : Set (Matrix (Fin d) (Fin d) K)).Nonempty := by
    refine ⟨e z, ?_⟩
    change e z ∈ AffineSubspace.mk' (e z) U
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_self]
    exact U.zero_mem
  have hSrank : ∀ M ∈ S, k ≤ Matrix.rank M := by
    intro M hM
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hM
    obtain ⟨t, htU, hte⟩ := Submodule.mem_map.mp hM
    obtain ⟨hK, hKH, hKt⟩ := Submodule.mem_map.mp htU
    -- `M = e (z + hK)`.
    have hM_eq : M = e (z + (hK : A ⊗[K] A)) := by
      have hte' : e (hK : A ⊗[K] A) = M - e z := by
        change e (Ksub.subtype hK) = M - e z
        rw [hKt]
        exact hte
      rw [map_add, hte']
      abel
    have hwK : z + (hK : A ⊗[K] A) ∈ Ksub :=
      Ksub.add_mem hzK hK.2
    have hf_hK : f (hK : A ⊗[K] A) = 0 := by
      have hlam0 : lam hK = 0 := by
        have hh : hK ∈ H := hKH
        exact hh
      simpa only [lam, LinearMap.comp_apply, Submodule.coe_subtype] using hlam0
    have hfw : f (z + (hK : A ⊗[K] A)) ≠ 0 := by
      rw [map_add, hf_hK, add_zero]
      exact hfz
    by_contra hnotrank
    have hrank_le : Matrix.rank M ≤ k - 1 :=
      Nat.le_sub_one_of_lt (Nat.lt_of_not_ge hnotrank)
    have hrank_t : ((ZpdPapers.TwoStep.tensorToMatrix b)
        (z + (hK : A ⊗[K] A))).rank ≤ k - 1 := by
      change (e (z + (hK : A ⊗[K] A))).rank ≤ k - 1
      rw [← hM_eq]
      exact hrank_le
    obtain ⟨m, hm, a, c, hwsum⟩ :=
      ZpdPapers.TwoStep.tensor_eq_sum_simple_of_rank_le (K := K) (W := A)
        b hrank_t
    have hprod : (∑ i : Fin m, a i * c i) = 0 := by
      have hz0 : mulMap (K := K) (A := A) (z + (hK : A ⊗[K] A)) = 0 := hwK
      rw [hwsum, map_sum] at hz0
      simpa only [mulMap_tmul] using hz0
    have hwR : z + (hK : A ⊗[K] A) ∈ Rsub := by
      have hmem := ZpdPapers.mem_Rn_of_sum (K := K) (A := A)
        a c (by simpa only [Fintype.card_fin] using hm) hprod
      rwa [← hwsum] at hmem
    exact hfw (hfR _ hwR)
  have hkd : k ≤ d := le_finrank_of_two_le_le_n0 (K := K) (A := A) hk hn0
  have hRubei := ZpdMinimalRubei.rubei_affine_rank_upper (K := K)
    (m := d) (n := d) (s := k) (le_min hkd hkd) S hSne hSrank
  have hdir : S.direction = U := AffineSubspace.direction_mk' (e z) U
  have hUfin : Module.finrank K U = Module.finrank K H := by
    have h1 : Module.finrank K ((H.map Ksub.subtype).map e.toLinearMap) =
        Module.finrank K (H.map Ksub.subtype) :=
      LinearEquiv.finrank_map_eq e (H.map Ksub.subtype)
    have h2 : Module.finrank K (H.map Ksub.subtype) = Module.finrank K H :=
      Submodule.finrank_map_subtype_eq Ksub H
    exact h1.trans h2
  have hHbound : Module.finrank K H ≤ d * d - Nat.choose (k + 1) 2 := by
    rw [← hUfin]
    rw [← hdir]
    exact hRubei
  -- Rank-nullity for `m_A` and for `lam`.
  have hmul_null := LinearMap.finrank_range_add_finrank_ker (mulMap (K := K) (A := A))
  have htensor_fin : Module.finrank K (A ⊗[K] A) = d * d := by
    simpa only [d] using (Module.finrank_tensorProduct (R := K) (S := K)
      (M := A) (M' := A))
  let r := Module.finrank K (LinearMap.range (mulMap (K := K) (A := A)))
  have hrKsub : r + Module.finrank K Ksub = d * d := by
    have := hmul_null.trans htensor_fin
    simpa only [r, Ksub, add_comm] using this
  have hEq : r + Module.finrank K H + 1 = d * d := by
    rw [← hHdim] at hrKsub
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrKsub
  -- Arithmetic: `C ≤ d²` and the subtraction inequality.
  have hd2 : 2 ≤ d := le_trans hk hkd
  have hd1 : 1 ≤ d := le_trans (Nat.le_succ 1) hd2
  have hchoose_d : Nat.choose (d + 1) 2 ≤ d * d := by
    rw [Nat.choose_two_right]
    have hsub : d + 1 - 1 = d := Nat.add_sub_cancel d 1
    rw [hsub, Nat.mul_comm (d + 1) d]
    rw [Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 2)]
    have hle : d + 1 ≤ 2 * d := by
      have := Nat.add_le_add_left hd1 d
      simpa only [two_mul] using this
    have hm := Nat.mul_le_mul_left d hle
    have hm' : d * (2 * d) = 2 * (d * d) := by ring
    rw [hm'] at hm
    exact le_trans hm (Nat.le_succ _)
  have hC_le_dd : Nat.choose (k + 1) 2 ≤ d * d :=
    le_trans (Nat.choose_le_choose 2 (Nat.succ_le_succ hkd)) hchoose_d
  have hCh : Nat.choose (k + 1) 2 + Module.finrank K H ≤ d * d := by
    have := Nat.add_le_of_le_sub hC_le_dd hHbound
    rwa [Nat.add_comm] at this
  have hEq' : (r + 1) + Module.finrank K H = d * d := by
    rw [Nat.add_right_comm]
    exact hEq
  have hCle : Nat.choose (k + 1) 2 ≤ r + 1 := by
    have hle : Nat.choose (k + 1) 2 + Module.finrank K H ≤
        (r + 1) + Module.finrank K H := by
      rw [hEq']
      exact hCh
    exact (Nat.add_le_add_iff_right).mp hle
  exact (Nat.sub_le_iff_le_add).mpr hCle

end AffineRank

end Zpd.PaperMinimalNonunital

namespace Zpd.PaperMinimalNonunital

section CounterexampleSmallDim

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]

/-- Partial data for `thm:general-bounds`: a counterexample of dimension at
most `7` has `n_0(A) = 3` and `dim_K A² ≥ 5`. -/
theorem counterexample_dim_le_seven_data
    (hnot : ¬ IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) A))
    (hdim : Module.finrank K A ≤ 7) :
    ZpdPapers.n0 (K := K) (A := A) = 3 ∧
      5 ≤ Module.finrank K (LinearMap.range (mulMap (K := K) (A := A))) := by
  classical
  let r := Module.finrank K (LinearMap.range (mulMap (K := K) (A := A)))
  have hr_le : r ≤ Module.finrank K A := by
    simpa only [r] using (Submodule.finrank_le (LinearMap.range (mulMap (K := K) (A := A))))
  have hR2ne : ZpdPapers.Rn (K := K) (A := A) 2 ≠
      LinearMap.ker (mulMap (K := K) (A := A)) := by
    intro hR
    exact hnot ((ZpdPapers.matrix_isZPD_iff (K := K) (A := A) 2 (by norm_num)).mpr hR)
  have hn0_ge3 : 3 ≤ ZpdPapers.n0 (K := K) (A := A) := by
    by_contra hnot3
    have hlt : ZpdPapers.n0 (K := K) (A := A) < 3 := Nat.lt_of_not_ge hnot3
    have hle2 : ZpdPapers.n0 (K := K) (A := A) ≤ 2 :=
      Nat.lt_succ_iff.mp (by simpa only [Nat.succ_eq_add_one] using hlt)
    exact hR2ne ((ZpdPapers.Rn_eq_ker_iff_n0_le_fin (K := K) (A := A)
      (n := 2) (by norm_num)).mpr hle2)
  have hn0_not4 : ¬ 4 ≤ ZpdPapers.n0 (K := K) (A := A) := by
    intro h4
    have h9 := affine_rank_lower_bound (K := K) (A := A)
      (by norm_num : 2 ≤ 4) h4
    have hchoose : ((4 + 1).choose 2 - 1 : ℕ) = 9 := by
      rw [Nat.choose_two_right]
    rw [hchoose] at h9
    have hle79 : (9 : ℕ) ≤ 7 := by
      calc (9 : ℕ) ≤ r := by simpa only [r] using h9
        _ ≤ Module.finrank K A := hr_le
        _ ≤ 7 := hdim
    exact absurd hle79 (by norm_num)
  have hn0_le3 : ZpdPapers.n0 (K := K) (A := A) ≤ 3 := by
    have hlt : ZpdPapers.n0 (K := K) (A := A) < 4 := Nat.lt_of_not_ge hn0_not4
    simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_iff.mp hlt
  have hn0_eq3 : ZpdPapers.n0 (K := K) (A := A) = 3 :=
    le_antisymm hn0_le3 hn0_ge3
  have h5 := affine_rank_lower_bound (K := K) (A := A)
    (by norm_num : 2 ≤ 3) (by rw [hn0_eq3])
  refine ⟨hn0_eq3, ?_⟩
  have hchoose : ((3 + 1).choose 2 - 1 : ℕ) = 5 := by
    rw [Nat.choose_two_right]
  rw [hchoose] at h5
  simpa only [r] using h5

end CounterexampleSmallDim

end Zpd.PaperMinimalNonunital
