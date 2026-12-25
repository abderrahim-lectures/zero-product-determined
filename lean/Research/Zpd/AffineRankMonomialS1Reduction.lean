import Research.Zpd.AffineRankMonomialS1Toeplitz
import Research.Zpd.AffineRankMonomialS2Final
import Research.Zpd.AffineRankMonomialVOne
import Research.Zpd.AffineRankMonomialCodim2Proof

set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Matrix
open scoped BigOperators Matrix

namespace ZpdAffineRank
namespace Monomial

open ZpdAffineRank.MonomialS2

/-! ## Coordinate normalisation for a stratum-one fibre -/

/-- Given a nonzero value `b` outside the one-dimensional border image `W`,
there are coordinate functionals `α₁, α₂, α₃` on `F₂³` with `α₁ b = 1`,
`α₂ b = 0`, `α₁, α₂` vanishing on `W`, `α₃` nonzero on `W`, and the three
coordinates jointly injective. -/
theorem exists_s1_coords
    (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2)
    (hdim : Module.finrank F2 (LinearMap.range (borderRestrict π)) = 1)
    (hbW : b ∉ LinearMap.range (borderRestrict π)) :
    ∃ α1 α2 α3 : Module.Dual F2 (Fin 3 → F2),
      α1 b = 1 ∧ α2 b = 0 ∧
      (∀ x ∈ LinearMap.range (borderRestrict π), α1 x = 0 ∧ α2 x = 0) ∧
      (∃ x ∈ LinearMap.range (borderRestrict π), α3 x = 1) ∧
      α2 ≠ 0 ∧
      (∀ x : Fin 3 → F2, α1 x = 0 → α2 x = 0 → α3 x = 0 → x = 0) := by
  let W : Submodule F2 (Fin 3 → F2) := LinearMap.range (borderRestrict π)
  have hdimW : Module.finrank F2 W = 1 := hdim
  have hWne : W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdimW
    exact Nat.zero_ne_one hdimW
  obtain ⟨w0, hw0W, hw0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hspanW : Submodule.span F2 ({w0} : Set (Fin 3 → F2)) = W := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (by
        intro x hx
        rcases hx with rfl
        exact hw0W)
    · rw [finrank_span_singleton hw0ne, hdim]
  have hbsp : b ∉ Submodule.span F2 ({w0} : Set (Fin 3 → F2)) := by
    rwa [hspanW]
  obtain ⟨f1, hf1b, hf1ker⟩ :=
    Submodule.exists_le_ker_of_notMem (p := Submodule.span F2 ({w0} : Set (Fin 3 → F2)))
      (v := b) hbsp
  let α1 : Module.Dual F2 (Fin 3 → F2) := (f1 b)⁻¹ • f1
  have hα1b : α1 b = 1 := by
    change ((f1 b)⁻¹ • f1) b = 1
    rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf1b]
  have hw0_span : w0 ∈ Submodule.span F2 ({w0} : Set (Fin 3 → F2)) :=
    Submodule.mem_span_singleton.mpr ⟨1, one_smul F2 w0⟩
  have hf1w0 : f1 w0 = 0 := by
    have hmem : w0 ∈ LinearMap.ker f1 := hf1ker hw0_span
    exact hmem
  have hα1w0 : α1 w0 = 0 := by
    change ((f1 b)⁻¹ • f1) w0 = 0
    rw [LinearMap.smul_apply, smul_eq_mul, hf1w0, mul_zero]
  -- linear independence of `w0` and `b`
  have hli : ∀ c0 c1 : F2, c0 • w0 + c1 • b = 0 → c0 = 0 ∧ c1 = 0 := by
    intro c0 c1 h
    rcases S1.f2_eq_zero_or_one c1 with hc1 | hc1
    · have hc0 : c0 = 0 := by
        rw [hc1, zero_smul, add_zero] at h
        exact (smul_eq_zero.mp h).resolve_right hw0ne
      exact ⟨hc0, hc1⟩
    · exfalso
      apply hbsp
      apply Submodule.mem_span_singleton.mpr
      refine ⟨-c0, ?_⟩
      have hb_eq : b = -(c0 • w0) := by
        rw [hc1, one_smul] at h
        exact eq_neg_of_add_eq_zero_left (by rwa [add_comm] at h)
      rw [neg_smul, hb_eq]
  have hP2fin : Module.finrank F2
      (Submodule.span F2 ({w0, b} : Set (Fin 3 → F2))) = 2 :=
    finrank_span_pair_eq_two hli
  have hP2ne : Submodule.span F2 ({w0, b} : Set (Fin 3 → F2)) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, Module.finrank_fin_fun] at hP2fin
    exact (by norm_num : (3 : ℕ) ≠ 2) hP2fin
  have hP2lt : Submodule.span F2 ({w0, b} : Set (Fin 3 → F2)) < ⊤ :=
    lt_top_iff_ne_top.mpr hP2ne
  obtain ⟨α2, hα2ne, hα2ker⟩ :=
    Submodule.exists_le_ker_of_lt_top (Submodule.span F2 ({w0, b} : Set (Fin 3 → F2))) hP2lt
  have hmemb : b ∈ Submodule.span F2 ({w0, b} : Set (Fin 3 → F2)) :=
    Submodule.mem_span_pair.mpr ⟨0, 1, by rw [zero_smul, zero_add, one_smul]⟩
  have hmemw0 : w0 ∈ Submodule.span F2 ({w0, b} : Set (Fin 3 → F2)) :=
    Submodule.mem_span_pair.mpr ⟨1, 0, by rw [one_smul, zero_smul, add_zero]⟩
  have hα2b : α2 b = 0 := by
    have h := hα2ker hmemb
    exact h
  have hα2w0 : α2 w0 = 0 := by
    have h := hα2ker hmemw0
    exact h
  obtain ⟨α3, hα3w0⟩ := Module.Projective.exists_dual_eq_one (V := Fin 3 → F2) F2 hw0ne
  have hWvanish : ∀ x ∈ W, α1 x = 0 ∧ α2 x = 0 := by
    intro x hx
    rw [← hspanW] at hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    constructor
    · rw [map_smul, hα1w0, smul_zero]
    · rw [map_smul, hα2w0, smul_zero]
  have hW3 : ∃ x ∈ W, α3 x = 1 := ⟨w0, hw0W, hα3w0⟩
  have hker2 : LinearMap.ker α2 = Submodule.span F2 ({w0, b} : Set (Fin 3 → F2)) := by
    have hrange_ne : LinearMap.range α2 ≠ ⊥ := by
      intro hbot
      apply hα2ne
      apply LinearMap.ext
      intro x
      have hmem : α2 x ∈ LinearMap.range α2 := ⟨x, rfl⟩
      rw [hbot] at hmem
      exact hmem
    have hpos : 1 ≤ Module.finrank F2 (LinearMap.range α2) :=
      Submodule.one_le_finrank_iff.mpr hrange_ne
    have hle1 : Module.finrank F2 (LinearMap.range α2) ≤ 1 := by
      have hle : LinearMap.range α2 ≤ (⊤ : Submodule F2 F2) := le_top
      have hmono := Submodule.finrank_mono hle
      have htop : Module.finrank F2 (⊤ : Submodule F2 F2) = 1 := by
        rw [finrank_top, Module.finrank_self]
      rwa [htop] at hmono
    have hfr : Module.finrank F2 (LinearMap.range α2) = 1 :=
      le_antisymm hle1 hpos
    have hrn := LinearMap.finrank_range_add_finrank_ker α2
    rw [hfr, Module.finrank_fin_fun] at hrn
    have hkerdim : Module.finrank F2 (LinearMap.ker α2) = 2 := by
      have h2 : 1 + Module.finrank F2 (LinearMap.ker α2) = 1 + 2 := hrn
      exact Nat.add_left_cancel h2
    have hfin : Module.finrank F2 (Submodule.span F2 ({w0, b} : Set (Fin 3 → F2))) =
        Module.finrank F2 (LinearMap.ker α2) := by
      rw [hP2fin, hkerdim]
    exact (Submodule.eq_of_le_of_finrank_eq hα2ker hfin).symm
  have hinj : ∀ x : Fin 3 → F2, α1 x = 0 → α2 x = 0 → α3 x = 0 → x = 0 := by
    intro x h1 h2 h3
    have hxker : x ∈ LinearMap.ker α2 := h2
    rw [hker2] at hxker
    rcases Submodule.mem_span_pair.mp hxker with ⟨c0, c1, hx⟩
    have hc1 : c1 = 0 := by
      have h := congrArg α1 hx
      simp only [map_add, map_smul, hα1w0, hα1b, h1, smul_eq_mul,
        mul_zero, mul_one, zero_add, add_zero] at h
      exact h
    have hc0 : c0 = 0 := by
      have h := congrArg α3 hx
      simp only [map_add, map_smul, hα3w0, hc1, h3, smul_eq_mul,
        mul_zero, mul_one, zero_add, add_zero, zero_smul] at h
      exact h
    rw [hc0, hc1] at hx
    rw [← hx]
    simp only [zero_smul, add_zero]
  exact ⟨α1, α2, α3, hα1b, hα2b, hWvanish, hW3, hα2ne, hinj⟩

/-! ## A rank-one coordinate matrix with prescribed nonzero value -/

/-- Every nonzero functional on the border space has value `1` on a rank-one
coordinate matrix. -/
lemma exists_rank_one_border_of_ne_zero
    (β : borderU F2 →ₗ[F2] F2) (hβ : β ≠ 0) :
    ∃ E : borderU F2, E.1.rank ≤ 1 ∧ β E = 1 := by
  have hsome : ∃ B0 : borderU F2, β B0 ≠ 0 := by
    by_contra h
    apply hβ
    apply LinearMap.ext
    intro B
    by_contra hB
    exact h ⟨B, hB⟩
  obtain ⟨B0, hB0ne⟩ := hsome
  let Eij : (i j : Fin 7) → (¬ (i.val < 5 ∧ j.val < 5)) → borderU F2 :=
    fun i j h => ⟨Matrix.single i j (1 : F2), single_mem_borderU h⟩
  have hmat : B0.1 =
      ∑ i : Fin 7, ∑ j : Fin 7, B0.1 i j • Matrix.single i j (1 : F2) := by
    calc B0.1 = ∑ i : Fin 7, ∑ j : Fin 7, Matrix.single i j (B0.1 i j) :=
          Matrix.matrix_eq_sum_single B0.1
      _ = ∑ i : Fin 7, ∑ j : Fin 7, B0.1 i j • Matrix.single i j (1 : F2) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact single_smul_one_gen i j (B0.1 i j)
  have hsum : B0 = ∑ i : Fin 7, ∑ j : Fin 7,
      if h : i.val < 5 ∧ j.val < 5 then 0 else B0.1 i j • Eij i j h := by
    apply Subtype.ext
    change B0.1 = (∑ i : Fin 7, ∑ j : Fin 7,
      if h : i.val < 5 ∧ j.val < 5 then 0 else B0.1 i j • Eij i j h).1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_mk,
      ZeroMemClass.coe_zero, add_zero]
    conv_lhs => rw [hmat]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i.val < 5 ∧ j.val < 5
    · rw [dif_pos h]
      have hzero : B0.1 i j = 0 := by
        have hb := (mem_borderU B0.1).mp B0.2
        exact hb ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
      rw [hzero, zero_smul]
      simp only [ZeroMemClass.coe_zero]
    · rw [dif_neg h]
      simp only [Submodule.coe_smul, Submodule.coe_mk]
      rfl
  have hβsum : β B0 = ∑ i : Fin 7, ∑ j : Fin 7,
      if h : i.val < 5 ∧ j.val < 5 then 0 else B0.1 i j • β (Eij i j h) := by
    calc β B0 = β (∑ i : Fin 7, ∑ j : Fin 7,
        if h : i.val < 5 ∧ j.val < 5 then 0 else B0.1 i j • Eij i j h) :=
          congrArg β hsum
      _ = ∑ i : Fin 7, ∑ j : Fin 7,
          if h : i.val < 5 ∧ j.val < 5 then 0 else B0.1 i j • β (Eij i j h) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : i.val < 5 ∧ j.val < 5
          · rw [dif_pos h, dif_pos h, map_zero]
          · rw [dif_neg h, dif_neg h, map_smul, smul_eq_mul]
  have hsumne : (∑ i : Fin 7, ∑ j : Fin 7,
      if h : i.val < 5 ∧ j.val < 5 then 0 else B0.1 i j • β (Eij i j h)) ≠ 0 := by
    intro hzero
    apply hB0ne
    rw [hβsum, hzero]
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have hnot : ¬ (i.val < 5 ∧ j.val < 5) := by
    intro h
    rw [dif_pos h] at hj
    exact hj rfl
  rw [dif_neg hnot] at hj
  refine ⟨Eij i j hnot, ?_, ?_⟩
  · change (Matrix.single i j (1 : F2)).rank ≤ 1
    rw [rank_single_one_gen]
  · have hβE : β (Eij i j hnot) ≠ 0 := by
      intro hzero
      rw [hzero, smul_zero] at hj
      exact hj rfl
    rcases S1.f2_eq_zero_or_one (β (Eij i j hnot)) with h | h
    · exact absurd h hβE
    · exact h

/-! ## Completion and border decompositions -/

lemma completionInV_eq_add_border (C : KSpace F2) (Φ : Mat52 F2) (Ψ : Mat25 F2) :
    kspaceInVmon C +
      borderCombinedInV (C.1 * Φ) (Ψ * C.1) (Ψ * (C.1 * Φ)) =
    completionInV C Φ Ψ := by
  apply Subtype.ext
  rw [Submodule.coe_add, kspaceInVmon_apply_val, borderCombinedInV_val,
    completionInV_val, completionMat, blockMat_eq_emb5_add C.1]

lemma borderInVmon_eq_combined (B : borderU F2) :
    borderInVmon B = borderCombinedInV
      (fun i j => (B : Mat7 F2) (fin5to7 i) (fin2to7 j))
      (fun i j => (B : Mat7 F2) (fin2to7 i) (fin5to7 j))
      (fun i j => (B : Mat7 F2) (fin2to7 i) (fin2to7 j)) := by
  obtain ⟨M, hM⟩ := B
  change borderInVmon ⟨M, hM⟩ = borderCombinedInV
      (fun i j => M (fin5to7 i) (fin2to7 j))
      (fun i j => M (fin2to7 i) (fin5to7 j))
      (fun i j => M (fin2to7 i) (fin2to7 j))
  apply Subtype.ext
  have hb : (borderInVmon ⟨M, hM⟩ : Mat7 F2) = M := rfl
  rw [hb]
  have hc : (borderCombinedInV
      (fun i j => M (fin5to7 i) (fin2to7 j))
      (fun i j => M (fin2to7 i) (fin5to7 j))
      (fun i j => M (fin2to7 i) (fin2to7 j)) : Mat7 F2) =
      blockMat 0
      (fun i j => M (fin5to7 i) (fin2to7 j))
      (fun i j => M (fin2to7 i) (fin5to7 j))
      (fun i j => M (fin2to7 i) (fin2to7 j)) := borderCombinedInV_val _ _ _
  rw [hc]
  symm
  funext i j
  by_cases hi : i.val < 5
  · have hi_eq : i = fin5to7 ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hi_eq]
    by_cases hj : j.val < 5
    · have hj_eq : j = fin5to7 ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hj_eq]
      exact (blockMat_apply_11 (K := F2) 0
        (fun i j => M (fin5to7 i) (fin2to7 j))
        (fun i j => M (fin2to7 i) (fin5to7 j))
        (fun i j => M (fin2to7 i) (fin2to7 j))
        ⟨i.val, hi⟩ ⟨j.val, hj⟩).trans
        ((mem_borderU M).mp hM ⟨i.val, hi⟩ ⟨j.val, hj⟩).symm
    · let j2 : Fin 2 := ⟨j.val - 5, fin7_sub5_lt2 (Nat.le_of_not_gt hj)⟩
      have hj_eq : j = fin2to7 j2 := by
        apply Fin.ext
        simp only [fin2to7_val, j2]
        exact (Nat.sub_add_cancel (Nat.le_of_not_gt hj)).symm
      rw [hj_eq]
      exact blockMat_apply_12 (K := F2) 0
        (fun i j => M (fin5to7 i) (fin2to7 j))
        (fun i j => M (fin2to7 i) (fin5to7 j))
        (fun i j => M (fin2to7 i) (fin2to7 j))
        ⟨i.val, hi⟩ j2
  · let i2 : Fin 2 := ⟨i.val - 5, fin7_sub5_lt2 (Nat.le_of_not_gt hi)⟩
    have hi_eq : i = fin2to7 i2 := by
      apply Fin.ext
      simp only [fin2to7_val, i2]
      exact (Nat.sub_add_cancel (Nat.le_of_not_gt hi)).symm
    rw [hi_eq]
    by_cases hj : j.val < 5
    · have hj_eq : j = fin5to7 ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hj_eq]
      exact blockMat_apply_21 (K := F2) 0
        (fun i j => M (fin5to7 i) (fin2to7 j))
        (fun i j => M (fin2to7 i) (fin5to7 j))
        (fun i j => M (fin2to7 i) (fin2to7 j))
        i2 ⟨j.val, hj⟩
    · let j2 : Fin 2 := ⟨j.val - 5, fin7_sub5_lt2 (Nat.le_of_not_gt hj)⟩
      have hj_eq : j = fin2to7 j2 := by
        apply Fin.ext
        simp only [fin2to7_val, j2]
        exact (Nat.sub_add_cancel (Nat.le_of_not_gt hj)).symm
      rw [hj_eq]
      exact blockMat_apply_22 (K := F2) 0
        (fun i j => M (fin5to7 i) (fin2to7 j))
        (fun i j => M (fin2to7 i) (fin5to7 j))
        (fun i j => M (fin2to7 i) (fin2to7 j))
        i2 j2

lemma f2_add_self (x : F2) : x + x = 0 := by
  rcases S1.f2_eq_zero_or_one x with h | h
  · rw [h, zero_add]
  · rw [h]
    exact S1.f2_one_add_one

lemma f2_add_eq_iff (a b c : F2) : a + c = b ↔ c = a + b := by
  constructor
  · intro h
    calc c = (a + a) + c := by rw [f2_add_self a, zero_add]
      _ = a + (a + c) := by rw [add_assoc]
      _ = a + b := by rw [h]
  · intro h
    calc a + c = a + (a + b) := by rw [h]
      _ = (a + a) + b := by rw [add_assoc]
      _ = 0 + b := by rw [f2_add_self a]
      _ = b := by rw [zero_add]

lemma vmon_eq_kspace_add_border (z : Vmon F2) :
    ∃ (C : KSpace F2) (B : borderU F2),
      z = kspaceInVmon C + borderInVmon B := by
  let C : KSpace F2 := topLeftV F2 z
  let B : borderU F2 :=
    ⟨z.1 - emb5 F2 C.1, by
      change topLeftLin F2 (z.1 - emb5 F2 C.1) = 0
      rw [map_sub, topLeft_emb5]
      change topLeftLin F2 z.1 - topLeftLin F2 z.1 = 0
      exact sub_self _⟩
  refine ⟨C, B, ?_⟩
  apply Subtype.ext
  change z.1 = (kspaceInVmon C + borderInVmon B).1
  rw [Submodule.coe_add, kspaceInVmon_apply_val, borderInVmon_apply_val]
  change z.1 = emb5 F2 (topLeftLin F2 z.1) + (z.1 - emb5 F2 (topLeftLin F2 z.1))
  abel

lemma borderCombinedInV_eq_borderInVmon (A : Mat52 F2) (Bm : Mat25 F2) (D : Mat2 F2) :
    borderCombinedInV A Bm D =
      borderInVmon (⟨blockMat 0 A Bm D, by
        rw [mem_borderU]
        intro i j
        change blockMat 0 A Bm D (fin5to7 i) (fin5to7 j) = 0
        rw [blockMat_apply_11]
        rfl⟩ : borderU F2) := by
  apply Subtype.ext
  rw [borderCombinedInV_val, borderInVmon_apply_val]

lemma exists_nonzero_col_of_ne_zero (L : Mat52 F2) (hL : L ≠ 0) :
    ∃ k : Fin 2, (fun i : Fin 5 => L i k) ≠ 0 := by
  by_contra h
  apply hL
  funext i k
  have hk : (fun i : Fin 5 => L i k) = 0 := by
    by_contra hnk
    exact h ⟨k, hnk⟩
  exact congrFun hk i

namespace S1Red

lemma s1_fibre_contradiction
    (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (p : Vmon F2)
    (hπ : Function.Surjective π)
    (hp : π p ≠ 0)
    (hdim : Module.finrank F2 (LinearMap.range (borderRestrict π)) = 1)
    (hbW : π p ∉ LinearMap.range (borderRestrict π))
    (hav : AvoidsRankLe2 (affineFibre (Vmon F2) π p)) : False := by
  let b : Fin 3 → F2 := π p
  obtain ⟨α1, α2, α3, hα1b, hα2b, hWvanish, hW3, hα2ne, hinj⟩ :=
    exists_s1_coords π b hdim hbW
  let φ1 : Vmon F2 →ₗ[F2] F2 := α1.comp π
  let φ2 : Vmon F2 →ₗ[F2] F2 := α2.comp π
  let φ3 : Vmon F2 →ₗ[F2] F2 := α3.comp π
  have hφ1_border : ∀ B : borderU F2, φ1 (borderInVmon B) = 0 := by
    intro B
    change α1 (borderRestrict π B) = 0
    exact (hWvanish (borderRestrict π B) ⟨B, rfl⟩).1
  have hφ2_border : ∀ B : borderU F2, φ2 (borderInVmon B) = 0 := by
    intro B
    change α2 (borderRestrict π B) = 0
    exact (hWvanish (borderRestrict π B) ⟨B, rfl⟩).2
  let u : Module.Dual F2 (KSpace F2) := φ1.comp kspaceInVmon
  let w2 : Module.Dual F2 (KSpace F2) := φ2.comp kspaceInVmon
  let v : Module.Dual F2 (KSpace F2) := u + w2
  have hv_apply : ∀ C : KSpace F2,
      v C = φ1 (kspaceInVmon C) + φ2 (kspaceInVmon C) := by
    intro C
    rfl
  have hslice : ∀ C : KSpace F2,
      (u C = 1 ∧ v C = 1) ↔
        (φ1 (kspaceInVmon C) = 1 ∧ φ2 (kspaceInVmon C) = 0) := by
    intro C
    constructor
    · rintro ⟨huC, hvC⟩
      refine ⟨huC, ?_⟩
      have h1' : φ1 (kspaceInVmon C) = 1 := huC
      rw [hv_apply] at hvC
      have hsum : φ1 (kspaceInVmon C) + φ2 (kspaceInVmon C) =
          φ1 (kspaceInVmon C) + 0 := by
        rw [hvC, ← h1', add_zero]
      exact add_left_cancel hsum
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [hv_apply, h1, h2, add_zero]
  -- linear independence of the two slice functionals
  have hindep : ∀ c1 c2 : F2, c1 • u + c2 • w2 = 0 → c1 = 0 ∧ c2 = 0 := by
    intro c1 c2 hsum
    have hV : (c1 • φ1 + c2 • φ2) = 0 := by
      apply LinearMap.ext
      intro z
      obtain ⟨C, B, hz⟩ := vmon_eq_kspace_add_border z
      have hCB := congrArg (fun f : Module.Dual F2 (KSpace F2) => f C) hsum
      have hCB' : c1 * φ1 (kspaceInVmon C) + c2 * φ2 (kspaceInVmon C) = 0 := by
        simpa only [LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.zero_apply, smul_eq_mul, u, w2, LinearMap.comp_apply] using hCB
      have hzφ1 : φ1 z = φ1 (kspaceInVmon C) := by
        rw [hz, map_add, hφ1_border B, add_zero]
      have hzφ2 : φ2 z = φ2 (kspaceInVmon C) := by
        rw [hz, map_add, hφ2_border B, add_zero]
      change (c1 • φ1 + c2 • φ2) z = 0
      simp only [LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, smul_eq_mul]
      rw [hzφ1, hzφ2]
      exact hCB'
    have hαcomb : c1 • α1 + c2 • α2 = 0 := by
      apply LinearMap.ext
      intro y
      obtain ⟨z, hz⟩ := hπ y
      have hzval := congrArg (fun f : Vmon F2 →ₗ[F2] F2 => f z) hV
      change (c1 • φ1 + c2 • φ2) z = 0 at hzval
      change (c1 • α1 + c2 • α2) y = 0
      rw [← hz]
      simpa only [LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, φ1, φ2, LinearMap.comp_apply] using hzval
    have hbval := congrArg (fun f : Module.Dual F2 (Fin 3 → F2) => f b) hαcomb
    simp only [LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, hα1b, hα2b,
      mul_one, mul_zero, add_zero] at hbval
    have hc1 : c1 = 0 := hbval
    refine ⟨hc1, ?_⟩
    by_contra hc2
    have hα2zero : c2 • α2 = 0 := by
      have h' := hαcomb
      rw [hc1, zero_smul, zero_add] at h'
      exact h'
    rcases smul_eq_zero.mp hα2zero with hz | hz
    · exact hc2 hz
    · exact hα2ne hz
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hcomb : (1 : F2) • u + (0 : F2) • w2 = 0 := by
      simp only [hu0, one_smul, zero_smul, add_zero]
    exact one_ne_zero (hindep 1 0 hcomb).1
  have hw2_ne : w2 ≠ 0 := by
    intro hw0
    have hcomb : (0 : F2) • u + (1 : F2) • w2 = 0 := by
      simp only [hw0, zero_smul, one_smul, add_zero]
    exact one_ne_zero (hindep 0 1 hcomb).2
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hcomb : (1 : F2) • u + (1 : F2) • w2 = 0 := by
      simpa only [one_smul, v] using hv0
    exact one_ne_zero (hindep 1 1 hcomb).1
  have huv_ne : u ≠ v := by
    intro huv
    have h' : u + (0 : Module.Dual F2 (KSpace F2)) = u + w2 := by
      rw [add_zero]
      exact huv
    have h0 := add_left_cancel h'
    exact hw2_ne h0.symm
  let lam : borderU F2 →ₗ[F2] F2 := φ3.comp borderInVmon
  have hlam_ne : lam ≠ 0 := by
    obtain ⟨x, hxW, hx1⟩ := hW3
    rcases LinearMap.mem_range.mp hxW with ⟨B, hB⟩
    intro hzero
    have hval : lam B = 1 := by
      change α3 (π (borderInVmon B)) = 1
      change α3 (borderRestrict π B) = 1
      rw [hB]
      exact hx1
    rw [hzero] at hval
    exact zero_ne_one hval
  let lamA : Mat52 F2 →ₗ[F2] F2 := φ3.comp (embAInV F2)
  let lamB : Mat25 F2 →ₗ[F2] F2 := φ3.comp (embBInV F2)
  let lamD : Mat2 F2 →ₗ[F2] F2 := φ3.comp (embDInV F2)
  have hsplit : ∀ (A : Mat52 F2) (Bm : Mat25 F2) (D : Mat2 F2),
      φ3 (borderCombinedInV A Bm D) = lamA A + lamB Bm + lamD D := by
    intro A Bm D
    simp only [borderCombinedInV, map_add, lamA, lamB, lamD, LinearMap.comp_apply]
  have coord_inj : ∀ x y : Fin 3 → F2,
      α1 x = α1 y → α2 x = α2 y → α3 x = α3 y → x = y := by
    intro x y h1 h2 h3
    have hz1 : α1 (x - y) = 0 := by rw [map_sub, h1, sub_self]
    have hz2 : α2 (x - y) = 0 := by rw [map_sub, h2, sub_self]
    have hz3 : α3 (x - y) = 0 := by rw [map_sub, h3, sub_self]
    have hzero := hinj (x - y) hz1 hz2 hz3
    exact sub_eq_zero.mp hzero
  -- fibre membership for `kspace + border block`
  have mem_fibre_block :
      ∀ (C : KSpace F2) (A : Mat52 F2) (Bm : Mat25 F2) (D : Mat2 F2),
        φ1 (kspaceInVmon C) = 1 → φ2 (kspaceInVmon C) = 0 →
        ((kspaceInVmon C + borderCombinedInV A Bm D).1 ∈
          affineFibre (Vmon F2) π p ↔
          lamA A + lamB Bm + lamD D = α3 b + φ3 (kspaceInVmon C)) := by
    intro C A Bm D h1C h2C
    let B_of : borderU F2 := ⟨blockMat 0 A Bm D, by
      rw [mem_borderU]
      intro i j
      change blockMat 0 A Bm D (fin5to7 i) (fin5to7 j) = 0
      rw [blockMat_apply_11]
      rfl⟩
    have hBC : borderCombinedInV A Bm D = borderInVmon B_of :=
      borderCombinedInV_eq_borderInVmon A Bm D
    let z : Vmon F2 := kspaceInVmon C + borderCombinedInV A Bm D
    have hπz : π z = π (kspaceInVmon C) + borderRestrict π B_of := by
      change π (kspaceInVmon C + borderCombinedInV A Bm D) =
        π (kspaceInVmon C) + borderRestrict π B_of
      rw [map_add, hBC]
      rfl
    have hα3z : α3 (π z) = φ3 (kspaceInVmon C) + (lamA A + lamB Bm + lamD D) := by
      rw [hπz, map_add]
      have hbr : α3 (borderRestrict π B_of) = lamA A + lamB Bm + lamD D := by
        change φ3 (borderInVmon B_of) = lamA A + lamB Bm + lamD D
        rw [← hBC]
        exact hsplit A Bm D
      rw [hbr]
      rfl
    constructor
    · intro hmem
      rcases (mem_affineFibre_iff.mp hmem) with ⟨hzV, hπeq⟩
      have hα3eq : α3 (π z) = α3 b := by rw [hπeq]
      have hφsum : φ3 (kspaceInVmon C) + (lamA A + lamB Bm + lamD D) = α3 b := by
        rw [← hα3z]
        exact hα3eq
      have hgot := (f2_add_eq_iff (φ3 (kspaceInVmon C)) (α3 b)
        (lamA A + lamB Bm + lamD D)).mp hφsum
      exact hgot.trans (add_comm (φ3 (kspaceInVmon C)) (α3 b))
    · intro hsum
      rw [mem_affineFibre_iff]
      refine ⟨z.2, ?_⟩
      change π z = π p
      apply coord_inj (π z) b
      · rw [show α1 b = (1 : F2) from hα1b]
        change α1 (π z) = 1
        rw [hπz, map_add]
        change φ1 (kspaceInVmon C) + φ1 (borderInVmon B_of) = 1
        rw [h1C, hφ1_border B_of, add_zero]
      · rw [show α2 b = (0 : F2) from hα2b]
        change α2 (π z) = 0
        rw [hπz, map_add]
        change φ2 (kspaceInVmon C) + φ2 (borderInVmon B_of) = 0
        rw [h2C, hφ2_border B_of, add_zero]
      · change α3 (π z) = α3 b
        rw [hα3z, hsum]
        rw [add_comm (α3 b) (φ3 (kspaceInVmon C)), ← add_assoc, f2_add_self, zero_add]
  -- `T₀` contains no rank-at-most-one matrix
  have hD1_empty : ∀ C : KSpace F2, u C = 1 → v C = 1 →
      ¬ (C.1.rank ≤ 1) := by
    intro C huC hvC hrank
    obtain ⟨h1C, h2C⟩ := (hslice C).mp ⟨huC, hvC⟩
    rcases S1.f2_eq_zero_or_one (α3 b + φ3 (kspaceInVmon C)) with hδ0 | hδ1
    · have hφ3eq : φ3 (kspaceInVmon C) = α3 b := by
        have h := (f2_add_eq_iff (α3 b) (0 : F2) (φ3 (kspaceInVmon C))).mp (by
          rw [hδ0])
        rwa [add_zero] at h
      have hfibmem : (kspaceInVmon C).1 ∈ affineFibre (Vmon F2) π p := by
        rw [mem_affineFibre_iff]
        refine ⟨(kspaceInVmon C).2, ?_⟩
        change π (kspaceInVmon C) = π p
        apply coord_inj (π (kspaceInVmon C)) b
        · rw [show α1 b = (1 : F2) from hα1b]
          change φ1 (kspaceInVmon C) = 1
          exact h1C
        · rw [show α2 b = (0 : F2) from hα2b]
          change φ2 (kspaceInVmon C) = 0
          exact h2C
        · change φ3 (kspaceInVmon C) = α3 b
          exact hφ3eq
      have h3 := hav _ hfibmem
      have hr : (kspaceInVmon C).1.rank = C.1.rank := by
        change (emb5 F2 C.1).rank = C.1.rank
        exact rank_emb5_eq C.1
      rw [hr] at h3
      exact (by norm_num : ¬ (3 : ℕ) ≤ 1) (le_trans h3 hrank)
    · obtain ⟨E, hErank, hEval⟩ := exists_rank_one_border_of_ne_zero lam hlam_ne
      let z : Vmon F2 := kspaceInVmon C + borderInVmon E
      have hfibmem : z.1 ∈ affineFibre (Vmon F2) π p := by
        rw [mem_affineFibre_iff]
        refine ⟨z.2, ?_⟩
        change π z = π p
        apply coord_inj (π z) b
        · rw [show α1 b = (1 : F2) from hα1b]
          change α1 (π z) = 1
          rw [show z = kspaceInVmon C + borderInVmon E from rfl, map_add, map_add]
          change φ1 (kspaceInVmon C) + φ1 (borderInVmon E) = 1
          rw [h1C, hφ1_border E, add_zero]
        · rw [show α2 b = (0 : F2) from hα2b]
          change α2 (π z) = 0
          rw [show z = kspaceInVmon C + borderInVmon E from rfl, map_add, map_add]
          change φ2 (kspaceInVmon C) + φ2 (borderInVmon E) = 0
          rw [h2C, hφ2_border E, add_zero]
        · change α3 (π z) = α3 b
          have hφ3eq : φ3 (kspaceInVmon C) + 1 = α3 b := by
            have h' : φ3 (kspaceInVmon C) + α3 b = 1 := by
              have := hδ1
              rwa [add_comm] at this
            exact (f2_add_eq_iff (φ3 (kspaceInVmon C)) (α3 b) (1 : F2)).mpr h'.symm
          rw [show z = kspaceInVmon C + borderInVmon E from rfl, map_add, map_add]
          have hE3 : α3 (π (borderInVmon E)) = 1 := by
            change lam E = 1
            exact hEval
          have hks3 : α3 (π (kspaceInVmon C)) = φ3 (kspaceInVmon C) := rfl
          rw [hks3, hE3]
          exact hφ3eq
      have hzrank : z.1.rank ≤ 2 := by
        change (kspaceInVmon C + borderInVmon E).1.rank ≤ 2
        rw [Submodule.coe_add, kspaceInVmon_apply_val, borderInVmon_apply_val]
        have hadd := rank_add_le_mat7 (emb5 F2 C.1) E.1
        have hC5 : (emb5 F2 C.1).rank = C.1.rank := rank_emb5_eq C.1
        have h2 : (emb5 F2 C.1 + E.1).rank ≤ 2 := by
          calc (emb5 F2 C.1 + E.1).rank ≤ (emb5 F2 C.1).rank + E.1.rank := hadd
            _ ≤ 1 + 1 := by
              rw [hC5]
              exact Nat.add_le_add hrank hErank
            _ = 2 := by norm_num
        exact h2
      have h3 := hav z.1 hfibmem
      exact (by norm_num : ¬ (3 : ℕ) ≤ 2) (le_trans h3 hzrank)
  -- rank-two points of `T₀` have `δ = 1`
  have hdelta_one : ∀ C : KSpace F2, u C = 1 → v C = 1 → C.1.rank = 2 →
      α3 b + φ3 (kspaceInVmon C) = 1 := by
    intro C huC hvC hrank
    rcases S1.f2_eq_zero_or_one (α3 b + φ3 (kspaceInVmon C)) with hδ0 | hδ1
    · exfalso
      obtain ⟨h1C, h2C⟩ := (hslice C).mp ⟨huC, hvC⟩
      have hφ3eq : φ3 (kspaceInVmon C) = α3 b := by
        have h := (f2_add_eq_iff (α3 b) (0 : F2) (φ3 (kspaceInVmon C))).mp (by
          rw [hδ0])
        rwa [add_zero] at h
      have hfibmem : (kspaceInVmon C).1 ∈ affineFibre (Vmon F2) π p := by
        rw [mem_affineFibre_iff]
        refine ⟨(kspaceInVmon C).2, ?_⟩
        change π (kspaceInVmon C) = π p
        apply coord_inj (π (kspaceInVmon C)) b
        · rw [show α1 b = (1 : F2) from hα1b]
          change φ1 (kspaceInVmon C) = 1
          exact h1C
        · rw [show α2 b = (0 : F2) from hα2b]
          change φ2 (kspaceInVmon C) = 0
          exact h2C
        · change φ3 (kspaceInVmon C) = α3 b
          exact hφ3eq
      have h3 := hav _ hfibmem
      have hr : (kspaceInVmon C).1.rank = C.1.rank := by
        change (emb5 F2 C.1).rank = C.1.rank
        exact rank_emb5_eq C.1
      rw [hr, hrank] at h3
      exact (by norm_num : ¬ (3 : ℕ) ≤ 2) h3
    · exact hδ1
  -- the completion relation (4.4)
  have hrelation :
      ∀ (C : KSpace F2) (Φ : Mat52 F2) (Ψ : Mat25 F2),
        u C = 1 → v C = 1 → C.1.rank = 2 →
        lamA (C.1 * Φ) + lamB (Ψ * C.1) + lamD (Ψ * (C.1 * Φ)) = 0 := by
    intro C Φ Ψ huC hvC hCrank
    obtain ⟨h1C, h2C⟩ := (hslice C).mp ⟨huC, hvC⟩
    have hδC : α3 b + φ3 (kspaceInVmon C) = 1 :=
      hdelta_one C huC hvC hCrank
    let A : Mat52 F2 := C.1 * Φ
    let Bm : Mat25 F2 := Ψ * C.1
    let D : Mat2 F2 := Ψ * (C.1 * Φ)
    by_contra hne
    rcases S1.f2_eq_zero_or_one (lamA A + lamB Bm + lamD D) with hzero | hone
    · exact hne hzero
    · have hmemblock := (mem_fibre_block C A Bm D h1C h2C).mpr (hone.trans hδC.symm)
      have hz := completionInV_eq_add_border C Φ Ψ
      have hmemZ : (completionInV C Φ Ψ).1 ∈ affineFibre (Vmon F2) π p := by
        rwa [hz] at hmemblock
      have hrankZ : (completionInV C Φ Ψ).1.rank ≤ 2 := by
        change (completionMat C.1 Φ Ψ).rank ≤ 2
        calc (completionMat C.1 Φ Ψ).rank ≤ C.1.rank := rank_completionMat_le C.1 Φ Ψ
          _ = 2 := hCrank
      have h3 := hav _ hmemZ
      exact (by norm_num : ¬ (3 : ℕ) ≤ 2) (le_trans h3 hrankZ)
  -- elimination of `lamA`
  have hlambdaA_zero : lamA = 0 := by
    by_contra hAne
    let LA : Mat52 F2 := dualMat lamA
    have hLAne : LA ≠ 0 := by
      intro h0
      exact hAne ((dualMat_eq_zero_iff lamA).mp h0)
    obtain ⟨k0, hk0⟩ := exists_nonzero_col_of_ne_zero LA hLAne
    let w : V5 := fun i => LA i k0
    have hw : w ≠ 0 := hk0
    have hwC : ∀ (C : KSpace F2), u C = 1 → v C = 1 → C.1.rank = 2 →
        ∀ j : Fin 5, (∑ i : Fin 5, w i * C.1 i j) = 0 := by
      intro C huC hvC hCrank j
      have hzeroPhi : ∀ Φ : Mat52 F2, lamA (C.1 * Φ) = 0 := by
        intro Φ
        have h0 := hrelation C Φ 0 huC hvC hCrank
        simp only [Matrix.zero_mul, Matrix.mul_zero, map_zero, add_zero] at h0
        exact h0
      rcases ZpdAffineRank.MonomialS2.factor_rank_two C hCrank with
        ⟨U, V, hCfac, hspanU⟩
      have hUrank : U.rank = 2 :=
        ZpdAffineRank.MonomialDeg.rank_U_of_factor U V C hCrank hCfac hspanU
      have hVrank : V.rank = 2 :=
        ZpdAffineRank.MonomialDeg.rank_V_of_factor U V C hCrank hCfac
      have hAllY : ∀ Y : Mat2 F2, lamA (U * Y) = 0 := by
        intro Y
        obtain ⟨Φ, hΦ⟩ :=
          ZpdAffineRank.MonomialDeg.exists_mat52_mul_of_rank_two_right V hVrank Y
        have h0 := hzeroPhi Φ
        rw [hCfac] at h0
        have hmat : (U * Vᵀ) * Φ = U * Y := by
          rw [Matrix.mul_assoc, hΦ]
        rwa [hmat] at h0
      have hAllYT : ∀ Y : Mat2 F2, lamA (U * Yᵀ) = 0 := by
        intro Y
        exact hAllY Yᵀ
      have hcols := (ZpdAffineRank.MonomialS2.forall_mul_transpose_eval_zero_iff
        lamA U).mp hAllYT
      have hwU : ∀ l : Fin 2, (∑ i : Fin 5, w i * U i l) = 0 := by
        intro l
        have h := hcols l k0
        rw [← h]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm]
      calc
        (∑ i : Fin 5, w i * C.1 i j)
            = ∑ i : Fin 5, w i * (∑ l : Fin 2, U i l * V j l) := by
                apply Finset.sum_congr rfl
                intro i _
                have hCij : C.1 i j = ∑ l : Fin 2, U i l * V j l := by
                  rw [hCfac, Matrix.mul_apply]
                  apply Finset.sum_congr rfl
                  intro l _
                  rw [Matrix.transpose_apply]
                rw [hCij]
            _ = ∑ l : Fin 2, (∑ i : Fin 5, w i * U i l) * V j l := by
                simp only [Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro l _
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro i _
                ring
            _ = 0 := by
                apply Finset.sum_eq_zero
                intro l _
                rw [hwU l, zero_mul]
    obtain ⟨C, huC, hvC, hEw⟩ := S1.slice_pair_all w hw u v hu_ne hv_ne huv_ne
    rcases hEw with hle1 | ⟨hrank, j, hne⟩
    · exact (hD1_empty C huC hvC) hle1
    · exact hne (hwC C huC hvC hrank j)
  -- elimination of `lamB` via transposition of the slice
  have hlambdaB_zero : lamB = 0 := by
    by_contra hBne
    let tr : Mat52 F2 →ₗ[F2] Mat25 F2 :=
      { toFun := fun M => Mᵀ
        map_add' := fun M N => Matrix.transpose_add M N
        map_smul' := fun a M => Matrix.transpose_smul a M }
    let β : Mat52 F2 →ₗ[F2] F2 := lamB.comp tr
    have hβne : β ≠ 0 := by
      intro hβ
      apply hBne
      apply LinearMap.ext
      intro N
      have hval := congrArg (fun f : Mat52 F2 →ₗ[F2] F2 => f Nᵀ) hβ
      change lamB ((Nᵀ)ᵀ) = 0 at hval
      simpa only [Matrix.transpose_transpose, LinearMap.zero_apply] using hval
    let LB : Mat52 F2 := dualMat β
    have hLBne : LB ≠ 0 := by
      intro h0
      exact hβne ((dualMat_eq_zero_iff β).mp h0)
    obtain ⟨k0, hk0⟩ := exists_nonzero_col_of_ne_zero LB hLBne
    let rvec : V5 := fun i => LB i k0
    have hrne : rvec ≠ 0 := hk0
    let τ : KSpace F2 ≃ₗ[F2] KSpace F2 := transposeKSpace
    have hττ : ∀ C : KSpace F2, τ (τ C) = C := by
      intro C
      apply Subtype.ext
      change (C.1ᵀ)ᵀ = C.1
      rw [Matrix.transpose_transpose]
    have hrowTau : ∀ (C : KSpace F2), u C = 1 → v C = 1 → C.1.rank = 2 →
        ∀ j : Fin 5, (∑ i : Fin 5, rvec i * (τ C).1 i j) = 0 := by
      intro C huC hvC hCrank j
      have hzeroPhi : ∀ Ψ : Mat25 F2, lamB (Ψ * C.1) = 0 := by
        intro Ψ
        have h0 := hrelation C 0 Ψ huC hvC hCrank
        simp only [Matrix.zero_mul, Matrix.mul_zero, map_zero, add_zero,
          zero_add] at h0
        exact h0
      rcases ZpdAffineRank.MonomialS2.factor_rank_two C hCrank with
        ⟨U, V, hCfac, hspanU⟩
      have hUrank : U.rank = 2 :=
        ZpdAffineRank.MonomialDeg.rank_U_of_factor U V C hCrank hCfac hspanU
      have hVrank : V.rank = 2 :=
        ZpdAffineRank.MonomialDeg.rank_V_of_factor U V C hCrank hCfac
      have hAllM : ∀ M : Mat52 F2, β (C.1ᵀ * M) = 0 := by
        intro M
        have h0 := hzeroPhi Mᵀ
        change lamB ((C.1ᵀ * M)ᵀ) = 0
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        exact h0
      have hCtrfac : C.1ᵀ = V * Uᵀ := by
        rw [hCfac, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hAllY : ∀ Y : Mat2 F2, β (V * Y) = 0 := by
        intro Y
        obtain ⟨M, hM⟩ :=
          ZpdAffineRank.MonomialDeg.exists_mat52_mul_of_rank_two_right U hUrank Y
        have h0 := hAllM M
        have hmat : C.1ᵀ * M = V * Y := by
          rw [hCtrfac, Matrix.mul_assoc, hM]
        rwa [hmat] at h0
      have hAllYT : ∀ Y : Mat2 F2, β (V * Yᵀ) = 0 := by
        intro Y
        exact hAllY Yᵀ
      have hcols := (ZpdAffineRank.MonomialS2.forall_mul_transpose_eval_zero_iff
        β V).mp hAllYT
      have hVTr : ∀ k : Fin 2, (∑ i : Fin 5, V i k * rvec i) = 0 := by
        intro k
        exact hcols k k0
      have hτC : (τ C).1 = C.1ᵀ := transposeKSpace_apply_val C
      have hrow : ∀ j : Fin 5, (∑ i : Fin 5, rvec i * (τ C).1 i j) = 0 := by
        intro j
        rw [hτC]
        calc
          (∑ i : Fin 5, rvec i * C.1ᵀ i j)
              = ∑ i : Fin 5, C.1 j i * rvec i := by
                  apply Finset.sum_congr rfl
                  intro i _
                  rw [Matrix.transpose_apply, mul_comm]
          _ = ∑ i : Fin 5, (∑ k : Fin 2, U j k * V i k) * rvec i := by
                  apply Finset.sum_congr rfl
                  intro i _
                  have hCji : C.1 j i = ∑ k : Fin 2, U j k * V i k := by
                    rw [hCfac, Matrix.mul_apply]
                    apply Finset.sum_congr rfl
                    intro k _
                    rw [Matrix.transpose_apply]
                  rw [hCji]
          _ = ∑ i : Fin 5, ∑ k : Fin 2, U j k * V i k * rvec i := by
                  apply Finset.sum_congr rfl
                  intro i _
                  rw [Finset.sum_mul]
          _ = ∑ k : Fin 2, U j k * (∑ i : Fin 5, V i k * rvec i) := by
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro k _
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro i _
                  ring
          _ = 0 := by
                  apply Finset.sum_eq_zero
                  intro k _
                  rw [hVTr k, mul_zero]
      exact hrow j
    let uT : Module.Dual F2 (KSpace F2) := u.comp τ.toLinearMap
    let vT : Module.Dual F2 (KSpace F2) := v.comp τ.toLinearMap
    have hdual_inj : ∀ f : Module.Dual F2 (KSpace F2),
        f.comp τ.toLinearMap = 0 → f = 0 := by
      intro f hf
      apply LinearMap.ext
      intro C
      have hval := congrArg (fun g : Module.Dual F2 (KSpace F2) => g (τ.symm C)) hf
      simpa only [LinearMap.zero_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] using hval
    have huT_ne : uT ≠ 0 := by
      intro h0
      exact hu_ne (hdual_inj u h0)
    have hvT_ne : vT ≠ 0 := by
      intro h0
      exact hv_ne (hdual_inj v h0)
    have huvT_ne : uT ≠ vT := by
      intro h
      apply huv_ne
      have hsubeq : u - v = 0 := by
        apply hdual_inj (u - v)
        have hsub : (u - v).comp τ.toLinearMap = uT - vT := by
          apply LinearMap.ext
          intro C
          rfl
        rw [hsub, h, sub_self]
      exact sub_eq_zero.mp hsubeq
    have hwD : ∀ (D : KSpace F2), uT D = 1 → vT D = 1 → D.1.rank = 2 →
        ∀ j : Fin 5, (∑ i : Fin 5, rvec i * D.1 i j) = 0 := by
      intro D huD hvD hDrank j
      have hrow := hrowTau (τ D) huD hvD (by
        change (transposeKSpace D).1.rank = 2
        rw [rank_transposeKSpace]
        exact hDrank) j
      have hττD : τ (τ D) = D := hττ D
      rwa [hττD] at hrow
    obtain ⟨D, huD, hvD, hEw⟩ := S1.slice_pair_all rvec hrne uT vT huT_ne hvT_ne huvT_ne
    rcases hEw with hle1 | ⟨hrank, j, hne⟩
    · let C : KSpace F2 := τ D
      have hCu : u C = 1 := huD
      have hCv : v C = 1 := hvD
      have hCrank : C.1.rank ≤ 1 := by
        change (transposeKSpace D).1.rank ≤ 1
        rw [rank_transposeKSpace]
        exact hle1
      exact (hD1_empty C hCu hCv) hCrank
    · exact hne (hwD D huD hvD hrank j)
  -- existence of a rank-two point in `T₀`
  have hrank_two_exists : ∃ C : KSpace F2, u C = 1 ∧ v C = 1 ∧ C.1.rank = 2 := by
    let e0 : V5 := fun i => if i = (0 : Fin 5) then (1 : F2) else 0
    have he0 : e0 ≠ 0 := by
      intro h0
      have hval := congrFun h0 (0 : Fin 5)
      change (if (0 : Fin 5) = (0 : Fin 5) then (1 : F2) else 0) = (0 : F2) at hval
      rw [if_pos rfl] at hval
      exact one_ne_zero hval
    obtain ⟨C, huC, hvC, hEw⟩ := S1.slice_pair_all e0 he0 u v hu_ne hv_ne huv_ne
    rcases hEw with hle1 | ⟨hrank, j, hne⟩
    · exact absurd hle1 ((hD1_empty C huC hvC))
    · exact ⟨C, huC, hvC, hrank⟩
  -- elimination of `lamD`
  have hlambdaD_zero : lamD = 0 := by
    obtain ⟨C0, huC0, hvC0, hC0rank⟩ := hrank_two_exists
    rcases ZpdAffineRank.MonomialS2.factor_rank_two C0 hC0rank with
      ⟨U, V, hCfac, hspanU⟩
    have hUrank : U.rank = 2 :=
      ZpdAffineRank.MonomialDeg.rank_U_of_factor U V C0 hC0rank hCfac hspanU
    have hVrank : V.rank = 2 :=
      ZpdAffineRank.MonomialDeg.rank_V_of_factor U V C0 hC0rank hCfac
    apply LinearMap.ext
    intro D0
    obtain ⟨Φ0, hΦ0⟩ :=
      ZpdAffineRank.MonomialDeg.exists_mat52_mul_of_rank_two_right V hVrank (1 : Mat2 F2)
    obtain ⟨Ψ0, hΨ0⟩ :=
      ZpdAffineRank.MonomialDeg.exists_mat25_mul_of_rank_two_left U hUrank D0
    have hrel := hrelation C0 Φ0 Ψ0 huC0 hvC0 hC0rank
    have hrel' : lamD (Ψ0 * (C0.1 * Φ0)) = 0 := by
      rw [hlambdaA_zero, hlambdaB_zero] at hrel
      simpa only [LinearMap.zero_apply, zero_add] using hrel
    have hprod : Ψ0 * (C0.1 * Φ0) = D0 := by
      calc Ψ0 * (C0.1 * Φ0) = Ψ0 * ((U * Vᵀ) * Φ0) := by rw [hCfac]
        _ = Ψ0 * (U * (Vᵀ * Φ0)) := by rw [Matrix.mul_assoc]
        _ = Ψ0 * (U * (1 : Mat2 F2)) := by rw [hΦ0]
        _ = Ψ0 * U := by rw [Matrix.mul_one]
        _ = D0 := hΨ0
    rwa [hprod] at hrel'
  -- `λ` vanishes on the whole border, contradiction
  have hlam_zero : lam = 0 := by
    apply LinearMap.ext
    intro B
    let A : Mat52 F2 := fun i j => (B : Mat7 F2) (fin5to7 i) (fin2to7 j)
    let Bm : Mat25 F2 := fun i j => (B : Mat7 F2) (fin2to7 i) (fin5to7 j)
    let D : Mat2 F2 := fun i j => (B : Mat7 F2) (fin2to7 i) (fin2to7 j)
    have hB' : borderInVmon B = borderCombinedInV A Bm D :=
      borderInVmon_eq_combined B
    change φ3 (borderInVmon B) = 0
    rw [hB', hsplit A Bm D, hlambdaA_zero, hlambdaB_zero, hlambdaD_zero]
    simp only [LinearMap.zero_apply, add_zero]
  exact hlam_ne hlam_zero

end S1Red

theorem fibreStratumExclusion1_proved : FibreStratumExclusion 1 := by
  intro π hπ p hp hidx hav
  let b : Fin 3 → F2 := π p
  by_cases hbW : b ∈ LinearMap.range (borderRestrict π)
  · rcases LinearMap.mem_range.mp hbW with ⟨u0, hu0⟩
    have hb_eq : π (borderIncl u0) = π p := by
      change borderRestrict π u0 = b
      exact hu0
    exact (not_avoiding_fibre_of_border_hit no_border_hit_F2 π p u0 hb_eq) hav
  · exact S1Red.s1_fibre_contradiction π p hπ hp hidx hbW hav

theorem stratumExclusion1_proved : StratumExclusion 1 :=
  (stratumExclusion_iff_fibre 1).mpr fibreStratumExclusion1_proved

theorem paperPropS1Statement_proved : PaperPropS1Statement :=
  stratumExclusion1_proved
