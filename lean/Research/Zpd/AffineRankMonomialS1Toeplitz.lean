/- Toeplitz matrix model for the S1 slice classification. -/
import Research.Zpd.AffineRankMonomialS1SliceMain
set_option maxHeartbeats 0
set_option linter.unusedVariables false
open Matrix
open scoped BigOperators Matrix
namespace ZpdAffineRank
namespace Monomial
namespace S1

def toepEntry (a : Fin 5 → F2) : Nat → Nat → F2
  | 0, 0 => a 0
  | 0, 1 => 0
  | 0, 2 => 0
  | 0, 3 => 0
  | 0, 4 => 0
  | 1, 0 => a 1
  | 1, 1 => a 0
  | 1, 2 => 0
  | 1, 3 => 0
  | 1, 4 => 0
  | 2, 0 => a 2
  | 2, 1 => a 1
  | 2, 2 => a 0
  | 2, 3 => 0
  | 2, 4 => 0
  | 3, 0 => a 3
  | 3, 1 => a 2
  | 3, 2 => a 1
  | 3, 3 => a 0
  | 3, 4 => 0
  | 4, 0 => a 4
  | 4, 1 => a 3
  | 4, 2 => a 2
  | 4, 3 => a 1
  | 4, 4 => a 0
  | _, _ => 0

def toepOf (a : Fin 5 → F2) : Mat5 F2 :=
  fun i j => toepEntry a i.val j.val

lemma toepOf_lower (a : Fin 5 → F2) : (toepOf a).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := by
    have h := (OrderDual.toDual_lt_toDual).mp hij
    exact h
  fin_cases i <;> fin_cases j <;>
    simp only [toepOf, toepEntry, Fin.coe_ofNat_eq_mod] at hij' ⊢ <;>
    first | rfl | exact absurd hij' (by norm_num)

lemma toepOf_diag (a : Fin 5 → F2) (i : Fin 5) : toepOf a i i = a 0 := by
  fin_cases i <;> rfl

lemma toepOf_det_unit (a : Fin 5 → F2) (ha0 : a 0 = 1) : IsUnit (toepOf a).det := by
  rw [Matrix.det_of_isLowerTriangular _ (toepOf_lower a)]
  have hprod : (∏ i : Fin 5, toepOf a i i) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    rw [toepOf_diag, ha0]
  rw [hprod]
  exact isUnit_one

lemma mul_toep_mem_KSpace (a : Fin 5 → F2) (C : Mat5 F2) (hC : C ∈ KSpace F2) :
    toepOf a * C ∈ KSpace F2 := by
  rw [mem_KSpace] at hC ⊢
  have hconv0 : convL F2 C 0 = 0 := by
    change (∑ i : Fin 5, ∑ j : Fin 5, if (i : Nat) + (j : Nat) = (0 : Fin 5).val then C i j else 0) = 0
    exact hC 0
  have hconv1 : convL F2 C 1 = 0 := by
    change (∑ i : Fin 5, ∑ j : Fin 5, if (i : Nat) + (j : Nat) = (1 : Fin 5).val then C i j else 0) = 0
    exact hC 1
  have hconv2 : convL F2 C 2 = 0 := by
    change (∑ i : Fin 5, ∑ j : Fin 5, if (i : Nat) + (j : Nat) = (2 : Fin 5).val then C i j else 0) = 0
    exact hC 2
  have hconv3 : convL F2 C 3 = 0 := by
    change (∑ i : Fin 5, ∑ j : Fin 5, if (i : Nat) + (j : Nat) = (3 : Fin 5).val then C i j else 0) = 0
    exact hC 3
  have hconv4 : convL F2 C 4 = 0 := by
    change (∑ i : Fin 5, ∑ j : Fin 5, if (i : Nat) + (j : Nat) = (4 : Fin 5).val then C i j else 0) = 0
    exact hC 4
  rw [convL_apply_zero] at hconv0
  rw [convL_apply_one] at hconv1
  rw [convL_apply_two] at hconv2
  rw [convL_apply_three] at hconv3
  rw [convL_apply_four] at hconv4
  intro n
  fin_cases n
  · change convL F2 (toepOf a * C) 0 = 0
    rw [convL_apply_zero]
    simp only [Matrix.mul_apply, Fin.sum_univ_five, toepOf, toepEntry, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod]
    linear_combination (a 0) * hconv0
  · change convL F2 (toepOf a * C) 1 = 0
    rw [convL_apply_one]
    simp only [Matrix.mul_apply, Fin.sum_univ_five, toepOf, toepEntry, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod]
    linear_combination (a 0) * hconv1 + (a 1) * hconv0
  · change convL F2 (toepOf a * C) 2 = 0
    rw [convL_apply_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_five, toepOf, toepEntry, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod]
    linear_combination (a 0) * hconv2 + (a 1) * hconv1 + (a 2) * hconv0
  · change convL F2 (toepOf a * C) 3 = 0
    rw [convL_apply_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_five, toepOf, toepEntry, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod]
    linear_combination (a 0) * hconv3 + (a 1) * hconv2 + (a 2) * hconv1 + (a 3) * hconv0
  · change convL F2 (toepOf a * C) 4 = 0
    rw [convL_apply_four]
    simp only [Matrix.mul_apply, Fin.sum_univ_five, toepOf, toepEntry, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod]
    linear_combination (a 0) * hconv4 + (a 1) * hconv3 + (a 2) * hconv2 + (a 3) * hconv1 + (a 4) * hconv0
def toepAlpha (w : V5) (k : Fin 5) (r : Fin 5) : F2 :=
  if h : r.val ≤ k.val then w ⟨k.val - r.val, lt_of_le_of_lt (Nat.sub_le k.val r.val) k.isLt⟩ else 0

def toepP (w : V5) (k : Fin 5) : Mat5 F2 := toepOf (toepAlpha w k)

lemma toepAlpha_zero (w : V5) (k : Fin 5) : toepAlpha w k 0 = w k := by
  unfold toepAlpha
  have h : (0 : Fin 5).val ≤ k.val := Nat.zero_le _
  rw [dif_pos h]
  congr 1

lemma toepP_row (w : V5) (k : Fin 5) (hk : w k = 1)
    (hkmax : ∀ i : Fin 5, k.val < i.val → w i = 0) (i : Fin 5) :
    toepP w k k i = w i := by
  unfold toepP toepOf
  fin_cases k <;> fin_cases i <;>
    simp only [toepAlpha, toepEntry, Fin.coe_ofNat_eq_mod] <;>
    first
    | rfl
    | (exact (hkmax _ (by norm_num)).symm)
    | (congr 1; apply Fin.ext; norm_num)

lemma toepP_det_unit (w : V5) (k : Fin 5) (hk : w k = 1) :
    IsUnit (toepP w k).det := by
  unfold toepP
  exact toepOf_det_unit (toepAlpha w k) (by rw [toepAlpha_zero]; exact hk)

noncomputable def toepLin (w : V5) (k : Fin 5) :
    KSpace F2 →ₗ[F2] KSpace F2 where
  toFun C := ⟨toepP w k * C.1, mul_toep_mem_KSpace (toepAlpha w k) C.1 C.2⟩
  map_add' C D := by
    apply Subtype.ext
    change toepP w k * (C.1 + D.1) = toepP w k * C.1 + toepP w k * D.1
    rw [Matrix.mul_add]
  map_smul' a C := by
    apply Subtype.ext
    change toepP w k * (a • C.1) = a • (toepP w k * C.1)
    rw [Matrix.mul_smul]

lemma toepLin_val (w : V5) (k : Fin 5) (C : KSpace F2) :
    (toepLin w k C).1 = toepP w k * C.1 := rfl

lemma rank_sub_eq_zero_of_rank_zero (M : Mat5 F2) (h : M.rank = 0) : M = 0 := by
  have hcols : Submodule.span F2 (Set.range M.col) = ⊥ := by
    apply (Submodule.finrank_eq_zero).mp
    rw [Matrix.rank_eq_finrank_span_cols]
    exact h
  funext i j
  have hmem : M.col j ∈ Submodule.span F2 (Set.range M.col) :=
    Submodule.subset_span ⟨j, rfl⟩
  rw [hcols] at hmem
  have hzero : M.col j = 0 := by
    have := (Submodule.mem_bot F2).mp hmem
    exact this
  have := congrFun hzero i
  change M i j = (0 : V5) i at this
  exact this

lemma toepLin_injective (w : V5) (k : Fin 5) (hk : w k = 1) :
    Function.Injective (toepLin w k) := by
  intro C D hCD
  have hval : toepP w k * C.1 = toepP w k * D.1 := congrArg Subtype.val hCD
  have hdiff : toepP w k * (C.1 - D.1) = 0 := by
    rw [Matrix.mul_sub, hval, sub_self]
  have hdet := toepP_det_unit w k hk
  have hrank := Matrix.rank_mul_eq_right_of_isUnit_det (toepP w k) (C.1 - D.1) hdet
  rw [hdiff, Matrix.rank_zero] at hrank
  have hzero := rank_sub_eq_zero_of_rank_zero (C.1 - D.1) hrank.symm
  apply Subtype.ext
  exact sub_eq_zero.mp hzero

lemma rowLin_toepLin (w : V5) (k : Fin 5) (hk : w k = 1)
    (hkmax : ∀ i : Fin 5, k.val < i.val → w i = 0) (C : KSpace F2) :
    rowLin k (toepLin w k C) = ∑ i : Fin 5, w i • rowLin i C := by
  funext j
  change (toepP w k * C.1) k j = _
  rw [Matrix.mul_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [toepP_row w k hk hkmax i]
  simp only [Pi.smul_apply, smul_eq_mul]
  rfl

lemma toepLin_mem_Ew_iff (w : V5) (k : Fin 5) (hk : w k = 1)
    (hkmax : ∀ i : Fin 5, k.val < i.val → w i = 0) (C : KSpace F2) :
    C ∈ Ew w ↔ toepLin w k C ∈ Ew (ek k) := by
  have hdet := toepP_det_unit w k hk
  have hrank : (toepLin w k C).1.rank = C.1.rank := by
    change (toepP w k * C.1).rank = C.1.rank
    exact Matrix.rank_mul_eq_right_of_isUnit_det (toepP w k) C.1 hdet
  have hrow : rowLin k (toepLin w k C) = ∑ i : Fin 5, w i • rowLin i C :=
    rowLin_toepLin w k hk hkmax C
  constructor
  · intro h
    unfold Ew at h
    rw [Ew_iff_rank_or_row]
    rcases h with hle | ⟨hr2, j, hsum⟩
    · left
      rw [hrank]
      exact hle
    · right
      refine ⟨by rw [hrank]; exact hr2, ?_⟩
      intro hzero
      apply hsum
      have hval := congrFun hrow j
      rw [hzero] at hval
      change (0 : F2) = ∑ i : Fin 5, w i * C.1 i j at hval
      exact hval.symm
  · intro h
    rw [Ew_iff_rank_or_row] at h
    unfold Ew
    rcases h with hle | ⟨hr2, hrownz⟩
    · left
      rw [← hrank]
      exact hle
    · right
      refine ⟨by rw [← hrank]; exact hr2, ?_⟩
      by_contra hno
      apply hrownz
      rw [hrow]
      funext j
      have hzero : (∑ i : Fin 5, w i * C.1 i j) = 0 := by
        by_contra hne
        exact hno ⟨j, hne⟩
      exact hzero

lemma exists_top_index (w : V5) (hw : w ≠ 0) :
    ∃ k : Fin 5, w k = 1 ∧ ∀ i : Fin 5, k.val < i.val → w i = 0 := by
  have hex : ∃ i : Fin 5, w i ≠ 0 := by
    by_contra hno
    apply hw
    funext i
    by_contra hne
    exact hno ⟨i, hne⟩
  classical
  let S : Finset (Fin 5) := Finset.univ.filter (fun i => w i = 1)
  have hSne : S.Nonempty := by
    rcases hex with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    rcases f2_eq_zero_or_one (w i) with h0 | h1
    · exact absurd h0 hi
    · exact h1
  let k : Fin 5 := S.max' hSne
  have hkmem : k ∈ S := Finset.max'_mem S hSne
  have hk1 : w k = 1 := (Finset.mem_filter.mp hkmem).2
  refine ⟨k, hk1, ?_⟩
  intro i hki
  by_contra hi1
  have hi1' : w i = 1 := by
    rcases f2_eq_zero_or_one (w i) with h0 | h1
    · exact absurd h0 hi1
    · exact h1
  have himem : i ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i, hi1'⟩
  have hle : i ≤ k := Finset.le_max' S i himem
  exact (Nat.not_lt_of_le hle) hki
noncomputable def toepEquiv (w : V5) (k : Fin 5) (hk : w k = 1) :
    KSpace F2 ≃ₗ[F2] KSpace F2 :=
  LinearEquiv.ofInjectiveEndo (toepLin w k) (toepLin_injective w k hk)

lemma slice_pair_all (w : V5) (hw : w ≠ 0)
    (u v : Module.Dual F2 (KSpace F2))
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ C : KSpace F2, u C = 1 ∧ v C = 1 ∧ C ∈ Ew w := by
  obtain ⟨k, hk, hkmax⟩ := exists_top_index w hw
  let e := toepEquiv w k hk
  let u' : Module.Dual F2 (KSpace F2) := u.comp e.symm.toLinearMap
  let v' : Module.Dual F2 (KSpace F2) := v.comp e.symm.toLinearMap
  have hu' : u' ≠ 0 := by
    intro hzero
    apply hu
    apply LinearMap.ext
    intro C
    have h := LinearMap.congr_fun hzero (e C)
    change u (e.symm (e C)) = 0 at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact h
  have hv' : v' ≠ 0 := by
    intro hzero
    apply hv
    apply LinearMap.ext
    intro C
    have h := LinearMap.congr_fun hzero (e C)
    change v (e.symm (e C)) = 0 at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact h
  have huv' : u' ≠ v' := by
    intro hzero
    apply huv
    apply LinearMap.ext
    intro C
    have h := LinearMap.congr_fun hzero (e C)
    change u (e.symm (e C)) = v (e.symm (e C)) at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact h
  obtain ⟨D, hDu, hDv, hDE⟩ := slice_pair_ek k u' v' hu' hv' huv'
  let C : KSpace F2 := e.symm D
  refine ⟨C, ?_, ?_, ?_⟩
  · change u (e.symm D) = 1
    exact hDu
  · change v (e.symm D) = 1
    exact hDv
  · rw [toepLin_mem_Ew_iff w k hk hkmax C]
    have hval : toepLin w k C = D := by
      change e C = D
      exact e.apply_symm_apply D
    rw [hval]
    exact hDE

end S1
end Monomial
end ZpdAffineRank
