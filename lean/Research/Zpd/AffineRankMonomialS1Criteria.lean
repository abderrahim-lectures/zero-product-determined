import Research.Zpd.AffineRankMonomialS1HeadFinite

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Matrix
open scoped BigOperators Matrix

namespace ZpdAffineRank
namespace Monomial
namespace S1

def planeW (d : S1Data.PlaneData) : Submodule F2 V5 :=
  Submodule.span F2 {vbNat F2 d.a, vbNat F2 d.b}

lemma vbNat_testBit_apply (a j : Nat) (hj : j < 5) :
    vbNat F2 a ⟨j, hj⟩ = bitF2 (a.testBit j) := rfl

lemma vbNat_eq_of_lt {a b : Nat} (ha : a < 32) (hb : b < 32)
    (h : vbNat F2 a = vbNat F2 b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 5
  · have hk5 := congrFun h ⟨k, hk⟩
    change bitF2 (a.testBit k) = bitF2 (b.testBit k) at hk5
    rw [bitF2_inj hk5]
  · have hk5 : 5 ≤ k := Nat.le_of_not_gt hk
    have haf : a.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hk5))
    have hbf : b.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hk5))
    rw [haf, hbf]

lemma vbNat_ne_zero_of_lt {a : Nat} (ha : a < 32) (ha0 : a ≠ 0) :
    vbNat F2 a ≠ 0 := by
  intro hzero
  apply ha0
  apply vbNat_eq_of_lt ha (by norm_num) (hzero.trans (by
    funext j
    simp only [Pi.zero_apply]
    unfold vbNat
    simp only [Nat.zero_testBit, Bool.false_eq_true, ite_false]))

lemma planeW_finrank_two {d : S1Data.PlaneData}
    (ha : d.a < 32) (hb : d.b < 32) (ha0 : d.a ≠ 0) (hb0 : d.b ≠ 0) (hab : d.a ≠ d.b) :
    Module.finrank F2 (planeW d) = 2 := by
  have hplane := ZpdAffineRank.MonomialS2.isPlane2_span_pair
    (vbNat_ne_zero_of_lt ha ha0) (vbNat_ne_zero_of_lt hb hb0)
    (fun h => hab (vbNat_eq_of_lt ha hb h))
  exact hplane

noncomputable def basisLin (d : S1Data.PlaneData) :
    (Fin d.rref.length → F2) →ₗ[F2] KSpace F2 where
  toFun c := ∑ j : Fin d.rref.length,
    c j • freeMaskMat (K := F2) (d.rref.getD j.val 0)
  map_add' c₁ c₂ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.add_apply, add_smul]
  map_smul' a c := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]

lemma basisLin_apply (d : S1Data.PlaneData) (c : Fin d.rref.length → F2) :
    basisLin d c = ∑ j : Fin d.rref.length,
      c j • freeMaskMat (K := F2) (d.rref.getD j.val 0) := rfl

lemma basisLin_single (d : S1Data.PlaneData) (j : Fin d.rref.length) :
    basisLin d (Pi.single j (1 : F2)) =
      freeMaskMat (K := F2) (d.rref.getD j.val 0) := by
  unfold basisLin
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, one_smul]
  · intro l _ hlj
    rw [Pi.single_eq_of_ne hlj, zero_smul]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

lemma basisLin_injective (d : S1Data.PlaneData)
    (hpiv : pivotOK d.rref d.pivots = true) : Function.Injective (basisLin d) := by
  have hli := freeMaskMat_getD_linearIndependent hpiv
  rw [Fintype.linearIndependent_iff] at hli
  intro c₁ c₂ h
  have hsub : basisLin d (c₁ - c₂) = 0 := by
    rw [map_sub, h, sub_self]
  rw [basisLin_apply] at hsub
  have hcoords := hli (c₁ - c₂) hsub
  funext j
  have hj := hcoords j
  exact sub_eq_zero.mp hj

lemma basisLin_range (d : S1Data.PlaneData) (hgood : Good d) :
    LinearMap.range (basisLin d) = KW (planeW d) := by
  have hpiv : pivotOK d.rref d.pivots = true := hgood.2.2.2.2.2.2.2.2.2.1
  have hKW := KW_eq_spanFree_of_good hgood
  have hle : LinearMap.range (basisLin d) ≤ spanFree d.rref := by
    rintro x ⟨c, rfl⟩
    rw [basisLin_apply]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact freeMaskMat_mem_spanFree (list_all_lt_getD_mem j.isLt)
  have hge : spanFree d.rref ≤ LinearMap.range (basisLin d) := by
    rw [spanFree_eq_span_range_getD]
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    refine ⟨Pi.single j (1 : F2), ?_⟩
    exact basisLin_single d j
  change LinearMap.range (basisLin d) =
    KW (Submodule.span F2 {vbNat F2 d.a, vbNat F2 d.b})
  rw [hKW]
  exact le_antisymm hle hge

noncomputable def pullback (u : Module.Dual F2 (KSpace F2)) (d : S1Data.PlaneData) :
    (Fin d.rref.length → F2) →ₗ[F2] F2 :=
  u.comp (basisLin d)

lemma pullback_ne_zero_of_restrict_ne (u : Module.Dual F2 (KSpace F2))
    (d : S1Data.PlaneData) (hgood : Good d)
    (hnot : ∃ C ∈ KW (planeW d), u C ≠ 0) :
    pullback u d ≠ 0 := by
  intro hzero
  rcases hnot with ⟨C, hC, huC⟩
  have hmem : C ∈ LinearMap.range (basisLin d) := by
    rw [basisLin_range d hgood]
    exact hC
  rcases hmem with ⟨c, rfl⟩
  apply huC
  change pullback u d c = 0
  rw [hzero]
  rfl

noncomputable def rowMap (d : S1Data.PlaneData) (k : Fin 5) :
    (Fin d.rref.length → F2) →ₗ[F2] V5 where
  toFun c := ∑ j : Fin d.rref.length,
    c j • rowLin k (freeMaskMat (K := F2) (d.rref.getD j.val 0))
  map_add' c₁ c₂ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.add_apply, add_smul]
  map_smul' a c := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]

lemma rowMap_apply (d : S1Data.PlaneData) (k : Fin 5)
    (c : Fin d.rref.length → F2) :
    rowMap d k c = ∑ j : Fin d.rref.length,
      c j • rowLin k (freeMaskMat (K := F2) (d.rref.getD j.val 0)) := rfl

lemma rowMap_eq_rowLin_basisLin (d : S1Data.PlaneData) (k : Fin 5)
    (c : Fin d.rref.length → F2) :
    rowMap d k c = rowLin k (basisLin d c) := by
  rw [rowMap_apply, basisLin_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]

lemma rowMap_range_le_planeW (d : S1Data.PlaneData) (hgood : Good d) (k : Fin 5) :
    LinearMap.range (rowMap d k) ≤ planeW d := by
  rintro x ⟨c, rfl⟩
  rw [rowMap_eq_rowLin_basisLin]
  have hmem : basisLin d c ∈ KW (planeW d) := by
    have hr := basisLin_range d hgood
    rw [← hr]
    exact ⟨c, rfl⟩
  exact hmem k
def abOK (d : S1Data.PlaneData) : Bool :=
  (d.a < 32) && (d.b < 32) && (d.a != 0) && (d.b != 0) && (d.a != d.b)

def headRowPairOK (d : S1Data.PlaneData) : Bool :=
  (d.rowPairs.length == 4) &&
  (List.finRange 4).all (fun k =>
    let p := d.rowPairs.getD k.val (0, 0)
    let r1 := d.rref.getD p.1 0
    let r2 := d.rref.getD p.2 0
    let kf : Fin 5 := ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    (p.1 < d.rref.length) && (p.2 < d.rref.length) &&
    (List.finRange 5).any (fun j => rowBit r1 kf j) &&
    (List.finRange 5).any (fun j => rowBit r2 kf j) &&
    (List.finRange 5).any (fun j => rowBit r1 kf j != rowBit r2 kf j))

def coreRow0OK (d : S1Data.PlaneData) : Bool :=
  (d.vmax != 0) && d.rref.all (fun r =>
    (List.finRange 5).all (fun j =>
      rowBit r 0 j ==
        (if S1ZeroData.parityMask d.ell r then d.vmax.testBit j.val else false)))

theorem headABOK : S1Data.headData.all abOK = true := rfl
theorem coreABOK : S1Data.coreData.all abOK = true := rfl
theorem headRowPairOK_true : S1Data.headData.all headRowPairOK = true := rfl
theorem coreRow0OK_true : S1Data.coreData.all coreRow0OK = true := rfl

lemma abOK_props {d : S1Data.PlaneData} (h : abOK d = true) :
    d.a < 32 ∧ d.b < 32 ∧ d.a ≠ 0 ∧ d.b ≠ 0 ∧ d.a ≠ d.b := by
  unfold abOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, pBoolTrue] at h
  rcases h with ⟨hrest, hab⟩
  rcases hrest with ⟨hrest2, hb0⟩
  rcases hrest2 with ⟨hrest3, ha0⟩
  rcases hrest3 with ⟨ha, hb⟩
  exact ⟨ha, hb, ha0, hb0, hab⟩

lemma rowBit_ne_false_of_any {r : Nat} {k : Fin 5}
    (h : (List.finRange 5).any (fun j => rowBit r k j) = true) :
    ∃ j : Fin 5, rowBit r k j = true := by
  rcases List.any_eq_true.mp h with ⟨j, hj, hbit⟩
  exact ⟨j, hbit⟩

lemma rowBit_ne_of_distinct {r1 r2 : Nat} {k : Fin 5}
    (h : (List.finRange 5).any (fun j => rowBit r1 k j != rowBit r2 k j) = true) :
    ∃ j : Fin 5, rowBit r1 k j ≠ rowBit r2 k j := by
  rcases List.any_eq_true.mp h with ⟨j, hj, hbit⟩
  exact ⟨j, bne_iff_ne.mp hbit⟩

lemma rowLin_freeMaskMat_eq (g : Nat) (k : Fin 5) :
    rowLin k (freeMaskMat (K := F2) g) =
      fun j : Fin 5 => bitF2 (rowBit g k j) := by
  funext j
  have h := congrFun (freeMaskMat_row_eq (K := F2) g k) j
  change (freeMaskMat (K := F2) g).1 k j = bitF2 (rowBit g k j)
  rw [h]
  rfl

lemma rowLin_freeMaskMat_ne_zero_of_any {g : Nat} {k : Fin 5}
    (h : (List.finRange 5).any (fun j => rowBit g k j) = true) :
    rowLin k (freeMaskMat (K := F2) g) ≠ 0 := by
  intro hzero
  rcases rowBit_ne_false_of_any h with ⟨j, hj⟩
  have hval := congrFun hzero j
  rw [rowLin_freeMaskMat_eq] at hval
  change bitF2 (rowBit g k j) = 0 at hval
  rw [hj] at hval
  exact one_ne_zero hval

lemma rowLin_freeMaskMat_ne_of_distinct {g1 g2 : Nat} {k : Fin 5}
    (h : (List.finRange 5).any (fun j => rowBit g1 k j != rowBit g2 k j) = true) :
    rowLin k (freeMaskMat (K := F2) g1) ≠
      rowLin k (freeMaskMat (K := F2) g2) := by
  intro heq
  rcases rowBit_ne_of_distinct h with ⟨j, hj⟩
  have h1 := congrFun heq j
  rw [rowLin_freeMaskMat_eq, rowLin_freeMaskMat_eq] at h1
  change bitF2 (rowBit g1 k j) = bitF2 (rowBit g2 k j) at h1
  exact hj (bitF2_inj h1)
lemma rowMap_single (d : S1Data.PlaneData) (k : Fin 5) (j : Fin d.rref.length) :
    rowMap d k (Pi.single j (1 : F2)) =
      rowLin k (freeMaskMat (K := F2) (d.rref.getD j.val 0)) := by
  rw [rowMap_apply]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, one_smul]
  · intro l _ hlj
    rw [Pi.single_eq_of_ne hlj, zero_smul]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

lemma headRowPairOK_props {d : S1Data.PlaneData} (h : headRowPairOK d = true)
    (k : Fin 4) :
    let p := d.rowPairs.getD k.val (0, 0)
    let kf : Fin 5 := ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    p.1 < d.rref.length ∧ p.2 < d.rref.length ∧
      (List.finRange 5).any (fun j => rowBit (d.rref.getD p.1 0) kf j) = true ∧
      (List.finRange 5).any (fun j => rowBit (d.rref.getD p.2 0) kf j) = true ∧
      (List.finRange 5).any (fun j =>
        rowBit (d.rref.getD p.1 0) kf j != rowBit (d.rref.getD p.2 0) kf j) = true := by
  unfold headRowPairOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hk := List.all_eq_true.mp h.2 k (List.mem_finRange k)
  simp only [Bool.and_eq_true, pBoolTrue] at hk
  rcases hk with ⟨hrest1, hneq⟩
  rcases hrest1 with ⟨hrest2, hany2⟩
  rcases hrest2 with ⟨hrest3, hany1⟩
  rcases hrest3 with ⟨hp1, hp2⟩
  exact ⟨hp1, hp2, hany1, hany2, hneq⟩

lemma head_rowMap_finrank_two {d : S1Data.PlaneData} (hgood : Good d)
    (hab : abOK d = true) (hrow : headRowPairOK d = true) (k : Fin 4) :
    Module.finrank F2
      (LinearMap.range (rowMap d ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) = 2 := by
  let kf : Fin 5 := ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  have hp := headRowPairOK_props hrow k
  let p := d.rowPairs.getD k.val (0, 0)
  let g1 := d.rref.getD p.1 0
  let g2 := d.rref.getD p.2 0
  let v1 := rowLin kf (freeMaskMat (K := F2) g1)
  let v2 := rowLin kf (freeMaskMat (K := F2) g2)
  have hp1 : p.1 < d.rref.length := hp.1
  have hp2 : p.2 < d.rref.length := hp.2.1
  have hv1mem : v1 ∈ LinearMap.range (rowMap d kf) := by
    refine ⟨Pi.single ⟨p.1, hp1⟩ (1 : F2), ?_⟩
    change rowMap d kf (Pi.single ⟨p.1, hp1⟩ 1) = v1
    rw [rowMap_single]
  have hv2mem : v2 ∈ LinearMap.range (rowMap d kf) := by
    refine ⟨Pi.single ⟨p.2, hp2⟩ (1 : F2), ?_⟩
    change rowMap d kf (Pi.single ⟨p.2, hp2⟩ 1) = v2
    rw [rowMap_single]
  have hv1ne : v1 ≠ 0 := rowLin_freeMaskMat_ne_zero_of_any hp.2.2.1
  have hv2ne : v2 ≠ 0 := rowLin_freeMaskMat_ne_zero_of_any hp.2.2.2.1
  have hv12 : v1 ≠ v2 := rowLin_freeMaskMat_ne_of_distinct hp.2.2.2.2
  have hplane := ZpdAffineRank.MonomialS2.isPlane2_span_pair hv1ne hv2ne hv12
  have hspan_le : Submodule.span F2 ({v1, v2} : Set V5) ≤
      LinearMap.range (rowMap d kf) := by
    apply Submodule.span_le.mpr
    rintro x (rfl | rfl)
    · exact hv1mem
    · exact hv2mem
  have h2le : 2 ≤ Module.finrank F2 (LinearMap.range (rowMap d kf)) := by
    have hle := Submodule.finrank_mono hspan_le
    rw [hplane] at hle
    exact hle
  have hrange_le : LinearMap.range (rowMap d kf) ≤ planeW d :=
    rowMap_range_le_planeW d hgood kf
  have habp := abOK_props hab
  have hplaneW := planeW_finrank_two habp.1 habp.2.1 habp.2.2.1 habp.2.2.2.1 habp.2.2.2.2
  have hle2 : Module.finrank F2 (LinearMap.range (rowMap d kf)) ≤ 2 := by
    have hle := Submodule.finrank_mono hrange_le
    rw [hplaneW] at hle
    exact hle
  exact le_antisymm hle2 h2le
noncomputable def ellLin (d : S1Data.PlaneData) : KSpace F2 →ₗ[F2] F2 :=
  (pairF2LinearLeft (Zpd.MonomialCover11.maskVec (K := F2) d.ell)).comp
    (freeCoordEquiv F2).toLinearMap

lemma ellLin_freeMaskMat (d : S1Data.PlaneData) (g : Nat) :
    ellLin d (freeMaskMat (K := F2) g) =
      bitF2 (S1ZeroData.parityMask d.ell g) := by
  change pairF2 (Zpd.MonomialCover11.maskVec (K := F2) d.ell)
    (freeCoordEquiv F2 (freeMaskMat (K := F2) g)) = _
  rw [freeMaskMat_apply]
  exact pairF2_maskVec d.ell g

lemma row0_freeMaskMat_of_coreRow0 (d : S1Data.PlaneData)
    (hrow : coreRow0OK d = true) {g : Nat} (hg : g ∈ d.rref) :
    rowLin (0 : Fin 5) (freeMaskMat (K := F2) g) =
      ellLin d (freeMaskMat (K := F2) g) • vbNat F2 d.vmax := by
  unfold coreRow0OK at hrow
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hrow
  have hall := List.all_eq_true.mp hrow.2 g hg
  rw [rowLin_freeMaskMat_eq]
  funext j
  have hj := List.all_eq_true.mp hall j (List.mem_finRange j)
  rw [beq_iff_eq] at hj
  rw [ellLin_freeMaskMat]
  change bitF2 (rowBit g 0 j) =
    bitF2 (S1ZeroData.parityMask d.ell g) • bitF2 (d.vmax.testBit j.val)
  rw [hj]
  cases hp : S1ZeroData.parityMask d.ell g <;> cases hv : d.vmax.testBit j.val <;>
    simp only [bitF2, Bool.false_eq_true, ite_true, ite_false, one_smul, zero_smul,
      mul_one, mul_zero]

lemma row0_eq_ell_line (d : S1Data.PlaneData) (hgood : Good d)
    (hrow : coreRow0OK d = true) {C : KSpace F2} (hC : C ∈ KW (planeW d)) :
    rowLin (0 : Fin 5) C = ellLin d C • vbNat F2 d.vmax := by
  have hKW := KW_eq_spanFree_of_good hgood
  have hmem : C ∈ spanFree d.rref := by
    rw [← hKW]
    exact hC
  -- span induction
  refine Submodule.span_induction (p := fun C _ =>
      rowLin (0 : Fin 5) C = ellLin d C • vbNat F2 d.vmax) ?_ ?_ ?_ ?_ hmem
  · rintro x ⟨⟨g, hg⟩, rfl⟩
    exact row0_freeMaskMat_of_coreRow0 d hrow hg
  · simp only [map_zero, zero_smul]
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy, add_smul]
  · intro a x _ hx
    rw [map_smul, map_smul, hx]
    simp only [smul_smul, smul_eq_mul]

lemma KW_rank_le_two {d : S1Data.PlaneData} {C : KSpace F2}
    (hC : C ∈ KW (planeW d)) : C.1.rank ≤ 2 := by
  apply rank_le_two_of_rows_mem_span (u := vbNat F2 d.a) (v := vbNat F2 d.b)
  intro i
  exact hC i

def coreVmaxOK (d : S1Data.PlaneData) : Bool :=
  (d.vmax < 32) && (d.vmax != 0)

def coreEllNonzeroOK (d : S1Data.PlaneData) : Bool :=
  d.rref.any (fun g => S1ZeroData.parityMask d.ell g)

theorem coreVmaxOK_true : S1Data.coreData.all coreVmaxOK = true := rfl
theorem coreEllNonzeroOK_true : S1Data.coreData.all coreEllNonzeroOK = true := rfl

lemma ellLin_ne_zero_on_KW (d : S1Data.PlaneData) (hgood : Good d)
    (hell : coreEllNonzeroOK d = true) :
    ∃ C ∈ KW (planeW d), ellLin d C ≠ 0 := by
  unfold coreEllNonzeroOK at hell
  rcases List.any_eq_true.mp hell with ⟨g, hg, hpar⟩
  have hmem : freeMaskMat (K := F2) g ∈ KW (planeW d) := by
    have hKW := KW_eq_spanFree_of_good hgood
    change freeMaskMat (K := F2) g ∈
      KW (Submodule.span F2 {vbNat F2 d.a, vbNat F2 d.b})
    rw [hKW]
    exact freeMaskMat_mem_spanFree hg
  refine ⟨freeMaskMat (K := F2) g, hmem, ?_⟩
  rw [ellLin_freeMaskMat, hpar]
  exact one_ne_zero

lemma vbNat_ne_zero_of_vmaxOK {d : S1Data.PlaneData} (h : coreVmaxOK d = true) :
    vbNat F2 d.vmax ≠ 0 := by
  unfold coreVmaxOK at h
  simp only [Bool.and_eq_true, bne_iff_ne, pBoolTrue] at h
  exact vbNat_ne_zero_of_lt h.1 h.2

end S1
end Monomial
end ZpdAffineRank
