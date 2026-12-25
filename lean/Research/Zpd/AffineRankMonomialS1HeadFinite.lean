/- Finite head data and checks for the S1 plane bridge. -/
import Research.Zpd.AffineRankMonomialS1PlaneBridge

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Matrix
open scoped BigOperators Matrix

namespace ZpdAffineRank
namespace Monomial
namespace S1

def headCoverMasks : List Nat := [75, 116, 396, 657, 291, 538, 864, 646, 277, 169, 210, 581, 568, 166, 456, 526, 284, 77, 275, 960, 90, 85, 201, 102, 177, 184, 354, 404, 78, 240]
def headCertSels : List (List Nat) := [
  [1, 34, 2055, 131087, 2, 68, 6158, 655390, 4, 136, 22556, 720924, 8, 256, 28696, 917528, 16, 1024, 49168, 1572880],
  [4129, 8291, 20966, 541936, 12355, 20934, 25812, 2642121, 24966, 25748, 128, 2908298, 1300, 256, 512, 3670284, 1048, 1024, 2048, 6292504],
  [66660, 463116, 1249677, 4396905, 398697, 1185226, 4331369, 131072, 1310880, 4457062, 262144, 269674, 5243584, 1049036, 1048576, 1061324, 4195072, 4195096, 4194304, 4227840],
  [1, 1060898, 1319012, 1864168, 2, 1318980, 1601992, 786624, 4, 1601928, 128, 1572992, 8, 256, 512, 49408, 16, 1024, 2048, 131088],
  [1, 34, 2148, 137416, 2, 68, 6344, 262144, 4, 136, 12672, 1048576, 8, 256, 24832, 4194304, 16, 1024, 65552, 16777216],
  [47558, 45445, 43330, 301972, 45444, 41282, 37780, 798720, 41280, 33684, 8192, 1581056, 33680, 8, 32768, 4194312, 16, 32, 1552, 16777248],
  [1673610, 546881, 1145155, 1809322, 20544, 1667395, 1807274, 4096, 82240, 238506, 8192, 16384, 197536, 32780, 32768, 65536, 131104, 131120, 131072, 132640],
  [65, 195, 530823, 2847, 194, 390, 660254, 10254, 388, 796, 800780, 14348, 792, 8, 1048584, 24584, 16, 32, 4194336, 65552],
  [1, 35, 1126, 133324, 2, 102, 2252, 262144, 4, 204, 4096, 1048576, 8, 408, 16384, 4194304, 16, 784, 65536, 16777216],
  [1, 8419, 39, 76943, 2, 9414, 110, 343486, 4, 10412, 380, 465276, 8, 12760, 472, 799192, 16, 16400, 784, 2097168],
  [2146305, 532483, 2924614, 3522591, 532482, 2924550, 3260572, 1310734, 2924548, 3260444, 256, 1835020, 3260440, 8, 1024, 3145736, 16, 32, 4096, 196624],
  [1, 35, 134311, 2063, 2, 102, 165070, 10270, 4, 204, 207900, 11292, 8, 408, 262552, 14360, 16, 784, 1049360, 24592],
  [21287, 29542, 13029, 289782, 25414, 12997, 27606, 786624, 645, 27542, 128, 1572992, 2582, 256, 512, 4194560, 2072, 1024, 2048, 16778240],
  [65, 195, 2439, 131871, 194, 390, 6942, 655374, 388, 796, 12300, 917516, 792, 8, 24584, 1572872, 16, 32, 65552, 4194320],
  [65603, 467400, 1245452, 4391259, 393547, 1182062, 4325723, 131072, 1310725, 4467891, 262144, 262507, 5242902, 1061326, 1048576, 1049038, 4194328, 4210712, 4194304, 4195096],
  [65, 195, 2311, 70367, 194, 390, 6750, 213966, 388, 796, 23180, 416396, 792, 8, 29448, 1048584, 16, 32, 49168, 4194336],
  [1059, 3140, 15625, 170366, 2150, 14601, 39294, 262144, 12652, 37246, 4096, 1048576, 40980, 8192, 8652, 4194304, 32792, 32768, 33560, 16777216],
  [1, 35, 1031, 65551, 2, 102, 3086, 327710, 4, 204, 11292, 360476, 8, 408, 14360, 458776, 16, 784, 24592, 786448],
  [1, 34, 2116, 266376, 2, 68, 4232, 524288, 4, 136, 8192, 2097152, 8, 256, 32768, 8388608, 16, 1024, 131072, 33554432],
  [1599846, 1587297, 596037, 1866102, 20481, 69701, 1864054, 4096, 81925, 278902, 8192, 16384, 327702, 65920, 32768, 65536, 262168, 262680, 131072, 262144],
  [47558, 45445, 43330, 535186, 45444, 41282, 37780, 2659140, 41280, 33684, 8192, 2892480, 33680, 8, 32768, 3703680, 16, 32, 1552, 6291472],
  [1, 35, 1126, 262159, 2, 102, 2252, 1310750, 4, 204, 4096, 1441820, 8, 408, 16384, 1835032, 16, 784, 65536, 3145744],
  [1, 268291, 39, 2063, 2, 66566, 110, 10270, 4, 365580, 380, 11292, 8, 407576, 472, 14360, 16, 524304, 784, 24592],
  [65, 195, 2439, 262687, 194, 390, 6942, 1311310, 388, 796, 12300, 1442444, 792, 8, 24584, 1835784, 16, 32, 65552, 3145744],
  [1, 4130, 12388, 279016, 2, 12356, 25032, 1331392, 4, 24968, 128, 1859712, 8, 256, 512, 3145984, 16, 1024, 2048, 8388624],
  [21287, 29542, 13029, 281590, 25414, 12997, 27606, 1331392, 645, 27542, 128, 1859712, 2582, 256, 512, 3145984, 2072, 1024, 2048, 8390680],
  [4612294, 1314817, 5263427, 4382934, 1314816, 5263362, 4251862, 262144, 5263360, 4251668, 396, 1048576, 4251664, 8, 776, 4194304, 16, 32, 2064, 98320],
  [2895937, 266307, 545062, 2389076, 2629635, 545030, 2126932, 524288, 2126086, 2126868, 128, 2097152, 1300, 256, 512, 49408, 1048, 1024, 2048, 132120],
  [65, 195, 2311, 131615, 194, 390, 6750, 655950, 388, 796, 23180, 721548, 792, 8, 29448, 918280, 16, 32, 49168, 1572880],
  [2146433, 532739, 2925199, 3525159, 532866, 2925198, 3263270, 1311366, 2925324, 3263268, 4, 1835780, 3262504, 8, 16, 3145736, 2080, 32, 64, 198688]
]

def dummyPlane : S1Data.PlaneData :=
  { a := 0, b := 0, ell := 0, vmax := 0, base := [], rref := [], pivots := [],
    rExprs := [], bExprs := [], hs := [], eqs := [], ds := [], dSels := [],
    rowPairs := [] }

def headBase (i : Nat) : List Nat := (S1Data.headData.getD i dummyPlane).base

def gensOfHeadMask (m : Nat) : List Nat :=
  (List.range 10).flatMap (fun i => if m.testBit i then headBase i else [])

def selectAux : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | g :: gs, sel, i =>
      if sel.testBit i then g :: selectAux gs sel (i + 1)
      else selectAux gs sel (i + 1)

lemma mem_selectAux {gens : List Nat} {sel i x : Nat}
    (hx : x ∈ selectAux gens sel i) : x ∈ gens := by
  induction gens generalizing i with
  | nil => simp only [selectAux] at hx; cases hx
  | cons g gs ih =>
      unfold selectAux at hx
      split_ifs at hx with h
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem g (ih hmem)
      · exact List.mem_cons_of_mem g (ih hx)

def selMemCheck (gens : List Nat) (target sel : Nat) : Bool :=
  Zpd.MonomialCover11.xorMasks (selectAux gens sel 0) == target

lemma maskVec_xorMasks_mem_spanMasks_of_subset {L : List Nat} {allowed : List Nat}
    (h : ∀ x ∈ L, x ∈ allowed) :
    Zpd.MonomialCover11.maskVec (K := F2) (Zpd.MonomialCover11.xorMasks L) ∈
      Zpd.MonomialCover11.spanMasks F2 allowed := by
  rw [maskVec_xorMasks]
  induction L with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      exact (Zpd.MonomialCover11.spanMasks F2 allowed).zero_mem
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (Zpd.MonomialCover11.spanMasks F2 allowed).add_mem
        (Zpd.MonomialCover11.maskVec_mem_spanMasks
          (h x (List.mem_cons_self ..)))
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

lemma maskVec_mem_spanMasks_of_selMemCheck {gens : List Nat} {target sel : Nat}
    (h : selMemCheck gens target sel = true) :
    Zpd.MonomialCover11.maskVec (K := F2) target ∈
      Zpd.MonomialCover11.spanMasks F2 gens := by
  have hx : Zpd.MonomialCover11.xorMasks (selectAux gens sel 0) = target := beq_iff_eq.mp h
  have hmem : ∀ x ∈ selectAux gens sel 0, x ∈ gens := fun x hx' => mem_selectAux hx'
  have hsub := maskVec_xorMasks_mem_spanMasks_of_subset hmem
  rw [hx] at hsub
  exact hsub

def coverCertOK : Bool :=
  (headCoverMasks.zip headCertSels).all (fun ms =>
    let gens := gensOfHeadMask ms.1
    let sels := ms.2
    (sels.length == 20) &&
      (List.finRange 20).all (fun k =>
        selMemCheck gens (2 ^ k.val) (sels.getD k.val 0)))

def coverCombOK : Bool :=
  (List.range 1024).all (fun m =>
    headCoverMasks.any (fun s => (m &&& s) == s || (m &&& s) == 0))

theorem coverCertOK_true : coverCertOK = true := rfl
theorem coverCombOK_true : coverCombOK = true := rfl

lemma headCoverMasks_length : headCoverMasks.length = 30 := rfl
lemma headCertSels_length : headCertSels.length = 30 := rfl

lemma spanMasks_gensOfHeadMask_eq_top {m : Nat} (hm : m ∈ headCoverMasks) :
    Zpd.MonomialCover11.spanMasks F2 (gensOfHeadMask m) = ⊤ := by
  rw [List.mem_iff_get] at hm
  rcases hm with ⟨j, rfl⟩
  have hlen1 : j.val < headCoverMasks.length := j.isLt
  have hlen2 : j.val < headCertSels.length := by
    rw [headCertSels_length]
    exact lt_of_lt_of_le hlen1 (le_of_eq headCoverMasks_length)
  let jf : Fin (headCoverMasks.zip headCertSels).length :=
    ⟨j.val, by rw [List.length_zip]; exact lt_min hlen1 hlen2⟩
  have hpair : (headCoverMasks.zip headCertSels)[jf.val]'jf.isLt =
      (headCoverMasks[j.val]'hlen1, headCertSels[j.val]'hlen2) := by
    rw [List.getElem_zip]
  have hmemzip : (headCoverMasks[j.val]'hlen1, headCertSels[j.val]'hlen2) ∈
      headCoverMasks.zip headCertSels := by
    rw [List.mem_iff_get]
    refine ⟨jf, ?_⟩
    change (headCoverMasks.zip headCertSels)[jf.val]'jf.isLt = _
    exact hpair
  have hall' := List.all_eq_true.mp coverCertOK_true _ hmemzip
  change (let gens := gensOfHeadMask (headCoverMasks[j.val]'hlen1);
      let sels := headCertSels[j.val]'hlen2;
      (sels.length == 20) && (List.finRange 20).all (fun k =>
        selMemCheck gens (2 ^ k.val) (sels.getD k.val 0))) = true at hall'
  simp only [Bool.and_eq_true] at hall'
  apply Zpd.MonomialCover11.span_eq_top_of_units
  intro k
  rw [← Zpd.MonomialCover11.maskVec_two_pow k]
  apply maskVec_mem_spanMasks_of_selMemCheck
  have hk := List.all_eq_true.mp hall'.2 k (List.mem_finRange k)
  rw [← hk]
  rfl
def maskOfBits10 (b : Fin 10 → Bool) : Nat :=
  (Nat.bit (b 0) (Nat.bit (b 1) (Nat.bit (b 2) (Nat.bit (b 3) (Nat.bit (b 4) (Nat.bit (b 5) (Nat.bit (b 6) (Nat.bit (b 7) (Nat.bit (b 8) (Nat.bit (b 9) 0))))))))))

lemma maskOfBits10_testBit (b : Fin 10 → Bool) (j : Fin 10) :
    (maskOfBits10 b).testBit j.val = b j := by
  fin_cases j <;>
    simp only [maskOfBits10, Nat.testBit_bit_zero, Nat.testBit_bit_succ] <;>
    first | rfl | (congr 1; exact Fin.ext rfl)

lemma maskOfBits10_lt (b : Fin 10 → Bool) : maskOfBits10 b < 2 ^ 10 := by
  unfold maskOfBits10
  repeat rw [Nat.bit_lt_two_pow_succ_iff]
  norm_num

def zeroOnHeadBase (w i : Nat) : Bool :=
  (headBase i).all (fun g => !(S1ZeroData.parityMask w g))

lemma headBase_get (i : Nat) (hi : i < 10) :
    headBase i = (S1Data.headData.get ⟨i, by rw [headData_length]; exact hi⟩).base := by
  unfold headBase
  rw [List.getD_eq_getElem S1Data.headData dummyPlane (by rw [headData_length]; exact hi)]
  rfl

lemma gensOfHeadMask_mem {m : Nat} {g : Nat} (hg : g ∈ gensOfHeadMask m) :
    ∃ i : Nat, i < 10 ∧ m.testBit i = true ∧ g ∈ headBase i := by
  unfold gensOfHeadMask at hg
  rcases List.mem_flatMap.mp hg with ⟨i, hi, hgi⟩
  rw [List.mem_range] at hi
  by_cases hbit : m.testBit i = true
  · rw [if_pos hbit] at hgi
    exact ⟨i, hi, hbit, hgi⟩
  · rw [if_neg hbit] at hgi
    cases hgi

lemma bitF2_inj {a b : Bool} (h : bitF2 a = bitF2 b) : a = b := by
  cases a <;> cases b
  · rfl
  · simp only [bitF2, ite_false, ite_true] at h
    exact absurd h.symm one_ne_zero
  · simp only [bitF2, ite_false, ite_true] at h
    exact absurd h one_ne_zero
  · rfl

lemma parityMask_two_pow (w : Nat) (k : Fin 20) :
    S1ZeroData.parityMask w (2 ^ k.val) = w.testBit k.val := by
  have h1 := pairF2_maskVec w (2 ^ k.val)
  have h2 := pairF2_pow_left w k
  have hcomm := pairF2_comm (Zpd.MonomialCover11.maskVec (K := F2) (2 ^ k.val))
    (Zpd.MonomialCover11.maskVec (K := F2) w)
  have hbit : bitF2 (S1ZeroData.parityMask w (2 ^ k.val)) =
      bitF2 (w.testBit k.val) :=
    h1.symm.trans (hcomm.symm.trans h2)
  exact bitF2_inj hbit

noncomputable def parityLin (m : Nat) : (Fin 20 → F2) →ₗ[F2] F2 :=
  pairF2LinearLeft (Zpd.MonomialCover11.maskVec (K := F2) m)

lemma parityLin_maskVec (m g : Nat) :
    parityLin m (Zpd.MonomialCover11.maskVec (K := F2) g) =
      bitF2 (S1ZeroData.parityMask m g) := by
  unfold parityLin
  exact pairF2_maskVec m g

lemma mask_eq_zero_of_parityLin_zero {m : Nat} (hm : m < 2 ^ 20)
    (hzero : ∀ v : Fin 20 → F2, parityLin m v = 0) : m = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 20
  · let kf : Fin 20 := ⟨k, hk⟩
    have h0 := hzero (Pi.single kf (1 : F2))
    rw [← Zpd.MonomialCover11.maskVec_two_pow kf, parityLin_maskVec] at h0
    have hfalse := (bitF2_eq_zero_iff _).mp h0
    rw [parityMask_two_pow] at hfalse
    rw [hfalse]
    exact (Nat.zero_testBit k).symm
  · have hk20 : 20 ≤ k := Nat.le_of_not_gt hk
    have hfalse : m.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hk20))
    rw [hfalse]
    exact (Nat.zero_testBit k).symm

lemma mask_eq_zero_of_span_kill {m : Nat} (hm : m < 2 ^ 20)
    {gens : List Nat} (hspan : Zpd.MonomialCover11.spanMasks F2 gens = ⊤)
    (hkill : ∀ g ∈ gens, S1ZeroData.parityMask m g = false) : m = 0 := by
  apply mask_eq_zero_of_parityLin_zero hm
  intro v
  have hzero : ∀ g ∈ gens, parityLin m (Zpd.MonomialCover11.maskVec (K := F2) g) = 0 := by
    intro g hg
    rw [parityLin_maskVec, hkill g hg]
    rfl
  have hspanzero := Zpd.MonomialCover11.sigma_eq_zero_on_spanMasks (parityLin m) hzero
  have hv : v ∈ Zpd.MonomialCover11.spanMasks F2 gens := by
    rw [hspan]
    exact Submodule.mem_top
  exact hspanzero v hv

lemma head_mask_no_cover (u v : Nat) (hu_lt : u < 2 ^ 20) (hv_lt : v < 2 ^ 20)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) :
    ∃ i : Nat, i < 10 ∧ zeroOnHeadBase u i = false ∧ zeroOnHeadBase v i = false := by
  by_contra hno
  have hcover : ∀ i : Nat, i < 10 →
      zeroOnHeadBase u i = true ∨ zeroOnHeadBase v i = true := by
    intro i hi
    by_contra hb
    apply hno
    have h1 : zeroOnHeadBase u i ≠ true := fun h => hb (Or.inl h)
    have h2 : zeroOnHeadBase v i ≠ true := fun h => hb (Or.inr h)
    have hu_false : zeroOnHeadBase u i = false := by
      cases h : zeroOnHeadBase u i with
      | false => rfl
      | true => exact absurd h h1
    have hv_false : zeroOnHeadBase v i = false := by
      cases h : zeroOnHeadBase v i with
      | false => rfl
      | true => exact absurd h h2
    exact ⟨i, hi, hu_false, hv_false⟩
  let m := maskOfBits10 (fun i : Fin 10 => zeroOnHeadBase u i.val)
  have hm_lt : m < 1024 := by
    have := maskOfBits10_lt (fun i : Fin 10 => zeroOnHeadBase u i.val)
    norm_num at this ⊢
    exact this
  have hcomb := List.all_eq_true.mp coverCombOK_true m (List.mem_range.mpr hm_lt)
  rcases List.any_eq_true.mp hcomb with ⟨s, hs_mem, hscond⟩
  have hspan := spanMasks_gensOfHeadMask_eq_top hs_mem
  have hm_bit : ∀ i : Fin 10, m.testBit i.val = zeroOnHeadBase u i.val := by
    intro i
    exact maskOfBits10_testBit (fun j : Fin 10 => zeroOnHeadBase u j.val) i
  simp only [Bool.or_eq_true, beq_iff_eq] at hscond
  rcases hscond with hsub | hdisj
  ·
    apply hu0
    apply mask_eq_zero_of_span_kill hu_lt hspan
    intro g hg
    rcases gensOfHeadMask_mem hg with ⟨i, hi10, hbit, hgi⟩
    have hbitm : m.testBit i = true := by
      have hland := congrArg (fun n : Nat => n.testBit i) hsub
      rw [Nat.testBit_land m s i, hbit] at hland
      simp only [Bool.and_true] at hland
      exact hland
    let ifin : Fin 10 := ⟨i, hi10⟩
    have hz : zeroOnHeadBase u i = true := by
      have := hm_bit ifin
      change m.testBit ifin.val = zeroOnHeadBase u ifin.val at this
      rw [show m.testBit i = true from hbitm] at this
      exact this.symm
    unfold zeroOnHeadBase at hz
    have hall := List.all_eq_true.mp hz g hgi
    cases hp : S1ZeroData.parityMask u g with
    | false => rfl
    | true => rw [hp] at hall; exact Bool.noConfusion hall
  · apply hv0
    apply mask_eq_zero_of_span_kill hv_lt hspan
    intro g hg
    rcases gensOfHeadMask_mem hg with ⟨i, hi10, hbit, hgi⟩
    have hzero_u_false : zeroOnHeadBase u i = false := by
      have hzi : (m &&& s).testBit i = false := by
        have hz0 := congrArg (fun n : Nat => n.testBit i) hdisj
        rw [hz0]
        exact Nat.zero_testBit i
      have hbit_i : (m &&& s).testBit i = (m.testBit i && s.testBit i) := Nat.testBit_land m s i
      rw [hbit_i, hbit] at hzi
      simp only [Bool.and_true] at hzi
      have hmi : zeroOnHeadBase u i = false := by
        have h := hm_bit ⟨i, hi10⟩
        change m.testBit i = zeroOnHeadBase u i at h
        rw [hzi] at h
        exact h.symm
      exact hmi
    have hcoveri := hcover i hi10
    have hz_v : zeroOnHeadBase v i = true := by
      rcases hcoveri with hu_t | hv_t
      · rw [hzero_u_false] at hu_t; exact Bool.noConfusion hu_t
      · exact hv_t
    unfold zeroOnHeadBase at hz_v
    have hall := List.all_eq_true.mp hz_v g hgi
    cases hp : S1ZeroData.parityMask v g with
    | false => rfl
    | true => rw [hp] at hall; exact Bool.noConfusion hall

end S1
end Monomial
end ZpdAffineRank

