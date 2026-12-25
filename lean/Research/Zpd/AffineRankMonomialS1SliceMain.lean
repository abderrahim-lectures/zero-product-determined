/- Main linear-algebra lemmas for the S1 slice classification. -/
import Research.Zpd.AffineRankMonomialS1Criteria
import Research.Zpd.AffineRankMonomialS1ParityExtra
import Research.Zpd.AffineRankMonomialS1Slice

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Matrix
open scoped BigOperators Matrix

namespace ZpdAffineRank
namespace Monomial
namespace S1

def ek (k : Fin 5) : V5 := fun i => if i = k then 1 else 0

lemma sum_ek_mul (k : Fin 5) (C : Mat5 F2) (j : Fin 5) :
    (∑ i : Fin 5, ek k i * C i j) = C k j := by
  rw [Finset.sum_eq_single k]
  · change (if k = k then (1 : F2) else 0) * C k j = C k j
    rw [if_pos rfl, one_mul]
  · intro i _ hik
    change (if i = k then (1 : F2) else 0) * C i j = 0
    rw [if_neg hik, zero_mul]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

lemma Ew_iff_rank_or_row (k : Fin 5) (C : KSpace F2) :
    C ∈ Ew (ek k) ↔
      C.1.rank ≤ 1 ∨ (C.1.rank = 2 ∧ rowLin k C ≠ 0) := by
  constructor
  · intro h
    rcases h with h1 | ⟨h2, j, hsum⟩
    · exact Or.inl h1
    · right
      refine ⟨h2, ?_⟩
      intro hrow
      apply hsum
      rw [sum_ek_mul]
      have := congrFun hrow j
      exact this
  · intro h
    rcases h with h1 | ⟨h2, hrow⟩
    · exact Or.inl h1
    · right
      refine ⟨h2, ?_⟩
      by_contra hno
      apply hrow
      funext j
      change C.1 k j = 0
      have hsumzero : (∑ i : Fin 5, ek k i * C.1 i j) = 0 := by
        by_contra hne
        exact hno ⟨j, hne⟩
      rwa [sum_ek_mul] at hsumzero

lemma triple_alt {k : Nat} (u v ell : (Fin k → F2) →ₗ[F2] F2)
    (hno : ¬ ∃ x : Fin k → F2, u x = 1 ∧ v x = 1 ∧ ell x = 1) :
    u = 0 ∨ v = 0 ∨ ell = 0 ∨ u + v + ell = 0 := by
  by_contra hnot
  have hu : u ≠ 0 := fun h => hnot (Or.inl h)
  have hv : v ≠ 0 := fun h => hnot (Or.inr (Or.inl h))
  have hell : ell ≠ 0 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
  have hw : u + v + ell ≠ 0 := fun h => hnot (Or.inr (Or.inr (Or.inr h)))
  have hx_exists : ∃ x : Fin k → F2, u x = 1 ∧ v x = 1 ∧ ell x = 1 := by
    by_cases huv_eq : u = v
    · by_cases hul : u = ell
      · obtain ⟨x, hx⟩ := exists_dual_eq_one u hu
        exact ⟨x, hx, by rw [← huv_eq]; exact hx, by rw [← hul]; exact hx⟩
      · obtain ⟨x, hx1, hx2⟩ := exists_u1_v1 u ell hu hell hul
        exact ⟨x, hx1, by rw [← huv_eq]; exact hx1, hx2⟩
    · obtain ⟨x0, hx0u, hx0v⟩ := exists_u1_v1 u v hu hv huv_eq
      by_cases hell0 : ell x0 = 1
      · exact ⟨x0, hx0u, hx0v, hell0⟩
      · have hell0zero : ell x0 = 0 := by
          rcases f2_eq_zero_or_one (ell x0) with h | h
          · exact h
          · exact absurd h hell0
        have hz_exists : ∃ z : Fin k → F2, u z = 0 ∧ v z = 0 ∧ ell z = 1 := by
          by_contra hzno
          have hkill : ∀ z : Fin k → F2, u z = 0 → v z = 0 → ell z = 0 := by
            intro z hu0 hv0
            rcases f2_eq_zero_or_one (ell z) with h | h
            · exact h
            · exact absurd ⟨z, hu0, hv0, h⟩ hzno
          obtain ⟨x, hxu, hxv⟩ := exists_u1_v0 u v hu huv_eq
          obtain ⟨y, hyu, hyv⟩ := exists_u0_v1 u v hv huv_eq
          have hspan : ∀ z : Fin k → F2,
              ell z = u z * ell x + v z * ell y := by
            intro z
            let c := u z
            let d := v z
            let h : Fin k → F2 := z + c • x + d • y
            have hhu : u h = 0 := by
              change u (z + c • x + d • y) = 0
              rw [map_add, map_add, map_smul, map_smul, hxu, hyu]
              change u z + c * 1 + d * 0 = 0
              rw [mul_one, mul_zero, add_zero]
              change c + c = 0
              exact CharTwo.add_self_eq_zero c
            have hhv : v h = 0 := by
              change v (z + c • x + d • y) = 0
              rw [map_add, map_add, map_smul, map_smul, hxv, hyv]
              change v z + c * 0 + d * 1 = 0
              rw [mul_one, mul_zero, add_zero]
              change d + d = 0
              exact CharTwo.add_self_eq_zero d
            have hhell : ell h = 0 := hkill h hhu hhv
            have hc : c • x + c • x = 0 := by
              rw [← add_smul]
              rw [show c + c = 0 from CharTwo.add_self_eq_zero c, zero_smul]
            have hd : d • y + d • y = 0 := by
              rw [← add_smul]
              rw [show d + d = 0 from CharTwo.add_self_eq_zero d, zero_smul]
            have hzval : z = h + c • x + d • y := by
              change z = (z + c • x + d • y) + c • x + d • y
              calc z = z + (c • x + c • x) + (d • y + d • y) := by
                    rw [hc, hd]; abel
                _ = (z + c • x + d • y) + c • x + d • y := by abel
            calc ell z = ell (h + c • x + d • y) := by rw [hzval]
              _ = ell h + ell (c • x) + ell (d • y) := by rw [map_add, map_add]
              _ = 0 + c * ell x + d * ell y := by rw [map_smul, map_smul, hhell, smul_eq_mul, smul_eq_mul]
              _ = c * ell x + d * ell y := by rw [zero_add]
              _ = u z * ell x + v z * ell y := rfl
          rcases f2_eq_zero_or_one (ell x) with ha | ha <;>
            rcases f2_eq_zero_or_one (ell y) with hb | hb
          · apply hell
            apply LinearMap.ext
            intro z
            change ell z = (0 : F2)
            have hz := hspan z
            rw [ha, hb] at hz
            rw [hz]
            simp only [mul_zero, add_zero]
          · have hlv : ell = v := by
              apply LinearMap.ext
              intro z
              have hz := hspan z
              rw [ha, hb] at hz
              rw [hz]
              change u z * 0 + v z * 1 = v z
              rw [mul_one, mul_zero, zero_add]
            have hcontra : ell x0 = v x0 := by rw [hlv]
            rw [hell0zero, hx0v] at hcontra
            exact one_ne_zero hcontra.symm
          · have hlu : ell = u := by
              apply LinearMap.ext
              intro z
              have hz := hspan z
              rw [ha, hb] at hz
              rw [hz]
              change u z * 1 + v z * 0 = u z
              rw [mul_one, mul_zero, add_zero]
            have hcontra : ell x0 = u x0 := by rw [hlu]
            rw [hell0zero, hx0u] at hcontra
            exact one_ne_zero hcontra.symm
          · have huv_form : ell = u + v := by
              apply LinearMap.ext
              intro z
              have hz := hspan z
              rw [ha, hb] at hz
              rw [hz]
              change u z * 1 + v z * 1 = (u + v) z
              rw [LinearMap.add_apply]
              rw [mul_one, mul_one]
            have hzero : u + v + ell = 0 := by
              apply LinearMap.ext
              intro z
              rw [huv_form]
              change ((u + v) + (u + v)) z = 0
              rw [LinearMap.add_apply]
              exact CharTwo.add_self_eq_zero ((u + v) z)
            exact hw hzero
        rcases hz_exists with ⟨z, hzu, hzv, hzell⟩
        refine ⟨x0 + z, ?_, ?_, ?_⟩
        · rw [map_add, hx0u, hzu, add_zero]
        · rw [map_add, hx0v, hzv, add_zero]
        · rw [map_add, hell0zero, hzell, zero_add]
  exact hno hx_exists
def headD (i : Fin 10) : S1Data.PlaneData :=
  S1Data.headData.get ⟨i.val, by rw [headData_length]; exact i.isLt⟩

def coreD (i : Fin 15) : S1Data.PlaneData :=
  S1Data.coreData.get ⟨i.val, by rw [coreData_length]; exact i.isLt⟩

lemma good_headD (i : Fin 10) : Good (headD i) :=
  good_of_mem_head (List.getElem_mem (l := S1Data.headData) (n := i.val) (h := by rw [headData_length]; exact i.isLt))

lemma good_coreD (i : Fin 15) : Good (coreD i) :=
  good_of_mem_core (List.getElem_mem (l := S1Data.coreData) (n := i.val) (h := by rw [coreData_length]; exact i.isLt))

lemma headD_abOK (i : Fin 10) : abOK (headD i) = true :=
  List.all_eq_true.mp headABOK _ (List.getElem_mem _)

lemma headD_rowPairOK (i : Fin 10) : headRowPairOK (headD i) = true :=
  List.all_eq_true.mp headRowPairOK_true _ (List.getElem_mem _)

lemma coreD_row0OK (i : Fin 15) : coreRow0OK (coreD i) = true :=
  List.all_eq_true.mp coreRow0OK_true _ (List.getElem_mem _)

lemma coreD_vmaxOK (i : Fin 15) : coreVmaxOK (coreD i) = true :=
  List.all_eq_true.mp coreVmaxOK_true _ (List.getElem_mem _)

lemma coreD_ellNonzeroOK (i : Fin 15) : coreEllNonzeroOK (coreD i) = true :=
  List.all_eq_true.mp coreEllNonzeroOK_true _ (List.getElem_mem _)

lemma head_plane_alt (i : Fin 10) (k : Fin 4)
    (u v : Module.Dual F2 (KSpace F2))
    (havoid : ∀ C : KSpace F2, u C = 1 → v C = 1 →
      C ∉ Ew (ek ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) :
    (∀ C ∈ KW (planeW (headD i)), u C = 0) ∨
      (∀ C ∈ KW (planeW (headD i)), v C = 0) := by
  let d := headD i
  have hgood : Good d := good_headD i
  by_contra hnot
  have hu_not : ∃ C ∈ KW (planeW d), u C ≠ 0 := by
    by_contra hcon
    apply hnot
    left
    intro C hC
    by_contra hne
    exact hcon ⟨C, hC, hne⟩
  have hv_not : ∃ C ∈ KW (planeW d), v C ≠ 0 := by
    by_contra hcon
    apply hnot
    right
    intro C hC
    by_contra hne
    exact hcon ⟨C, hC, hne⟩
  have hu_pb : pullback u d ≠ 0 := pullback_ne_zero_of_restrict_ne u d hgood hu_not
  have hv_pb : pullback v d ≠ 0 := pullback_ne_zero_of_restrict_ne v d hgood hv_not
  let kf : Fin 5 := ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  have hrowdim : Module.finrank F2 (LinearMap.range (rowMap d kf)) = 2 :=
    head_rowMap_finrank_two hgood (headD_abOK i) (headD_rowPairOK i) k
  obtain ⟨c, hcu, hcv, hrowne⟩ :=
    exists_slice_point (pullback u d) (pullback v d) hu_pb hv_pb (rowMap d kf) hrowdim
  let C : KSpace F2 := basisLin d c
  have hCK : C ∈ KW (planeW d) := by
    change basisLin d c ∈ KW (planeW d)
    rw [← basisLin_range d hgood]
    exact ⟨c, rfl⟩
  have huC : u C = 1 := by
    change pullback u d c = 1
    exact hcu
  have hvC : v C = 1 := by
    change pullback v d c = 1
    exact hcv
  have hrowC : rowLin kf C ≠ 0 := by
    rw [← rowMap_eq_rowLin_basisLin d kf c]
    exact hrowne
  have hrk := KW_rank_le_two hCK
  apply havoid C huC hvC
  rw [Ew_iff_rank_or_row]
  by_cases hle1 : C.1.rank ≤ 1
  · exact Or.inl hle1
  · right
    have hge2 : 2 ≤ C.1.rank := by
      by_contra hlt
      apply hle1
      exact Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    refine ⟨le_antisymm hrk hge2, hrowC⟩

lemma core_plane_alt (i : Fin 15)
    (u v : Module.Dual F2 (KSpace F2))
    (havoid : ∀ C : KSpace F2, u C = 1 → v C = 1 →
      C ∉ Ew (ek (0 : Fin 5))) :
    (∀ C ∈ KW (planeW (coreD i)), u C = 0) ∨
      (∀ C ∈ KW (planeW (coreD i)), v C = 0) ∨
      (∀ C ∈ KW (planeW (coreD i)), u C + v C = ellLin (coreD i) C) := by
  let d := coreD i
  have hgood : Good d := good_coreD i
  have hrow0 : coreRow0OK d = true := coreD_row0OK i
  have hvmax : coreVmaxOK d = true := coreD_vmaxOK i
  have hellnz : coreEllNonzeroOK d = true := coreD_ellNonzeroOK i
  have hno_point : ∀ C ∈ KW (planeW d), u C = 1 → v C = 1 →
      ellLin d C = 1 → False := by
    intro C hC hu1 hv1 hell1
    have hE : C ∈ Ew (ek (0 : Fin 5)) := by
      rw [Ew_iff_rank_or_row]
      have hrk := KW_rank_le_two hC
      by_cases hle1 : C.1.rank ≤ 1
      · exact Or.inl hle1
      · right
        have hge2 : 2 ≤ C.1.rank := by
          by_contra hlt
          apply hle1
          exact Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
        refine ⟨le_antisymm hrk hge2, ?_⟩
        rw [row0_eq_ell_line d hgood hrow0 hC, hell1, one_smul]
        exact vbNat_ne_zero_of_vmaxOK hvmax
    exact havoid C hu1 hv1 hE
  let pu := pullback u d
  let pv := pullback v d
  let pe : (Fin d.rref.length → F2) →ₗ[F2] F2 :=
    (ellLin d).comp (basisLin d)
  have hno_triple : ¬ ∃ c : Fin d.rref.length → F2,
      pu c = 1 ∧ pv c = 1 ∧ pe c = 1 := by
    rintro ⟨c, h1, h2, h3⟩
    have hCK : basisLin d c ∈ KW (planeW d) := by
      rw [← basisLin_range d hgood]
      exact ⟨c, rfl⟩
    have hu1 : u (basisLin d c) = 1 := h1
    have hv1 : v (basisLin d c) = 1 := h2
    have hell1 : ellLin d (basisLin d c) = 1 := h3
    exact hno_point (basisLin d c) hCK hu1 hv1 hell1
  rcases triple_alt pu pv pe hno_triple with hpu | hpv | hpe | hsum
  · left
    intro C hC
    rw [← basisLin_range d hgood] at hC
    rcases hC with ⟨c, rfl⟩
    change pu c = 0
    rw [hpu]
    rfl
  · right; left
    intro C hC
    rw [← basisLin_range d hgood] at hC
    rcases hC with ⟨c, rfl⟩
    change pv c = 0
    rw [hpv]
    rfl
  · exfalso
    obtain ⟨C, hC, hne⟩ := ellLin_ne_zero_on_KW d hgood hellnz
    rw [← basisLin_range d hgood] at hC
    rcases hC with ⟨c, rfl⟩
    apply hne
    change pe c = 0
    rw [hpe]
    rfl
  · right; right
    intro C hC
    rw [← basisLin_range d hgood] at hC
    rcases hC with ⟨c, rfl⟩
    have hc : (pu + pv + pe) c = 0 := by
      rw [hsum]
      change (0 : F2) = 0
      rfl
    rw [LinearMap.add_apply, LinearMap.add_apply] at hc
    have heq : pu c + pv c = pe c := eq_of_add_eq_zero_char2 hc
    change pu c + pv c = pe c
    exact heq
lemma headBase_eq_headD (i : Fin 10) : headBase i.val = (headD i).base := by
  unfold headD headBase
  rw [List.getD_eq_getElem S1Data.headData dummyPlane (by rw [headData_length]; exact i.isLt)]
  rfl

lemma small_base_lt {d : S1Data.PlaneData} (hgood : Good d) {g : Nat}
    (hg : g ∈ d.base) : g < 2 ^ 20 :=
  pBoolElim (List.all_eq_true.mp hgood.2.2.2.2.2.1 g hg)

lemma zeroOnHeadBase_of_kills (i : Fin 10) (u : Module.Dual F2 (KSpace F2))
    (hk : ∀ C ∈ KW (planeW (headD i)), u C = 0) :
    zeroOnHeadBase (dualMask u) i.val = true := by
  have hgood := good_headD i
  have hrows : rowsOK (headD i) = true := hgood.1
  unfold zeroOnHeadBase
  apply List.all_eq_true.mpr
  intro g hg
  have hg' : g ∈ (headD i).base := by
    rw [← headBase_eq_headD i]
    exact hg
  have hmem : freeMaskMat (K := F2) g ∈ KW (planeW (headD i)) :=
    freeMaskMat_mem_KW_of_rowsOK hrows hg'
  have hzero := hk _ hmem
  have hglt : g < 2 ^ 20 := small_base_lt hgood hg'
  rw [dualMask_eval u g hglt] at hzero
  have hfalse := (bitF2_eq_zero_iff _).mp hzero
  rw [hfalse]
  rfl

lemma head_pair_no_avoid (k : Fin 4) (u v : Module.Dual F2 (KSpace F2))
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ C : KSpace F2, u C = 1 ∧ v C = 1 ∧
      C ∈ Ew (ek ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) := by
  by_contra hno
  have havoid : ∀ C : KSpace F2, u C = 1 → v C = 1 →
      C ∉ Ew (ek ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) := by
    intro C h1 h2 hE
    exact hno ⟨C, h1, h2, hE⟩
  have hall : ∀ i : Fin 10,
      zeroOnHeadBase (dualMask u) i.val = true ∨
        zeroOnHeadBase (dualMask v) i.val = true := by
    intro i
    rcases head_plane_alt i k u v havoid with huK | hvK
    · left
      exact zeroOnHeadBase_of_kills i u huK
    · right
      exact zeroOnHeadBase_of_kills i v hvK
  have humask0 : dualMask u ≠ 0 := fun h => hu ((dualMask_zero_iff u).mp h)
  have hvmask0 : dualMask v ≠ 0 := fun h => hv ((dualMask_zero_iff v).mp h)
  have huvmask : dualMask u ≠ dualMask v := fun h => huv (dualMask_injective h)
  obtain ⟨i, hi10, huf, hvf⟩ :=
    head_mask_no_cover (dualMask u) (dualMask v) (dualMask_lt u) (dualMask_lt v)
      humask0 hvmask0 huvmask
  have hcover := hall ⟨i, hi10⟩
  rcases hcover with hzu | hzv
  · rw [hzu] at huf
    exact Bool.noConfusion huf
  · rw [hzv] at hvf
    exact Bool.noConfusion hvf
lemma coreData_pairs :
    S1Data.coreData.map (fun d => (d.base, d.ell)) =
      S1ZeroData.coreBases.zip S1ZeroData.coreElls := rfl

lemma cond0_of_kills (d : S1Data.PlaneData) (hgood : Good d)
    (u v : Module.Dual F2 (KSpace F2))
    (hk : ∀ C ∈ KW (planeW d), u C = 0) :
    S1ZeroData.cond0B (dualMask u) (dualMask v) d.base = true := by
  unfold S1ZeroData.cond0B
  apply List.all_eq_true.mpr
  intro g hg
  have hglt := small_base_lt hgood hg
  have hmem := freeMaskMat_mem_KW_of_rowsOK hgood.1 hg
  have hu0 := hk _ hmem
  rw [dualMask_eval u g hglt] at hu0
  have hfalse := (bitF2_eq_zero_iff _).mp hu0
  rw [S1ZeroData.opt0_eq_parity (dualMask u) (dualMask v) g hglt, hfalse]
  rfl

lemma cond1_of_kills (d : S1Data.PlaneData) (hgood : Good d)
    (u v : Module.Dual F2 (KSpace F2))
    (hk : ∀ C ∈ KW (planeW d), v C = 0) :
    S1ZeroData.cond1B (dualMask u) (dualMask v) d.base = true := by
  unfold S1ZeroData.cond1B
  apply List.all_eq_true.mpr
  intro g hg
  have hglt := small_base_lt hgood hg
  have hmem := freeMaskMat_mem_KW_of_rowsOK hgood.1 hg
  have hv0 := hk _ hmem
  rw [dualMask_eval v g hglt] at hv0
  have hfalse := (bitF2_eq_zero_iff _).mp hv0
  rw [S1ZeroData.opt1_eq_parity (dualMask u) (dualMask v) g hglt, hfalse]
  rfl

lemma cond2_of_relation (d : S1Data.PlaneData) (hgood : Good d)
    (u v : Module.Dual F2 (KSpace F2))
    (hrel : ∀ C ∈ KW (planeW d), u C + v C = ellLin d C) :
    S1ZeroData.cond2B (dualMask u) (dualMask v) d.base d.ell = true := by
  unfold S1ZeroData.cond2B
  apply List.all_eq_true.mpr
  intro g hg
  have hglt := small_base_lt hgood hg
  have hmem := freeMaskMat_mem_KW_of_rowsOK hgood.1 hg
  have hval := hrel _ hmem
  rw [dualMask_eval u g hglt, dualMask_eval v g hglt, ellLin_freeMaskMat] at hval
  have hbne : bitF2 (S1ZeroData.parityMask (dualMask u) g !=
      S1ZeroData.parityMask (dualMask v) g) =
      bitF2 (S1ZeroData.parityMask d.ell g) := by
    rw [f2_if_bne]
    exact hval
  have hbeq := bitF2_inj hbne
  rw [S1ZeroData.opt2_eq_parity (dualMask u) (dualMask v) g hglt]
  have hrhs : S1ZeroData.optRhs 2 d.ell g = S1ZeroData.parityMask d.ell g := rfl
  rw [hrhs, hbeq]
  exact beq_self_eq_true _

lemma zero_pair_no_avoid (u v : Module.Dual F2 (KSpace F2))
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ C : KSpace F2, u C = 1 ∧ v C = 1 ∧ C ∈ Ew (ek (0 : Fin 5)) := by
  by_contra hno
  have havoid : ∀ C : KSpace F2, u C = 1 → v C = 1 →
      C ∉ Ew (ek (0 : Fin 5)) := by
    intro C h1 h2 hE
    exact hno ⟨C, h1, h2, hE⟩
  have hcond : ∀ i : Fin 15,
      S1ZeroData.planeCondB (dualMask u) (dualMask v)
        (coreD i).base (coreD i).ell = true := by
    intro i
    let d := coreD i
    have hgood := good_coreD i
    change S1ZeroData.planeCondB (dualMask u) (dualMask v)
      d.base d.ell = true
    rcases core_plane_alt i u v havoid with huK | hvK | hrel
    · have h0 := cond0_of_kills d hgood u v huK
      unfold S1ZeroData.planeCondB
      simp only [h0, Bool.true_or]
    · have h1 := cond1_of_kills d hgood u v hvK
      unfold S1ZeroData.planeCondB
      simp only [h1, Bool.or_true, Bool.true_or]
    · have h2 := cond2_of_relation d hgood u v hrel
      unfold S1ZeroData.planeCondB
      simp only [h2, Bool.or_true, Bool.true_or]
  have hum0 : dualMask u ≠ 0 := fun h => hu ((dualMask_zero_iff u).mp h)
  have hvm0 : dualMask v ≠ 0 := fun h => hv ((dualMask_zero_iff v).mp h)
  have huvm : dualMask u ≠ dualMask v := fun h => huv (dualMask_injective h)
  obtain ⟨B, ell, hmemzip, hfalse⟩ :=
    S1ZeroBridge.zeroCore_masks_exists_refuting_plane
      (dualMask u) (dualMask v) (dualMask_lt u) (dualMask_lt v) hum0 hvm0 huvm
  rw [← coreData_pairs] at hmemzip
  rcases List.mem_map.mp hmemzip with ⟨d, hdmem, hpair⟩
  rcases List.mem_iff_get.mp hdmem with ⟨j, hjget⟩
  have hj15 : j.val < 15 := lt_of_lt_of_le j.isLt (le_of_eq coreData_length)
  let ifin : Fin 15 := ⟨j.val, hj15⟩
  have hd_eq : d = coreD ifin := by
    unfold coreD
    rw [← hjget]
  have hbaseeq : d.base = B := congrArg Prod.fst hpair
  have helleq : d.ell = ell := congrArg Prod.snd hpair
  have hc := hcond ifin
  rw [← hd_eq] at hc
  rw [hbaseeq, helleq] at hc
  rw [hc] at hfalse
  exact Bool.noConfusion hfalse
lemma slice_pair_ek (k : Fin 5) (u v : Module.Dual F2 (KSpace F2))
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ C : KSpace F2, u C = 1 ∧ v C = 1 ∧ C ∈ Ew (ek k) := by
  fin_cases k
  · exact zero_pair_no_avoid u v hu hv huv
  · exact head_pair_no_avoid ⟨0, by norm_num⟩ u v hu hv huv
  · exact head_pair_no_avoid ⟨1, by norm_num⟩ u v hu hv huv
  · exact head_pair_no_avoid ⟨2, by norm_num⟩ u v hu hv huv
  · exact head_pair_no_avoid ⟨3, by norm_num⟩ u v hu hv huv

end S1
end Monomial
end ZpdAffineRank
