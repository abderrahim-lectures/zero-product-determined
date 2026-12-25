import Research.Zpd.AffineRankN11FinSound
import Research.Zpd.AffineRankN11FinDual
import Research.Zpd.AffineRankN11FinKnf

/-!
# Bridge: row-mask model to the matrix model of `K_nf`
-/

open Matrix ZpdAffineRank ZpdAffineRank.N11.Finite
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

namespace ZpdAffineRank
namespace N11

/-! ## Row functions and the encoding map -/

/-- `i`-th row of a row-mask matrix as a natural number. -/
def rowAt (M : _root_.Mat) (i : Fin 6) : Nat :=
  match i.val with
  | 0 => M.r0
  | 1 => M.r1
  | 2 => M.r2
  | 3 => M.r3
  | 4 => M.r4
  | _ => M.r5

/-- Boolean bit as an element of `F₂`. -/
abbrev bitF2 (b : Bool) : F2 := if b then 1 else 0

/-- Encode a row-mask matrix as a `6 × 6` matrix over `F₂`. -/
def enc (M : _root_.Mat) : Mat6 F2 :=
  fun i j => bitF2 ((rowAt M i).testBit j.val)

lemma fin6_val_zero : (0 : Fin 6).val = 0 := rfl
lemma fin6_val_one : (1 : Fin 6).val = 1 := rfl
lemma fin6_val_two : (2 : Fin 6).val = 2 := rfl
lemma fin6_val_three : (3 : Fin 6).val = 3 := rfl
lemma fin6_val_four : (4 : Fin 6).val = 4 := rfl
lemma fin6_val_five : (5 : Fin 6).val = 5 := rfl

lemma rowAt_zero (M : _root_.Mat) : rowAt M 0 = M.r0 := rfl
lemma rowAt_one (M : _root_.Mat) : rowAt M 1 = M.r1 := rfl
lemma rowAt_two (M : _root_.Mat) : rowAt M 2 = M.r2 := rfl
lemma rowAt_three (M : _root_.Mat) : rowAt M 3 = M.r3 := rfl
lemma rowAt_four (M : _root_.Mat) : rowAt M 4 = M.r4 := rfl
lemma rowAt_five (M : _root_.Mat) : rowAt M 5 = M.r5 := rfl

lemma enc_apply (M : _root_.Mat) (i j : Fin 6) :
    enc M i j = bitF2 ((rowAt M i).testBit j.val) := rfl

lemma bitF2_false : bitF2 false = 0 := by
  unfold bitF2
  rfl

lemma bitF2_true : bitF2 true = 1 := by
  unfold bitF2
  rfl

lemma bitF2_add_xor (a b : Bool) :
    bitF2 a + bitF2 b = bitF2 (xor a b) :=
  (boolXor_zmod a b).symm

lemma bitF2_inj {a b : Bool} (h : bitF2 a = bitF2 b) : a = b :=
  zmod2_bool_inj a b h

lemma bitF2_eq_zero_iff (b : Bool) : bitF2 b = 0 ↔ b = false :=
  zmod2_bool_eq_zero b

lemma bitF2_ne_zero_iff (b : Bool) : bitF2 b ≠ 0 ↔ b = true := by
  constructor
  · intro h
    cases b
    · exfalso; exact h bitF2_false
    · rfl
  · intro h
    rw [h]
    intro hzero
    have hv := congrArg ZMod.val hzero
    simp only [ZMod.val_one, ZMod.val_zero] at hv
    exact absurd hv (by norm_num)

lemma rowAt_mzero (i : Fin 6) : rowAt _root_.N11Fin.mzero i = 0 := by
  fin_cases i <;> simp only [rowAt, _root_.N11Fin.mzero]

lemma rowsSmall_rowAt {M : _root_.Mat} (h : _root_.N11Fin.rowsSmall M) (i : Fin 6) :
    rowAt M i < 64 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  fin_cases i <;> simp only [rowAt] <;> assumption

lemma enc_mzero : enc _root_.N11Fin.mzero = 0 := by
  ext i j
  rw [enc_apply, rowAt_mzero, Nat.zero_testBit, bitF2_false]
  rfl

lemma rowAt_mxor (a b : _root_.Mat) (i : Fin 6) :
    rowAt (_root_.N11Fin.mxor a b) i = rowAt a i ^^^ rowAt b i := by
  fin_cases i <;> simp only [rowAt, _root_.N11Fin.mxor] <;> rfl

lemma enc_mxor (a b : _root_.Mat) : enc (_root_.N11Fin.mxor a b) = enc a + enc b := by
  ext i j
  rw [enc_apply, rowAt_mxor, Nat.testBit_xor]
  change bitF2 ((rowAt a i).testBit j.val ^^ (rowAt b i).testBit j.val) =
    bitF2 ((rowAt a i).testBit j.val) + bitF2 ((rowAt b i).testBit j.val)
  exact (bitF2_add_xor _ _).symm

/-- Encoding is injective on row masks below 64. -/
lemma enc_inj_of_rowsSmall {a b : _root_.Mat}
    (ha : _root_.N11Fin.rowsSmall a) (hb : _root_.N11Fin.rowsSmall b)
    (h : enc a = enc b) : a = b := by
  have hrow : ∀ i : Fin 6, rowAt a i = rowAt b i := by
    intro i
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 6
    · have hij := congrFun (congrFun h i) ⟨k, hk⟩
      rw [enc_apply, enc_apply] at hij
      exact bitF2_inj hij
    · have hk6 : 6 ≤ k := Nat.le_of_not_gt hk
      have hle : 2^6 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk6
      have hpow6 : (64 : Nat) = 2^6 := by norm_num
      have ha6 : rowAt a i < 2^6 := by rw [← hpow6]; exact rowsSmall_rowAt ha i
      have hb6 : rowAt b i < 2^6 := by rw [← hpow6]; exact rowsSmall_rowAt hb i
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le ha6 hle)).trans
        (Nat.testBit_lt_two_pow (lt_of_lt_of_le hb6 hle)).symm
  apply N11Fin.Mat.ext
  · exact hrow 0
  · exact hrow 1
  · exact hrow 2
  · exact hrow 3
  · exact hrow 4
  · exact hrow 5


/-! ## Sums of Boolean bits over `Fin 6` -/

/-- The sum in `F₂` of six Boolean bits is the bit of their right-nested xor. -/
lemma sum_bitF2_six (g : Fin 6 → Bool) :
    (∑ i : Fin 6, bitF2 (g i)) =
      bitF2 (xor (g 0) (xor (g 1) (xor (g 2) (xor (g 3) (xor (g 4) (g 5)))))) := by
  rw [Fin.sum_univ_six]
  rw [bitF2_add_xor, bitF2_add_xor, bitF2_add_xor, bitF2_add_xor, bitF2_add_xor]
  simp only [Bool.xor_assoc]

/-- A three-term sum in `F₂` of Boolean bits is a right-nested xor bit. -/
lemma sum3_bitF2 (a b c : Bool) :
    bitF2 a + bitF2 b + bitF2 c = bitF2 (xor a (xor b c)) := by
  rw [bitF2_add_xor, bitF2_add_xor]
  simp only [Bool.xor_assoc]

/-- A two-term sum in `F₂` of Boolean bits is a xor bit. -/
lemma sum2_bitF2 (a b : Bool) : bitF2 a + bitF2 b = bitF2 (xor a b) :=
  bitF2_add_xor a b

/-! ## `K_nf` membership matches the Boolean normal-form equations -/

lemma bool_not_eq_true_iff' (b : Bool) : ((!b) = true) ↔ b = false := by
  cases b
  · constructor <;> intro _ <;> rfl
  · constructor <;> intro h <;> exact h.symm

/-- The diagonal row bits of `M`, as a function on `Fin 6`. -/
def diagBit (M : _root_.Mat) (i : Fin 6) : Bool :=
  (rowAt M i).testBit i.val

/-- The five Boolean normal-form forms vanish exactly when `enc M ∈ KNf F₂`. -/
lemma enc_mem_KNf_iff_of_rowsSmall {M : _root_.Mat}
    (hsmall : _root_.N11Fin.rowsSmall M) :
    enc M ∈ KNf F2 ↔ _root_.N11Fin.inKNf M = true := by
  rw [mem_KNf]
  change ((∑ i : Fin 6, bitF2 (diagBit M i)) = 0 ∧ enc M 0 2 = 0 ∧ enc M 1 5 = 0 ∧
      enc M 1 4 + enc M 3 5 = 0 ∧ enc M 1 3 + enc M 3 4 + enc M 4 5 = 0) ↔
    _root_.N11Fin.inKNf M = true
  rw [sum_bitF2_six]
  simp only [diagBit, enc_apply, bitF2_add_xor, bitF2_eq_zero_iff,
    _root_.N11Fin.inKNf, _root_.N11Fin.form1, _root_.N11Fin.form2,
    _root_.N11Fin.form3, _root_.N11Fin.form4, _root_.N11Fin.form5,
    Bool.and_eq_true_iff, bool_not_eq_true_iff', Bool.xor_assoc, and_assoc,
    rowAt_zero, rowAt_one, rowAt_two, rowAt_three, rowAt_four, rowAt_five,
    fin6_val_zero, fin6_val_one, fin6_val_two, fin6_val_three,
    fin6_val_four, fin6_val_five]


/-! ## Decoding and the linear span preimage lemma -/

/-- A chosen mask below 64 representing a vector in `F₂⁶` via `v6OfNat`. -/
noncomputable def rowMask (v : Fin 6 → F2) : Nat :=
  (v6OfNat_surj v).choose

lemma rowMask_lt (v : Fin 6 → F2) : rowMask v < 64 :=
  (v6OfNat_surj v).choose_spec.1

lemma v6OfNat_rowMask (v : Fin 6 → F2) : v6OfNat (rowMask v) = v :=
  (v6OfNat_surj v).choose_spec.2

/-- Decode a `6 × 6` matrix over `F₂` into a row-mask matrix. -/
noncomputable def dec (A : Mat6 F2) : _root_.Mat :=
  ⟨rowMask (A.row 0), rowMask (A.row 1), rowMask (A.row 2),
    rowMask (A.row 3), rowMask (A.row 4), rowMask (A.row 5)⟩

lemma rowAt_dec (A : Mat6 F2) (i : Fin 6) : rowAt (dec A) i = rowMask (A.row i) := by
  fin_cases i <;> rfl

lemma rowsSmall_dec (A : Mat6 F2) : _root_.N11Fin.rowsSmall (dec A) := by
  unfold _root_.N11Fin.rowsSmall dec
  exact ⟨rowMask_lt _, rowMask_lt _, rowMask_lt _, rowMask_lt _,
    rowMask_lt _, rowMask_lt _⟩

lemma enc_dec (A : Mat6 F2) : enc (dec A) = A := by
  ext i j
  rw [enc_apply, rowAt_dec]
  have h := congrFun (v6OfNat_rowMask (A.row i)) j
  exact h

lemma dec_enc {M : _root_.Mat} (hsmall : _root_.N11Fin.rowsSmall M) :
    dec (enc M) = M := by
  apply N11Fin.Mat.ext
  · apply (v6OfNat_eq_iff (rowMask_lt _) (rowsSmall_rowAt hsmall 0)).mp
    exact v6OfNat_rowMask _ |>.trans rfl
  · apply (v6OfNat_eq_iff (rowMask_lt _) (rowsSmall_rowAt hsmall 1)).mp
    exact v6OfNat_rowMask _ |>.trans rfl
  · apply (v6OfNat_eq_iff (rowMask_lt _) (rowsSmall_rowAt hsmall 2)).mp
    exact v6OfNat_rowMask _ |>.trans rfl
  · apply (v6OfNat_eq_iff (rowMask_lt _) (rowsSmall_rowAt hsmall 3)).mp
    exact v6OfNat_rowMask _ |>.trans rfl
  · apply (v6OfNat_eq_iff (rowMask_lt _) (rowsSmall_rowAt hsmall 4)).mp
    exact v6OfNat_rowMask _ |>.trans rfl
  · apply (v6OfNat_eq_iff (rowMask_lt _) (rowsSmall_rowAt hsmall 5)).mp
    exact v6OfNat_rowMask _ |>.trans rfl

/-- If `enc x` lies in the span of images `enc '' G`, then `x` lies in the
abstract `Span` generated by `G` (for `G` consisting of row masks below 64). -/
lemma span_preimage {G : Set _root_.Mat}
    (hG : ∀ g ∈ G, _root_.N11Fin.rowsSmall g) :
    ∀ x : _root_.Mat, _root_.N11Fin.rowsSmall x →
      enc x ∈ Submodule.span F2 (enc '' G) →
      _root_.N11Fin.Span (fun y => y ∈ G) x := by
  intro x hxS hmem
  let Q : Mat6 F2 → Prop := fun y =>
    ∃ M : _root_.Mat, _root_.N11Fin.rowsSmall M ∧ enc M = y ∧
      _root_.N11Fin.Span (fun z => z ∈ G) M
  have hQmem : ∀ y ∈ enc '' G, Q y := by
    rintro y ⟨g, hg, rfl⟩
    exact ⟨g, hG g hg, rfl, _root_.N11Fin.Span.single hg⟩
  have hQsub : ∀ y (hy : y ∈ Submodule.span F2 (enc '' G)), Q y := by
    intro y hy
    refine Submodule.span_induction (p := fun z _ => Q z) ?h ?zero ?add ?smul hy
    · intro z hz
      exact hQmem z hz
    · refine ⟨_root_.N11Fin.mzero, _root_.N11Fin.rowsSmall_zero, ?_, ?_⟩
      · exact enc_mzero
      · exact _root_.N11Fin.Span.zero
    · intro a b ha hb haQ hbQ
      rcases haQ with ⟨Ma, hMa, hMaE, hMaS⟩
      rcases hbQ with ⟨Mb, hMb, hMbE, hMbS⟩
      refine ⟨_root_.N11Fin.mxor Ma Mb, _root_.N11Fin.rowsSmall_mxor hMa hMb, ?_, ?_⟩
      · rw [enc_mxor, hMaE, hMbE]
      · exact _root_.N11Fin.Span.add hMaS hMbS
    · intro c a ha haQ
      rcases haQ with ⟨M, hM, hME, hMS⟩
      rcases f2_eq_zero_or_one c with rfl | rfl
      · refine ⟨_root_.N11Fin.mzero, _root_.N11Fin.rowsSmall_zero, ?_, ?_⟩
        · rw [zero_smul, enc_mzero]
        · exact _root_.N11Fin.Span.zero
      · refine ⟨M, hM, ?_, hMS⟩
        · rw [one_smul, hME]
  obtain ⟨M, hM, hME, hMS⟩ := hQsub (enc x) hmem
  have hMx : M = x := enc_inj_of_rowsSmall hM hxS hME
  rw [← hMx]
  exact hMS


/-! ## The 31-element basis of `K_nf` and its independence -/

/-- The `k`-th vector of the pure-Init `knfbasis`. -/
def knfbasisMat (k : Fin 31) : _root_.Mat :=
  _root_.N11Fin.knfbasis[k.val]'(by rw [_root_.N11Fin.knfbasis_length]; exact k.isLt)

lemma knfbasisMat_inKNf (k : Fin 31) : _root_.N11Fin.inKNf (knfbasisMat k) = true :=
  _root_.N11Fin.knfbasis_inKNf _ (List.getElem_mem _)

lemma knfbasisMat_rowsSmall (k : Fin 31) : _root_.N11Fin.rowsSmall (knfbasisMat k) :=
  _root_.N11Fin.knfbasis_rowsSmall _ (List.getElem_mem _)

lemma enc_knfbasisMat_mem_KNf (k : Fin 31) : enc (knfbasisMat k) ∈ KNf F2 :=
  (enc_mem_KNf_iff_of_rowsSmall (knfbasisMat_rowsSmall k)).mpr (knfbasisMat_inKNf k)

/-- The `k`-th basis element viewed in `KNf F₂`. -/
def basisG (k : Fin 31) : KNf F2 :=
  ⟨enc (knfbasisMat k), enc_knfbasisMat_mem_KNf k⟩

/-- Boolean check that each `knfbasisMat k` has free coordinate `δ_{kl}`. -/
def freeCoordCheck : Bool :=
  (List.finRange 31).all fun k =>
    (List.finRange 31).all fun l =>
      !((rowAt (knfbasisMat k) (freePos l).1).testBit (freePos l).2.val ^^
        Nat.beq k.val l.val)

/-- Kernel-checked truth of `freeCoordCheck`. -/
theorem freeCoordCheck_true : freeCoordCheck = true := by rfl

lemma bool_xor_false_iff (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

lemma freeCoord_basisG (k l : Fin 31) :
    freeCoord (basisG k) l = if k = l then 1 else 0 := by
  have h1 := (List.all_eq_true.mp freeCoordCheck_true) k (List.mem_finRange k)
  have h2 := (List.all_eq_true.mp h1) l (List.mem_finRange l)
  have hxor : ((rowAt (knfbasisMat k) (freePos l).1).testBit (freePos l).2.val ^^
      Nat.beq k.val l.val) = false := _root_.N11Fin.not_true_eq_false h2
  have hbq : (rowAt (knfbasisMat k) (freePos l).1).testBit (freePos l).2.val =
      Nat.beq k.val l.val := (bool_xor_false_iff _ _).mp hxor
  have hfc : freeCoord (basisG k) l =
      bitF2 ((rowAt (knfbasisMat k) (freePos l).1).testBit (freePos l).2.val) := rfl
  rw [hfc, hbq]
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl]
    have hq : Nat.beq k.val k.val = true := by simp only [Nat.beq_refl]
    rw [hq, bitF2_true]
  · have hqv : k.val ≠ l.val := fun hv => hkl (Fin.ext hv)
    have hq : Nat.beq k.val l.val = false := _root_.N11Fin.nat_beq_false_of_ne hqv
    rw [hq, bitF2_false, if_neg hkl]

lemma basisG_linearIndependent : LinearIndependent F2 basisG := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  have hfc : ∑ i : Fin 31, c i • freeCoord (basisG i) = 0 := by
    have h := congrArg (fun A : KNf F2 => freeCoordLinear A) hsum
    simp only [map_sum, map_smul, map_zero] at h
    exact h
  have hsingle : ∀ i : Fin 31, freeCoord (basisG i) = Pi.single i (1 : F2) := by
    intro i
    funext l
    rw [freeCoord_basisG]
    simp only [Pi.single_apply]
    by_cases hil : i = l
    · rw [if_pos hil, if_pos hil.symm]
    · rw [if_neg hil, if_neg (Ne.symm hil)]
  simp only [hsingle] at hfc
  have hc : c = 0 := by
    funext k
    have hk := congrFun hfc k
    have hsumk : (∑ i : Fin 31, c i • (Pi.single i (1 : F2) : Fin 31 → F2)) k = c k := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
    rw [hsumk] at hk
    simpa only [Pi.zero_apply] using hk
  intro k
  exact congrFun hc k

lemma enc_knfbasis_span_eq_KNf :
    Submodule.span F2 (enc '' {y : _root_.Mat | y ∈ _root_.N11Fin.knfbasis}) = KNf F2 := by
  have hrange : enc '' {y : _root_.Mat | y ∈ _root_.N11Fin.knfbasis} =
      Set.range (fun k : Fin 31 => enc (knfbasisMat k)) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy
      have hk31 : k < 31 := by
        have hlen := _root_.N11Fin.knfbasis_length
        rw [hlen] at hk
        exact hk
      refine ⟨⟨k, hk31⟩, ?_⟩
      simp only [knfbasisMat]
      rw [← hky]
    · rintro ⟨k, rfl⟩
      exact ⟨knfbasisMat k, List.getElem_mem _, rfl⟩
  have hli : LinearIndependent F2 (fun k : Fin 31 => enc (knfbasisMat k)) := by
    have h := basisG_linearIndependent.map' (KNf F2).subtype (Submodule.ker_subtype (KNf F2))
    exact h
  have hle : Submodule.span F2 (Set.range (fun k : Fin 31 => enc (knfbasisMat k))) ≤ KNf F2 := by
    rw [Submodule.span_le]
    rintro z ⟨k, rfl⟩
    exact enc_knfbasisMat_mem_KNf k
  rw [hrange]
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_KNf]

/-- `IsKNf M` matches membership of `enc M` in the canonical `K_nf`. -/
lemma isKNf_iff_enc_mem_KNf {M : _root_.Mat}
    (hsmall : _root_.N11Fin.rowsSmall M) :
    _root_.N11Fin.IsKNf M ↔ enc M ∈ KNf F2 := by
  constructor
  · intro hM
    exact (enc_mem_KNf_iff_of_rowsSmall hsmall).mpr (_root_.N11Fin.inKNf_of_isKNf hM)
  · intro hmem
    have hspan := enc_knfbasis_span_eq_KNf
    have hmem' : enc M ∈ Submodule.span F2 (enc '' {y : _root_.Mat | y ∈ _root_.N11Fin.knfbasis}) := by
      rw [hspan]
      exact hmem
    exact span_preimage (G := {y : _root_.Mat | y ∈ _root_.N11Fin.knfbasis})
      (fun g hg => _root_.N11Fin.knfbasis_rowsSmall g hg) M hsmall hmem'


/-! ## Row spans and rank one -/

/-- The row span of the encoded matrix. -/
noncomputable def rowSpan (M : _root_.Mat) : Submodule F2 (Fin 6 → F2) :=
  Submodule.span F2 (Set.range (enc M).row)

lemma rowSpan_finrank_eq_rank (M : _root_.Mat) :
    Module.finrank F2 (rowSpan M) = (enc M).rank :=
  Matrix.finrank_span_range_row (enc M)

lemma enc_row (M : _root_.Mat) (i : Fin 6) :
    (enc M).row i = v6OfNat (rowAt M i) := rfl

lemma rowsOf_length (M : _root_.Mat) : (_root_.N11Fin.rowsOf M).length = 6 := rfl

lemma rowsOf_getElem_val (M : _root_.Mat) (i : Fin 6) :
    (_root_.N11Fin.rowsOf M)[i.val]'(by rw [rowsOf_length]; exact i.isLt) =
      rowAt M i := by
  fin_cases i <;> rfl

lemma rowAt_mem_rowsOf (M : _root_.Mat) (i : Fin 6) :
    rowAt M i ∈ _root_.N11Fin.rowsOf M := by
  rw [← rowsOf_getElem_val M i]
  exact List.getElem_mem _

lemma rowsOf_mem_exists_rowAt {M : _root_.Mat} {s : Nat}
    (hs : s ∈ _root_.N11Fin.rowsOf M) : ∃ i : Fin 6, rowAt M i = s := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hs
  have hk6 : k < 6 := by
    have hlen := rowsOf_length M
    rw [hlen] at hk
    exact hk
  refine ⟨⟨k, hk6⟩, ?_⟩
  rw [← hget]
  exact (rowsOf_getElem_val M ⟨k, hk6⟩).symm

lemma enc_smul_eq_zero_or_self (a : F2) (x : Fin 6 → F2) :
    a • x = 0 ∨ a • x = x := by
  rcases f2_eq_zero_or_one a with rfl | rfl
  · left; rw [zero_smul]
  · right; rw [one_smul]

/-- `rankOneRowsBool` implies row rank one. -/
lemma rank_eq_one_of_rankOneRowsBool {M : _root_.Mat}
    (hsmall : _root_.N11Fin.rowsSmall M)
    (h : _root_.N11Fin.rankOneRowsBool M = true) :
    (enc M).rank = 1 := by
  rw [← rowSpan_finrank_eq_rank]
  rw [_root_.N11Fin.rankOneRowsBool, List.any_eq_true] at h
  obtain ⟨r, hr, hcond⟩ := h
  have hne_raw := _root_.N11Fin.bool_and_left hcond
  have hall := _root_.N11Fin.bool_and_right hcond
  have hb0 : Nat.beq r 0 = false := _root_.N11Fin.not_true_eq_false hne_raw
  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz] at hb0
    exact absurd hb0.symm Bool.false_ne_true
  obtain ⟨i0, hi0⟩ := rowsOf_mem_exists_rowAt hr
  have hr_lt : r < 64 := by
    rw [← hi0]
    exact rowsSmall_rowAt hsmall i0
  let v : Fin 6 → F2 := v6OfNat r
  have hv0 : v ≠ 0 := by
    intro hv
    have hz : r = 0 := (v6OfNat_eq_zero_iff hr_lt).mp hv
    exact hr0 hz
  have hrowSpan_le : rowSpan M ≤ Submodule.span F2 ({v} : Set (Fin 6 → F2)) := by
    rw [rowSpan, Submodule.span_le]
    rintro w ⟨i, rfl⟩
    rw [enc_row]
    have hbeq := (List.all_eq_true.mp hall) (rowAt M i) (rowAt_mem_rowsOf M i)
    rw [Bool.or_eq_true_iff] at hbeq
    rcases hbeq with hz | hr'
    · have hz' : rowAt M i = 0 := Nat.eq_of_beq_eq_true hz
      rw [hz', v6OfNat_zero]
      exact Submodule.zero_mem _
    · have hr'' : rowAt M i = r := Nat.eq_of_beq_eq_true hr'
      rw [hr'']
      exact Submodule.subset_span (Set.mem_singleton v)
  have hspan_le : Submodule.span F2 ({v} : Set (Fin 6 → F2)) ≤ rowSpan M := by
    rw [Submodule.span_le]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact Submodule.subset_span ⟨i0, by rw [enc_row, hi0]⟩
  have heq : rowSpan M = Submodule.span F2 ({v} : Set (Fin 6 → F2)) :=
    le_antisymm hrowSpan_le hspan_le
  rw [heq]
  exact finrank_span_singleton hv0

/-- Row rank one implies `rankOneRowsBool`. -/
lemma rankOneRowsBool_of_rank_eq_one {M : _root_.Mat}
    (hsmall : _root_.N11Fin.rowsSmall M)
    (h : (enc M).rank = 1) :
    _root_.N11Fin.rankOneRowsBool M = true := by
  have hfin : Module.finrank F2 (rowSpan M) = 1 := by
    rw [rowSpan_finrank_eq_rank]
    exact h
  obtain ⟨v, hvne, hgen⟩ := finrank_eq_one_iff'.mp hfin
  have hwne : (v : Fin 6 → F2) ≠ 0 := by
    intro hw
    apply hvne
    apply Subtype.ext
    exact hw
  have hexrow : ∃ i : Fin 6, (enc M).row i ≠ 0 := by
    by_contra hno
    have hall0 : ∀ i : Fin 6, (enc M).row i = 0 := by
      intro i
      by_contra hi
      exact hno ⟨i, hi⟩
    have hbot : rowSpan M = ⊥ := by
      rw [rowSpan, Submodule.span_eq_bot]
      rintro w ⟨i, rfl⟩
      exact hall0 i
    have hw0mem : (v : Fin 6 → F2) ∈ (⊥ : Submodule F2 (Fin 6 → F2)) := hbot ▸ v.2
    have hw0 : (v : Fin 6 → F2) = 0 := (Submodule.mem_bot F2).mp hw0mem
    exact hwne hw0
  obtain ⟨i0, hi0⟩ := hexrow
  obtain ⟨c0, hc0s⟩ := hgen ⟨(enc M).row i0, Submodule.subset_span ⟨i0, rfl⟩⟩
  have hc0 : c0 • (v : Fin 6 → F2) = (enc M).row i0 := by
    have h := congrArg Subtype.val hc0s
    simpa only [Submodule.coe_smul] using h
  have hc0_ne : c0 ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at hc0
    exact hi0 hc0.symm
  have hc0_one : c0 = 1 := by
    rcases f2_eq_zero_or_one c0 with h | h
    · exact absurd h hc0_ne
    · exact h
  rw [hc0_one, one_smul] at hc0
  let r : Nat := rowAt M i0
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply hi0
    rw [enc_row]
    change v6OfNat r = 0
    rw [hr0, v6OfNat_zero]
  have hr_lt : r < 64 := rowsSmall_rowAt hsmall i0
  have hrow_bound : ∀ i : Fin 6, (enc M).row i = 0 ∨ (enc M).row i = (enc M).row i0 := by
    intro i
    obtain ⟨c, hcs⟩ := hgen ⟨(enc M).row i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hc : c • (v : Fin 6 → F2) = (enc M).row i := by
      have h := congrArg Subtype.val hcs
      simpa only [Submodule.coe_smul] using h
    rcases enc_smul_eq_zero_or_self c (v : Fin 6 → F2) with h0 | h1
    · left; rw [← hc, h0]
    · right; rw [← hc, h1, hc0]
  have hall : ∀ s ∈ _root_.N11Fin.rowsOf M, Nat.beq s 0 || Nat.beq s r = true := by
    intro s hs
    obtain ⟨i, rfl⟩ := rowsOf_mem_exists_rowAt hs
    rcases hrow_bound i with h0 | h1
    · have h0' : v6OfNat (rowAt M i) = v6OfNat 0 := by
        rw [← enc_row, h0, v6OfNat_zero]
      have hz' : rowAt M i = 0 :=
        (v6OfNat_eq_iff (rowsSmall_rowAt hsmall i) (by norm_num : 0 < 64)).mp h0'
      rw [hz', Nat.beq_refl]
      rfl
    · have h1' : v6OfNat (rowAt M i) = v6OfNat r := by
        rw [← enc_row, h1, enc_row]
      have hz' : rowAt M i = r :=
        (v6OfNat_eq_iff (rowsSmall_rowAt hsmall i) hr_lt).mp h1'
      rw [hz', Nat.beq_refl]
      change (Nat.beq r 0 || true) = true
      exact Bool.or_true _
  rw [_root_.N11Fin.rankOneRowsBool, List.any_eq_true]
  refine ⟨r, rowAt_mem_rowsOf M i0, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · have hb0' : Nat.beq r 0 = false := _root_.N11Fin.nat_beq_false_of_ne hr_ne
    exact _root_.N11Fin.not_false_eq_true hb0'
  · exact (List.all_eq_true).mpr hall


/-! ## Rank two -/

lemma ne_zero_of_not_beq_zero {r : Nat} (h : (!(Nat.beq r 0)) = true) : r ≠ 0 := by
  have hb : Nat.beq r 0 = false := _root_.N11Fin.not_true_eq_false h
  intro hz
  rw [hz] at hb
  exact absurd hb.symm Bool.false_ne_true

lemma ne_of_not_beq {a b : Nat} (h : (!(Nat.beq a b)) = true) : a ≠ b := by
  have hb : Nat.beq a b = false := _root_.N11Fin.not_true_eq_false h
  intro he
  rw [he] at hb
  have hbeq : Nat.beq b b = true := by simp only [Nat.beq_refl]
  rw [hbeq] at hb
  exact absurd hb.symm Bool.false_ne_true

lemma fin2_range_pair {V : Type*} [AddCommGroup V] [Module F2 V] (x y : V) :
    Set.range (![x, y] : Fin 2 → V) = ({x, y} : Set V) := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · intro hz
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- `rankTwoRowsBool` implies row rank two. -/
lemma rank_eq_two_of_rankTwoRowsBool {M : _root_.Mat}
    (hsmall : _root_.N11Fin.rowsSmall M)
    (h : _root_.N11Fin.rankTwoRowsBool M = true) :
    (enc M).rank = 2 := by
  rw [← rowSpan_finrank_eq_rank]
  rw [_root_.N11Fin.rankTwoRowsBool, List.any_eq_true] at h
  obtain ⟨r1, hr1, hc1⟩ := h
  have hne1raw := _root_.N11Fin.bool_and_left hc1
  have hany2 := _root_.N11Fin.bool_and_right hc1
  have hr1ne : r1 ≠ 0 := ne_zero_of_not_beq_zero hne1raw
  rw [List.any_eq_true] at hany2
  obtain ⟨r2, hr2, hc2⟩ := hany2
  have hc2a := _root_.N11Fin.bool_and_left hc2
  have hall := _root_.N11Fin.bool_and_right hc2
  have hne2raw := _root_.N11Fin.bool_and_left hc2a
  have hne12raw := _root_.N11Fin.bool_and_right hc2a
  have hr2ne : r2 ≠ 0 := ne_zero_of_not_beq_zero hne2raw
  have hr12ne : r1 ≠ r2 := ne_of_not_beq hne12raw
  obtain ⟨i1, hi1⟩ := rowsOf_mem_exists_rowAt hr1
  obtain ⟨i2, hi2⟩ := rowsOf_mem_exists_rowAt hr2
  have hr1lt : r1 < 64 := by rw [← hi1]; exact rowsSmall_rowAt hsmall i1
  have hr2lt : r2 < 64 := by rw [← hi2]; exact rowsSmall_rowAt hsmall i2
  let v1 : Fin 6 → F2 := v6OfNat r1
  let v2 : Fin 6 → F2 := v6OfNat r2
  have hv1 : v1 ≠ 0 := by
    intro hv
    exact hr1ne ((v6OfNat_eq_zero_iff hr1lt).mp hv)
  have hv2 : v2 ≠ 0 := by
    intro hv
    exact hr2ne ((v6OfNat_eq_zero_iff hr2lt).mp hv)
  have hv12 : v1 ≠ v2 := by
    intro hv
    exact hr12ne ((v6OfNat_eq_iff hr1lt hr2lt).mp hv)
  have hrowmem : ∀ i : Fin 6, (enc M).row i ∈
      Submodule.span F2 ({v1, v2} : Set (Fin 6 → F2)) := by
    intro i
    rw [enc_row]
    have hbeq := (List.all_eq_true.mp hall) (rowAt M i) (rowAt_mem_rowsOf M i)
    rw [Bool.or_eq_true_iff, Bool.or_eq_true_iff, Bool.or_eq_true_iff] at hbeq
    rcases hbeq with ((hz | h1) | h2) | h12
    · have hz' : rowAt M i = 0 := Nat.eq_of_beq_eq_true hz
      rw [hz', v6OfNat_zero]
      exact Submodule.zero_mem _
    · have h' : rowAt M i = r1 := Nat.eq_of_beq_eq_true h1
      rw [h']
      exact Submodule.subset_span (by rw [Set.mem_insert_iff]; left; rfl)
    · have h' : rowAt M i = r2 := Nat.eq_of_beq_eq_true h2
      rw [h']
      exact Submodule.subset_span (by rw [Set.mem_insert_iff]; right; rfl)
    · have h' : rowAt M i = r1 ^^^ r2 := Nat.eq_of_beq_eq_true h12
      rw [h', v6OfNat_add]
      exact Submodule.add_mem _ (Submodule.subset_span (by
        rw [Set.mem_insert_iff]; left; rfl))
        (Submodule.subset_span (by rw [Set.mem_insert_iff]; right; rfl))
  have hrowSpan_le : rowSpan M ≤ Submodule.span F2 ({v1, v2} : Set (Fin 6 → F2)) := by
    rw [rowSpan, Submodule.span_le]
    rintro w ⟨i, rfl⟩
    exact hrowmem i
  have hspan_le : Submodule.span F2 ({v1, v2} : Set (Fin 6 → F2)) ≤ rowSpan M := by
    rw [Submodule.span_le]
    intro w hw
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact Submodule.subset_span ⟨i1, by rw [enc_row, hi1]⟩
    · exact Submodule.subset_span ⟨i2, by rw [enc_row, hi2]⟩
  have heq : rowSpan M = Submodule.span F2 ({v1, v2} : Set (Fin 6 → F2)) :=
    le_antisymm hrowSpan_le hspan_le
  rw [heq]
  have hli : LinearIndependent F2 (![v1, v2] : Fin 2 → (Fin 6 → F2)) := by
    have h0 : (![v1, v2] : Fin 2 → (Fin 6 → F2)) 0 = v1 := rfl
    have h1 : (![v1, v2] : Fin 2 → (Fin 6 → F2)) 1 = v2 := rfl
    rw [linearIndependent_fin2]
    rw [h0, h1]
    constructor
    · exact hv2
    · intro a ha
      rcases f2_eq_zero_or_one a with rfl | rfl
      · rw [zero_smul] at ha
        exact hv1 ha.symm
      · rw [one_smul] at ha
        exact hv12 ha.symm
  have hrange := fin2_range_pair v1 v2
  have hfin : Module.finrank F2
      (Submodule.span F2 ({v1, v2} : Set (Fin 6 → F2))) = 2 := by
    rw [← hrange]
    rw [finrank_span_eq_card hli]
    simp only [Fintype.card_fin]
  exact hfin

/-- Row rank two implies `rankTwoRowsBool`. -/
lemma rankTwoRowsBool_of_rank_eq_two {M : _root_.Mat}
    (hsmall : _root_.N11Fin.rowsSmall M)
    (h : (enc M).rank = 2) :
    _root_.N11Fin.rankTwoRowsBool M = true := by
  have hfin : Module.finrank F2 (rowSpan M) = 2 := by
    rw [rowSpan_finrank_eq_rank]
    exact h
  have hexrow : ∃ i : Fin 6, (enc M).row i ≠ 0 := by
    by_contra hno
    have hall0 : ∀ i : Fin 6, (enc M).row i = 0 := by
      intro i
      by_contra hi
      exact hno ⟨i, hi⟩
    have hbot : rowSpan M = ⊥ := by
      rw [rowSpan, Submodule.span_eq_bot]
      rintro w ⟨i, rfl⟩
      exact hall0 i
    rw [hbot] at hfin
    rw [finrank_bot] at hfin
    exact absurd hfin (by norm_num : (0 : Nat) ≠ 2)
  obtain ⟨i0, hi0⟩ := hexrow
  let r0 : Nat := rowAt M i0
  let v0 : Fin 6 → F2 := v6OfNat r0
  have hr0ne : r0 ≠ 0 := by
    intro hz
    apply hi0
    rw [enc_row]
    change v6OfNat r0 = 0
    rw [hz, v6OfNat_zero]
  have hr0lt : r0 < 64 := rowsSmall_rowAt hsmall i0
  have hv0ne : v0 ≠ 0 := by
    intro hv
    exact hr0ne ((v6OfNat_eq_zero_iff hr0lt).mp hv)
  have hexrow2 : ∃ i : Fin 6, rowAt M i ≠ 0 ∧ rowAt M i ≠ r0 := by
    by_contra hno
    have hall : ∀ i : Fin 6, rowAt M i = 0 ∨ rowAt M i = r0 := by
      intro i
      by_cases hzero : rowAt M i = 0
      · exact Or.inl hzero
      · exact Or.inr (by
          by_contra hne
          exact hno ⟨i, hzero, hne⟩)
    have hle : rowSpan M ≤ Submodule.span F2 ({v0} : Set (Fin 6 → F2)) := by
      rw [rowSpan, Submodule.span_le]
      rintro w ⟨i, rfl⟩
      rw [enc_row]
      rcases hall i with hz | hr
      · rw [hz, v6OfNat_zero]
        exact Submodule.zero_mem _
      · rw [hr]
        exact Submodule.subset_span (Set.mem_singleton v0)
    have hlefin := Submodule.finrank_mono hle
    rw [finrank_span_singleton hv0ne, hfin] at hlefin
    exact absurd hlefin (by norm_num : ¬ (2 : Nat) ≤ 1)
  obtain ⟨i1, hi1ne, hi10⟩ := hexrow2
  let r1 : Nat := rowAt M i1
  let v1 : Fin 6 → F2 := v6OfNat r1
  have hrr10 : r1 ≠ r0 := hi10
  have hr1ne : r1 ≠ 0 := hi1ne
  have hr1lt : r1 < 64 := rowsSmall_rowAt hsmall i1
  have hv1ne : v1 ≠ 0 := by
    intro hv
    exact hr1ne ((v6OfNat_eq_zero_iff hr1lt).mp hv)
  have hv10 : v1 ≠ v0 := by
    intro hv
    exact hrr10 ((v6OfNat_eq_iff hr1lt hr0lt).mp hv)
  have hli : LinearIndependent F2 (![v0, v1] : Fin 2 → (Fin 6 → F2)) := by
    have h0 : (![v0, v1] : Fin 2 → (Fin 6 → F2)) 0 = v0 := rfl
    have h1 : (![v0, v1] : Fin 2 → (Fin 6 → F2)) 1 = v1 := rfl
    rw [linearIndependent_fin2]
    rw [h0, h1]
    constructor
    · exact hv1ne
    · intro a ha
      rcases f2_eq_zero_or_one a with rfl | rfl
      · rw [zero_smul] at ha
        exact hv0ne ha.symm
      · rw [one_smul] at ha
        exact hv10 ha
  have hrange := fin2_range_pair v0 v1
  have hspanfin : Module.finrank F2
      (Submodule.span F2 ({v0, v1} : Set (Fin 6 → F2))) = 2 := by
    rw [← hrange]
    rw [finrank_span_eq_card hli]
    simp only [Fintype.card_fin]
  have hle_span : Submodule.span F2 ({v0, v1} : Set (Fin 6 → F2)) ≤ rowSpan M := by
    rw [Submodule.span_le]
    intro w hw
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact Submodule.subset_span ⟨i0, by rw [enc_row]⟩
    · exact Submodule.subset_span ⟨i1, by rw [enc_row]⟩
  have heq : Submodule.span F2 ({v0, v1} : Set (Fin 6 → F2)) = rowSpan M := by
    apply Submodule.eq_of_le_of_finrank_eq hle_span
    rw [hspanfin, hfin]
  have hall : ∀ s ∈ _root_.N11Fin.rowsOf M,
      Nat.beq s 0 || Nat.beq s r0 || Nat.beq s r1 || Nat.beq s (r0 ^^^ r1) = true := by
    intro s hs
    obtain ⟨i, rfl⟩ := rowsOf_mem_exists_rowAt hs
    have hmem : (enc M).row i ∈ Submodule.span F2 ({v0, v1} : Set (Fin 6 → F2)) := by
      rw [heq]
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    rcases f2_eq_zero_or_one a with rfl | rfl <;>
      rcases f2_eq_zero_or_one b with rfl | rfl
    · have hrow : (enc M).row i = 0 := by
        simpa only [zero_smul, add_zero] using hab.symm
      have hz' : rowAt M i = 0 := by
        apply (v6OfNat_eq_zero_iff (rowsSmall_rowAt hsmall i)).mp
        rw [← enc_row]
        exact hrow
      rw [hz']
      simp only [Nat.beq_refl, Bool.true_or, Bool.or_true]
    · have hrow : (enc M).row i = v1 := by
        simpa only [zero_smul, one_smul, zero_add] using hab.symm
      have hz' : rowAt M i = r1 := by
        apply (v6OfNat_eq_iff (rowsSmall_rowAt hsmall i) hr1lt).mp
        rw [← enc_row]
        exact hrow
      rw [hz']
      simp only [Nat.beq_refl, Bool.true_or, Bool.or_true]
    · have hrow : (enc M).row i = v0 := by
        simpa only [one_smul, zero_smul, add_zero] using hab.symm
      have hz' : rowAt M i = r0 := by
        apply (v6OfNat_eq_iff (rowsSmall_rowAt hsmall i) hr0lt).mp
        rw [← enc_row]
        exact hrow
      rw [hz']
      simp only [Nat.beq_refl, Bool.true_or, Bool.or_true]
    · have hrow : (enc M).row i = v0 + v1 := by
        simpa only [one_smul] using hab.symm
      have hz' : rowAt M i = r0 ^^^ r1 := by
        apply (v6OfNat_eq_iff (rowsSmall_rowAt hsmall i)
          (Nat.xor_lt_two_pow (n := 6) hr0lt hr1lt)).mp
        rw [← enc_row, hrow, show v0 + v1 = v6OfNat (r0 ^^^ r1) from (v6OfNat_add r0 r1).symm]
      rw [hz']
      have ht : Nat.beq (r0 ^^^ r1) (r0 ^^^ r1) = true := by
        simp only [Nat.beq_refl]
      rw [ht]
      exact Bool.or_true _
  rw [_root_.N11Fin.rankTwoRowsBool, List.any_eq_true]
  refine ⟨r0, rowAt_mem_rowsOf M i0, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · exact _root_.N11Fin.not_false_eq_true
      (_root_.N11Fin.nat_beq_false_of_ne hr0ne)
  · rw [List.any_eq_true]
    refine ⟨r1, rowAt_mem_rowsOf M i1, ?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · exact _root_.N11Fin.not_false_eq_true
          (_root_.N11Fin.nat_beq_false_of_ne hr1ne)
      · exact _root_.N11Fin.not_false_eq_true
          (_root_.N11Fin.nat_beq_false_of_ne (fun h => hrr10 h.symm))
    · exact (List.all_eq_true).mpr hall


/-! ## Vector-matrix product correspondence -/

lemma testBit_if_bool (b : Bool) (x j : Nat) :
    (if b then x else 0).testBit j = (b && x.testBit j) := by
  cases b <;>
    simp only [Bool.false_eq_true, if_false, if_true, Nat.zero_testBit,
      Bool.false_and, Bool.true_and]

/-- The XOR of rows selected by the bits of `nu`. -/
def selRow (nu : Nat) (M : _root_.Mat) : Nat :=
  (if nu.testBit 0 then M.r0 else 0) ^^^
  ((if nu.testBit 1 then M.r1 else 0) ^^^
  ((if nu.testBit 2 then M.r2 else 0) ^^^
  ((if nu.testBit 3 then M.r3 else 0) ^^^
  ((if nu.testBit 4 then M.r4 else 0) ^^^
    (if nu.testBit 5 then M.r5 else 0)))))

lemma selRow_lt (nu : Nat) {M : _root_.Mat}
    (hsmall : _root_.N11Fin.rowsSmall M) : selRow nu M < 64 := by
  have hpow : (64 : Nat) = 2^6 := by norm_num
  have h0 : (if nu.testBit 0 then M.r0 else 0) < 2^6 := by
    cases nu.testBit 0
    · simp only [Bool.false_eq_true, if_false]
      exact Nat.two_pow_pos 6
    · simp only [if_true]
      have hr := rowsSmall_rowAt hsmall 0
      rw [hpow] at hr
      exact hr
  have h1 : (if nu.testBit 1 then M.r1 else 0) < 2^6 := by
    cases nu.testBit 1
    · simp only [Bool.false_eq_true, if_false]
      exact Nat.two_pow_pos 6
    · simp only [if_true]
      have hr := rowsSmall_rowAt hsmall 1
      rw [hpow] at hr
      exact hr
  have h2 : (if nu.testBit 2 then M.r2 else 0) < 2^6 := by
    cases nu.testBit 2
    · simp only [Bool.false_eq_true, if_false]
      exact Nat.two_pow_pos 6
    · simp only [if_true]
      have hr := rowsSmall_rowAt hsmall 2
      rw [hpow] at hr
      exact hr
  have h3 : (if nu.testBit 3 then M.r3 else 0) < 2^6 := by
    cases nu.testBit 3
    · simp only [Bool.false_eq_true, if_false]
      exact Nat.two_pow_pos 6
    · simp only [if_true]
      have hr := rowsSmall_rowAt hsmall 3
      rw [hpow] at hr
      exact hr
  have h4 : (if nu.testBit 4 then M.r4 else 0) < 2^6 := by
    cases nu.testBit 4
    · simp only [Bool.false_eq_true, if_false]
      exact Nat.two_pow_pos 6
    · simp only [if_true]
      have hr := rowsSmall_rowAt hsmall 4
      rw [hpow] at hr
      exact hr
  have h5 : (if nu.testBit 5 then M.r5 else 0) < 2^6 := by
    cases nu.testBit 5
    · simp only [Bool.false_eq_true, if_false]
      exact Nat.two_pow_pos 6
    · simp only [if_true]
      have hr := rowsSmall_rowAt hsmall 5
      rw [hpow] at hr
      exact hr
  unfold selRow
  have hx := Nat.xor_lt_two_pow h0 (Nat.xor_lt_two_pow h1 (Nat.xor_lt_two_pow h2
    (Nat.xor_lt_two_pow h3 (Nat.xor_lt_two_pow h4 h5))))
  rw [hpow]
  exact hx

lemma selRow_testBit (nu : Nat) (M : _root_.Mat) (j : Nat) :
    (selRow nu M).testBit j =
      xor (nu.testBit 0 && (rowAt M 0).testBit j)
        (xor (nu.testBit 1 && (rowAt M 1).testBit j)
          (xor (nu.testBit 2 && (rowAt M 2).testBit j)
            (xor (nu.testBit 3 && (rowAt M 3).testBit j)
              (xor (nu.testBit 4 && (rowAt M 4).testBit j)
                (nu.testBit 5 && (rowAt M 5).testBit j))))) := by
  unfold selRow
  simp only [Nat.testBit_xor, testBit_if_bool, rowAt_zero, rowAt_one, rowAt_two,
    rowAt_three, rowAt_four, rowAt_five]

lemma vecMul_enc_apply (nu : Nat) (M : _root_.Mat) (j : Fin 6) :
    Matrix.vecMul (v6OfNat nu) (enc M) j =
      bitF2 ((selRow nu M).testBit j.val) := by
  rw [Matrix.vecMul_apply]
  change (∑ i : Fin 6, v6OfNat nu i * enc M i j) = _
  have hterm : ∀ i : Fin 6, v6OfNat nu i * enc M i j =
      bitF2 (nu.testBit i.val && (rowAt M i).testBit j.val) := by
    intro i
    cases h1 : nu.testBit i.val <;> cases h2 : (rowAt M i).testBit j.val <;>
      simp only [v6OfNat, enc_apply, bitF2, h1, h2, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, if_false, if_true, zero_mul, mul_zero, mul_one,
        one_mul]
  have hsum : (∑ i : Fin 6, v6OfNat nu i * enc M i j) =
      ∑ i : Fin 6, bitF2 (nu.testBit i.val && (rowAt M i).testBit j.val) := by
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  rw [hsum, sum_bitF2_six]
  rw [selRow_testBit]
  simp only [fin6_val_zero, fin6_val_one, fin6_val_two, fin6_val_three,
    fin6_val_four, fin6_val_five]

lemma vecMul_enc_eq_zero_iff {nu : Nat} {M : _root_.Mat}
    (hsmall : _root_.N11Fin.rowsSmall M) :
    Matrix.vecMul (v6OfNat nu) (enc M) = 0 ↔ selRow nu M = 0 := by
  constructor
  · intro hzero
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 6
    · have hcoord := congrFun hzero ⟨k, hk⟩
      rw [Pi.zero_apply] at hcoord
      have hv := vecMul_enc_apply nu M ⟨k, hk⟩
      rw [hv] at hcoord
      have hbf : bitF2 ((selRow nu M).testBit k) = 0 := by simpa only [Fin.val_mk] using hcoord
      rw [Nat.zero_testBit]
      exact (bitF2_eq_zero_iff _).mp hbf
    · have hk6 : 6 ≤ k := Nat.le_of_not_gt hk
      have hle : 2^6 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk6
      have hpow6 : (64 : Nat) = 2^6 := by norm_num
      have hlt2 : selRow nu M < 2^6 := by rw [← hpow6]; exact selRow_lt nu hsmall
      rw [Nat.zero_testBit]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 hle)
  · intro hsel
    funext j
    rw [vecMul_enc_apply, hsel, Nat.zero_testBit, bitF2_false]
    rfl

lemma not_beq_zero_true_iff (x : Nat) : (!((x.beq 0))) = true ↔ x ≠ 0 := by
  constructor
  · intro h hz
    have hb : x.beq 0 = false := _root_.N11Fin.not_true_eq_false h
    rw [hz] at hb
    exact absurd hb.symm Bool.false_ne_true
  · intro hne
    exact _root_.N11Fin.not_false_eq_true (_root_.N11Fin.nat_beq_false_of_ne hne)

/-- `vecMulNZ` matches non-vanishing of the canonical `vecMul`. -/
lemma vecMulNZ_eq_true_iff {nu : Nat} {M : _root_.Mat}
    (hsmall : _root_.N11Fin.rowsSmall M) :
    _root_.N11Fin.vecMulNZ nu M = true ↔
      Matrix.vecMul (v6OfNat nu) (enc M) ≠ 0 := by
  have hdef : _root_.N11Fin.vecMulNZ nu M = (!(Nat.beq (selRow nu M) 0)) := rfl
  rw [hdef, not_beq_zero_true_iff]
  constructor
  · intro hsel hzero
    apply hsel
    exact (vecMul_enc_eq_zero_iff hsmall).mp hzero
  · intro hne hsel
    apply hne
    exact (vecMul_enc_eq_zero_iff hsmall).mpr hsel


/-! ## Row-matrix product correspondence -/

lemma par_step (x n : Nat) :
    _root_.N11Fin.par x (n + 1) =
      xor (x.testBit 0) (_root_.N11Fin.par (x >>> 1) n) := rfl

lemma par_and_six (r mu : Nat) :
    _root_.N11Fin.par (r &&& mu) 6 =
      xor (r.testBit 0 && mu.testBit 0)
        (xor (r.testBit 1 && mu.testBit 1)
          (xor (r.testBit 2 && mu.testBit 2)
            (xor (r.testBit 3 && mu.testBit 3)
              (xor (r.testBit 4 && mu.testBit 4)
                (r.testBit 5 && mu.testBit 5))))) := by
  change _root_.N11Fin.par (r &&& mu) (5 + 1) = _
  rw [par_step, Nat.shiftRight_and_distrib]
  change xor ((r &&& mu).testBit 0)
      (_root_.N11Fin.par ((r >>> 1) &&& (mu >>> 1)) (4 + 1)) = _
  rw [par_step, Nat.shiftRight_and_distrib]
  change xor ((r &&& mu).testBit 0)
      (xor (((r >>> 1) &&& (mu >>> 1)).testBit 0)
        (_root_.N11Fin.par ((r >>> 2) &&& (mu >>> 2)) (3 + 1))) = _
  rw [par_step, Nat.shiftRight_and_distrib]
  change xor ((r &&& mu).testBit 0)
      (xor (((r >>> 1) &&& (mu >>> 1)).testBit 0)
        (xor (((r >>> 2) &&& (mu >>> 2)).testBit 0)
          (_root_.N11Fin.par ((r >>> 3) &&& (mu >>> 3)) (2 + 1)))) = _
  rw [par_step, Nat.shiftRight_and_distrib]
  change xor ((r &&& mu).testBit 0)
      (xor (((r >>> 1) &&& (mu >>> 1)).testBit 0)
        (xor (((r >>> 2) &&& (mu >>> 2)).testBit 0)
          (xor (((r >>> 3) &&& (mu >>> 3)).testBit 0)
            (_root_.N11Fin.par ((r >>> 4) &&& (mu >>> 4)) (1 + 1))))) = _
  rw [par_step, Nat.shiftRight_and_distrib]
  change xor ((r &&& mu).testBit 0)
      (xor (((r >>> 1) &&& (mu >>> 1)).testBit 0)
        (xor (((r >>> 2) &&& (mu >>> 2)).testBit 0)
          (xor (((r >>> 3) &&& (mu >>> 3)).testBit 0)
            (xor (((r >>> 4) &&& (mu >>> 4)).testBit 0)
              (_root_.N11Fin.par ((r >>> 5) &&& (mu >>> 5)) 1))))) = _
  rw [par_step]
  change xor ((r &&& mu).testBit 0)
      (xor (((r >>> 1) &&& (mu >>> 1)).testBit 0)
        (xor (((r >>> 2) &&& (mu >>> 2)).testBit 0)
          (xor (((r >>> 3) &&& (mu >>> 3)).testBit 0)
            (xor (((r >>> 4) &&& (mu >>> 4)).testBit 0)
              (xor (((r >>> 5) &&& (mu >>> 5)).testBit 0)
                (_root_.N11Fin.par (((r >>> 5) &&& (mu >>> 5)) >>> 1) 0)))))) = _
  have hpar0 : ∀ x : Nat, _root_.N11Fin.par x 0 = false := fun _ => rfl
  simp only [hpar0, Bool.xor_false, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.add_zero]

lemma rowDot_rowAt (M : _root_.Mat) (i : Fin 6) (mu : Nat) :
    _root_.N11Fin.rowDot (rowAt M i) mu =
      _root_.N11Fin.par ((rowAt M i) &&& mu) 6 := rfl

lemma mulVec_enc_apply (M : _root_.Mat) (mu : Nat) (i : Fin 6) :
    Matrix.mulVec (enc M) (v6OfNat mu) i =
      bitF2 (_root_.N11Fin.par ((rowAt M i) &&& mu) 6) := by
  rw [Matrix.mulVec_apply]
  change (∑ j : Fin 6, enc M i j * v6OfNat mu j) = _
  have hterm : ∀ j : Fin 6, enc M i j * v6OfNat mu j =
      bitF2 ((rowAt M i).testBit j.val && mu.testBit j.val) := by
    intro j
    cases h1 : (rowAt M i).testBit j.val <;> cases h2 : mu.testBit j.val <;>
      simp only [enc_apply, v6OfNat, bitF2, h1, h2, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, if_false, if_true, zero_mul, mul_zero, mul_one,
        one_mul]
  have hsum : (∑ j : Fin 6, enc M i j * v6OfNat mu j) =
      ∑ j : Fin 6, bitF2 ((rowAt M i).testBit j.val && mu.testBit j.val) := by
    exact Finset.sum_congr rfl (fun j _ => hterm j)
  rw [hsum, sum_bitF2_six]
  rw [par_and_six]
  simp only [fin6_val_zero, fin6_val_one, fin6_val_two, fin6_val_three,
    fin6_val_four, fin6_val_five]

lemma or_six_true_iff (a b c d e f : Bool) :
    (a || b || c || d || e || f) = true ↔
      a = true ∨ b = true ∨ c = true ∨ d = true ∨ e = true ∨ f = true := by
  simp only [Bool.or_eq_true_iff, or_assoc]

/-- `mulVecNZ` matches non-vanishing of the canonical `mulVec`. -/
lemma mulVecNZ_eq_true_iff {M : _root_.Mat} {mu : Nat}
    (hsmall : _root_.N11Fin.rowsSmall M) :
    _root_.N11Fin.mulVecNZ M mu = true ↔
      Matrix.mulVec (enc M) (v6OfNat mu) ≠ 0 := by
  have hmul : _root_.N11Fin.mulVecNZ M mu = true ↔
      ∃ i : Fin 6, _root_.N11Fin.rowDot (rowAt M i) mu = true := by
    have hdef : _root_.N11Fin.mulVecNZ M mu =
        (_root_.N11Fin.rowDot M.r0 mu || _root_.N11Fin.rowDot M.r1 mu ||
          _root_.N11Fin.rowDot M.r2 mu || _root_.N11Fin.rowDot M.r3 mu ||
          _root_.N11Fin.rowDot M.r4 mu || _root_.N11Fin.rowDot M.r5 mu) := rfl
    rw [hdef, or_six_true_iff]
    rw [← rowAt_zero M, ← rowAt_one M, ← rowAt_two M, ← rowAt_three M,
      ← rowAt_four M, ← rowAt_five M]
    constructor
    · rintro (h0 | h1 | h2 | h3 | h4 | h5)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
      · exact ⟨4, h4⟩
      · exact ⟨5, h5⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))
  have hvec : Matrix.mulVec (enc M) (v6OfNat mu) ≠ 0 ↔
      ∃ i : Fin 6, Matrix.mulVec (enc M) (v6OfNat mu) i ≠ 0 := by
    constructor
    · intro hne
      by_contra hno
      apply hne
      funext i
      by_contra hi
      exact hno ⟨i, hi⟩
    · rintro ⟨i, hi⟩ hzero
      exact hi (by rw [hzero]; rfl)
  have hcoord : ∀ i : Fin 6,
      (Matrix.mulVec (enc M) (v6OfNat mu) i ≠ 0) ↔
        _root_.N11Fin.rowDot (rowAt M i) mu = true := by
    intro i
    rw [mulVec_enc_apply]
    rw [show bitF2 (_root_.N11Fin.par ((rowAt M i) &&& mu) 6) ≠ 0 ↔
        _root_.N11Fin.par ((rowAt M i) &&& mu) 6 = true from
      bitF2_ne_zero_iff _]
    rfl
  rw [hmul, hvec]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (hcoord i).mpr hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (hcoord i).mp hi⟩


/-! ## Span transport and the rank-one span `L₀` -/

lemma enc_mem_span_of_span {P : _root_.Mat → Prop} {x : _root_.Mat}
    (h : _root_.N11Fin.Span P x) :
    enc x ∈ Submodule.span F2 (enc '' {M : _root_.Mat | P M}) := by
  induction h with
  | zero =>
      rw [enc_mzero]
      exact Submodule.zero_mem _
  | single hp =>
      exact Submodule.subset_span ⟨_, hp, rfl⟩
  | add _ _ ih1 ih2 =>
      rw [enc_mxor]
      exact Submodule.add_mem _ ih1 ih2

lemma enc_mem_span_iff {P : _root_.Mat → Prop}
    (hP : ∀ M, P M → _root_.N11Fin.rowsSmall M) {x : _root_.Mat}
    (hx : _root_.N11Fin.rowsSmall x) :
    enc x ∈ Submodule.span F2 (enc '' {M : _root_.Mat | P M}) ↔
      _root_.N11Fin.Span P x := by
  constructor
  · exact span_preimage hP x hx
  · exact enc_mem_span_of_span

/-- The `k`-th `l0basis` vector as a row-mask matrix. -/
def l0basisMat (k : Fin 28) : _root_.Mat :=
  _root_.N11Fin.l0basis[k.val]'(by rw [_root_.N11Fin.l0basis_length]; exact k.isLt)

/-- The `k`-th `l0basis` vector viewed in `KNf F₂`. -/
def basisL (k : Fin 28) : KNf F2 :=
  ⟨enc (l0basisMat k), by
    have hM : _root_.N11Fin.rankOneKNf (l0basisMat k) :=
      _root_.N11Fin.l0basis_rankOne (List.getElem_mem _)
    exact (enc_mem_KNf_iff_of_rowsSmall
      (_root_.N11Fin.rowsSmall_of_isKNf hM.1)).mpr
      (_root_.N11Fin.inKNf_of_isKNf hM.1)⟩

lemma basisL_rank_one (k : Fin 28) : (basisL k).1.rank = 1 := by
  have hM : _root_.N11Fin.rankOneKNf (l0basisMat k) :=
    _root_.N11Fin.l0basis_rankOne (List.getElem_mem _)
  exact rank_eq_one_of_rankOneRowsBool
    (_root_.N11Fin.rowsSmall_of_isKNf hM.1) hM.2

/-- The `k`-th coordinate mask of `l0basis`. -/
def l0MaskAt (k : Fin 28) : Nat :=
  _root_.N11Fin.l0basisMasks[k.val]'(by rw [_root_.N11Fin.l0basisMasks_length]; exact k.isLt)

/-- Dual masks for the 28 coordinate masks of `l0basis`. -/
def l0dualMasks : List Nat :=
  [1090, 131076, 16777224, 16909393, 1120, 1152, 1088, 256, 1536, 2048, 4096,
    8192, 1024, 147456, 32768, 65536, 131072, 17825792, 2097152, 4194304,
    8388608, 16777216, 84018241, 134217728, 268435456, 536870912, 1073741824,
    16909377]

lemma l0dualMasks_length : l0dualMasks.length = 28 := by rfl

/-- The `j`-th dual mask. -/
def l0DualMaskAt (j : Fin 28) : Nat :=
  l0dualMasks[j.val]'(by rw [l0dualMasks_length]; exact j.isLt)

/-- Boolean check that the dual masks pair with the `l0basis` masks as `δ`. -/
def l0DualCheck : Bool :=
  (List.finRange 28).all fun k =>
    (List.finRange 28).all fun j =>
      !((_root_.N11Fin.par (l0DualMaskAt j &&& l0MaskAt k) 31) ^^
        Nat.beq j.val k.val)

/-- Kernel-checked truth of `l0DualCheck`. -/
theorem l0DualCheck_true : l0DualCheck = true := by rfl

/-- Boolean check that the free coordinates of `l0basisMat k` are the bits of `l0MaskAt k`. -/
def l0FreeCheck : Bool :=
  (List.finRange 28).all fun k =>
    (List.finRange 31).all fun j =>
      !(((rowAt (l0basisMat k) (freePos j).1).testBit (freePos j).2.val) ^^
        (l0MaskAt k).testBit j.val)

/-- Kernel-checked truth of `l0FreeCheck`. -/
theorem l0FreeCheck_true : l0FreeCheck = true := by rfl

lemma freeCoord_basisL (k : Fin 28) (j : Fin 31) :
    freeCoord (basisL k) j = bitF2 ((l0MaskAt k).testBit j.val) := by
  have h1 := (List.all_eq_true.mp l0FreeCheck_true) k (List.mem_finRange k)
  have h2 := (List.all_eq_true.mp h1) j (List.mem_finRange j)
  have hxor : ((rowAt (l0basisMat k) (freePos j).1).testBit (freePos j).2.val ^^
      (l0MaskAt k).testBit j.val) = false := _root_.N11Fin.not_true_eq_false h2
  have hbit : (rowAt (l0basisMat k) (freePos j).1).testBit (freePos j).2.val =
      (l0MaskAt k).testBit j.val := (bool_xor_false_iff _ _).mp hxor
  rw [show freeCoord (basisL k) j =
      bitF2 ((rowAt (l0basisMat k) (freePos j).1).testBit (freePos j).2.val) from rfl, hbit]

lemma bitF2_mul_and (a b : Bool) : bitF2 a * bitF2 b = bitF2 (a && b) := by
  cases a <;> cases b <;>
    simp only [bitF2_true, bitF2_false, Bool.false_and, Bool.true_and,
      zero_mul, mul_zero, mul_one]

/-- The `F₂` sum of pairwise Boolean ANDs in the low `n` bits equals the
`F₂` value of their parity. -/
lemma sum_range_bitF2_and (d m : Nat) : ∀ n : Nat,
    (∑ i ∈ Finset.range n, bitF2 (d.testBit i) * bitF2 (m.testBit i)) =
      bitF2 (_root_.N11Fin.par (d &&& m) n)
  | 0 => by
      simp only [Finset.range_zero, Finset.sum_empty]
      rfl
  | n + 1 => by
      rw [Finset.sum_range_succ']
      have h0 : bitF2 (d.testBit 0) * bitF2 (m.testBit 0) =
          bitF2 (d.testBit 0 && m.testBit 0) := bitF2_mul_and _ _
      have hshift : (∑ i ∈ Finset.range n,
          bitF2 (d.testBit (i + 1)) * bitF2 (m.testBit (i + 1))) =
          bitF2 (_root_.N11Fin.par ((d >>> 1) &&& (m >>> 1)) n) := by
        have hstep : (∑ i ∈ Finset.range n,
            bitF2 (d.testBit (i + 1)) * bitF2 (m.testBit (i + 1))) =
            ∑ i ∈ Finset.range n,
              bitF2 ((d >>> 1).testBit i) * bitF2 ((m >>> 1).testBit i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_comm 1 i]
        rw [hstep]
        exact sum_range_bitF2_and (d >>> 1) (m >>> 1) n
      rw [hshift, h0]
      have hstep := par_step (d &&& m) n
      rw [Nat.shiftRight_and_distrib] at hstep
      rw [hstep, Nat.testBit_and]
      rw [add_comm, bitF2_add_xor]

lemma l0_dual_pairing (j k : Fin 28) :
    (∑ i : Fin 31, bitF2 ((l0DualMaskAt j).testBit i.val) *
      bitF2 ((l0MaskAt k).testBit i.val)) = (if j = k then 1 else 0) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun i => bitF2 ((l0DualMaskAt j).testBit i) * bitF2 ((l0MaskAt k).testBit i)) 31]
  rw [sum_range_bitF2_and]
  have h1 := (List.all_eq_true.mp l0DualCheck_true) k (List.mem_finRange k)
  have h2 := (List.all_eq_true.mp h1) j (List.mem_finRange j)
  have hxor : ((_root_.N11Fin.par (l0DualMaskAt j &&& l0MaskAt k) 31) ^^
      Nat.beq j.val k.val) = false := _root_.N11Fin.not_true_eq_false h2
  have hpar : _root_.N11Fin.par (l0DualMaskAt j &&& l0MaskAt k) 31 =
      Nat.beq j.val k.val := (bool_xor_false_iff _ _).mp hxor
  rw [hpar]
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl]
    have hq : Nat.beq j.val j.val = true := by simp only [Nat.beq_refl]
    rw [hq, bitF2_true]
  · have hq : Nat.beq j.val k.val = false :=
      _root_.N11Fin.nat_beq_false_of_ne (fun hv => hjk (Fin.ext hv))
    rw [hq, bitF2_false, if_neg hjk]

lemma basisL_linearIndependent : LinearIndependent F2 basisL := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum r
  have hfc : ∑ k : Fin 28, c k • freeCoord (basisL k) = 0 := by
    have h := congrArg (fun A : KNf F2 => freeCoordLinear A) hsum
    simp only [map_sum, map_smul, map_zero] at h
    exact h
  have hcoord : ∀ j : Fin 31,
      (∑ k : Fin 28, c k * freeCoord (basisL k) j) = 0 := by
    intro j
    have hj := congrFun hfc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    exact hj
  have hzero : (∑ i : Fin 31, bitF2 ((l0DualMaskAt r).testBit i.val) *
      (∑ k : Fin 28, c k * freeCoord (basisL k) i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hcoord i, mul_zero]
  have hswap : (∑ i : Fin 31, bitF2 ((l0DualMaskAt r).testBit i.val) *
      (∑ k : Fin 28, c k * freeCoord (basisL k) i)) =
      ∑ k : Fin 28, c k *
        (∑ i : Fin 31, bitF2 ((l0DualMaskAt r).testBit i.val) *
          freeCoord (basisL k) i) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hpair : ∀ k : Fin 28,
      (∑ i : Fin 31, bitF2 ((l0DualMaskAt r).testBit i.val) *
        freeCoord (basisL k) i) = (if r = k then 1 else 0) := by
    intro k
    have hfun : (fun i : Fin 31 =>
        bitF2 ((l0DualMaskAt r).testBit i.val) * freeCoord (basisL k) i) =
        fun i : Fin 31 =>
          bitF2 ((l0DualMaskAt r).testBit i.val) *
            bitF2 ((l0MaskAt k).testBit i.val) := by
      funext i
      rw [freeCoord_basisL]
    rw [hfun]
    exact l0_dual_pairing r k
  rw [hzero] at hswap
  have hcollapse : (∑ k : Fin 28, c k * (if r = k then 1 else 0)) = c r := by
    rw [Finset.sum_eq_single r]
    · rw [if_pos rfl, mul_one]
    · intro k _ hkr
      rw [if_neg (Ne.symm hkr), mul_zero]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  simp only [hpair] at hswap
  rw [hcollapse] at hswap
  exact hswap.symm

lemma L0_eq_span_basisL :
    L0 = Submodule.span F2 (Set.range basisL) := by
  apply le_antisymm
  · rw [L0, Submodule.span_le]
    rintro A hA
    -- A is a rank-one KNf matrix
    let M : _root_.Mat := dec A.1
    have hMsmall : _root_.N11Fin.rowsSmall M := rowsSmall_dec A.1
    have hMenc : enc M = A.1 := enc_dec A.1
    have hMKNf : _root_.N11Fin.IsKNf M := by
      apply (isKNf_iff_enc_mem_KNf hMsmall).mpr
      rw [hMenc]
      exact A.2
    have hMrank : _root_.N11Fin.rankOneRowsBool M = true :=
      rankOneRowsBool_of_rank_eq_one hMsmall (by rw [hMenc]; exact hA)
    have hMrankOne : _root_.N11Fin.rankOneKNf M := ⟨hMKNf, hMrank⟩
    have hspan := (_root_.N11Fin.span_rankOne_eq_span_l0basis M).mp
      (_root_.N11Fin.Span.single hMrankOne)
    have hencspan := enc_mem_span_of_span hspan
    rw [hMenc] at hencspan
    -- convert span of enc '' l0basis to span range basisL
    have hset : enc '' {y : _root_.Mat | y ∈ _root_.N11Fin.l0basis} =
        Set.range (fun k : Fin 28 => (basisL k).1) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy
        have hk28 : k < 28 := by
          have hlen := _root_.N11Fin.l0basis_length
          rw [hlen] at hk
          exact hk
        refine ⟨⟨k, hk28⟩, ?_⟩
        simp only [basisL, l0basisMat]
        rw [← hky]
      · rintro ⟨k, rfl⟩
        exact ⟨l0basisMat k, List.getElem_mem _, rfl⟩
    rw [hset] at hencspan
    have hS : Submodule.map (KNf F2).subtype
        (Submodule.span F2 (Set.range basisL)) =
        Submodule.span F2 (Set.range (fun k : Fin 28 => (basisL k).1)) := by
      rw [Submodule.map_span]
      congr 1
      ext z
      constructor
      · rintro ⟨x, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨basisL k, ⟨k, rfl⟩, rfl⟩
    have hmap : A.1 ∈ Submodule.map (KNf F2).subtype
        (Submodule.span F2 (Set.range basisL)) := by
      rw [hS]
      exact hencspan
    rcases Submodule.mem_map.mp hmap with ⟨B, hB, hBA⟩
    have hBeq : B = A := by
      apply Subtype.ext
      exact hBA
    rw [hBeq] at hB
    exact hB
  · rw [Submodule.span_le]
    rintro A ⟨k, rfl⟩
    exact Submodule.subset_span (basisL_rank_one k)

lemma finrank_L0_eq_28 : Module.finrank F2 L0 = 28 := by
  rw [L0_eq_span_basisL]
  rw [finrank_span_eq_card basisL_linearIndependent]
  simp only [Fintype.card_fin]


/-! ## The 385 rank-one matrices -/

lemma boolLists_length : ∀ (n : Nat) (l : List Bool),
    l ∈ _root_.N11Fin.boolLists n → l.length = n := by
  intro n
  induction n with
  | zero =>
      intro l hl
      simp only [_root_.N11Fin.boolLists, List.mem_singleton] at hl
      rw [hl]
      rfl
  | succ n ih =>
      intro l hl
      rw [_root_.N11Fin.boolLists, List.mem_flatMap] at hl
      rcases hl with ⟨t, ht, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simp only [List.length_cons, ih t ht]
      · simp only [List.length_cons, ih t ht]

lemma list_bool_len_six {us : List Bool} (h : us.length = 6) :
    ∃ b0 b1 b2 b3 b4 b5 : Bool, us = [b0, b1, b2, b3, b4, b5] := by
  rcases us with _ | ⟨b0, us1⟩
  · simp only [List.length_nil] at h
    exact absurd h (by norm_num)
  rcases us1 with _ | ⟨b1, us2⟩
  · simp only [List.length_cons, List.length_nil] at h
    exact absurd h (by norm_num)
  rcases us2 with _ | ⟨b2, us3⟩
  · simp only [List.length_cons, List.length_nil] at h
    exact absurd h (by norm_num)
  rcases us3 with _ | ⟨b3, us4⟩
  · simp only [List.length_cons, List.length_nil] at h
    exact absurd h (by norm_num)
  rcases us4 with _ | ⟨b4, us5⟩
  · simp only [List.length_cons, List.length_nil] at h
    exact absurd h (by norm_num)
  rcases us5 with _ | ⟨b5, us6⟩
  · simp only [List.length_cons, List.length_nil] at h
    exact absurd h (by norm_num)
  rcases us6 with _ | ⟨b6, us7⟩
  · simp only [List.length_cons, List.length_nil] at h
    refine ⟨b0, b1, b2, b3, b4, b5, ?_⟩
    rfl
  · simp only [List.length_cons] at h
    have hle : 7 ≤ us7.length + 7 := by
      have := Nat.le_add_left 7 us7.length
      exact this
    rw [h] at hle
    exact absurd hle (by norm_num)

lemma rankOneRowsBool_uvMatList_six (b0 b1 b2 b3 b4 b5 : Bool) (v : Nat) :
    _root_.N11Fin.rankOneRowsBool
        (_root_.N11Fin.uvMatList [b0, b1, b2, b3, b4, b5] v) =
      (_root_.N11Fin.hasTrue [b0, b1, b2, b3, b4, b5] && !(Nat.beq v 0)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp only [_root_.N11Fin.rankOneRowsBool, _root_.N11Fin.rowsOf,
      _root_.N11Fin.uvMatList, _root_.N11Fin.hasTrue, List.any_eq_true,
      List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      Bool.false_eq_true, if_true, if_false, Bool.false_and, Bool.true_and,
      Bool.false_or, Bool.true_or, Bool.or_eq_true_iff, Bool.and_eq_true_iff,
      List.any_cons, List.any_nil, List.all_cons, List.all_nil,
      Nat.beq_refl, Bool.not_true, Bool.not_false, true_and, false_and,
      Bool.and_true, Bool.false_and, Bool.true_and, Bool.true_or, Bool.or_true,
      Bool.or_false, Bool.or_self, Bool.and_self,
      exists_eq_left, exists_prop, forall_eq, forall_eq_or_imp]

lemma rankOneRowsBool_uvMatList {us : List Bool} {v : Nat}
    (hlen : us.length = 6) (hv : v ≠ 0)
    (ht : _root_.N11Fin.hasTrue us = true) :
    _root_.N11Fin.rankOneRowsBool (_root_.N11Fin.uvMatList us v) = true := by
  obtain ⟨b0, b1, b2, b3, b4, b5, rfl⟩ := list_bool_len_six hlen
  rw [rankOneRowsBool_uvMatList_six]
  have hb : (Nat.beq v 0) = false := _root_.N11Fin.nat_beq_false_of_ne hv
  rw [ht, hb]
  rfl

lemma rowsSmall_uvMatList {us : List Bool} {v : Nat}
    (hlen : us.length = 6) (hvlt : v < 64) :
    _root_.N11Fin.rowsSmall (_root_.N11Fin.uvMatList us v) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, rfl⟩ := list_bool_len_six hlen
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp only [_root_.N11Fin.rowsSmall, _root_.N11Fin.uvMatList, Bool.false_eq_true,
      if_true, if_false, Nat.zero_lt_succ, hvlt, and_self, and_true]

lemma validMats_spec {M : _root_.Mat} (hM : M ∈ _root_.N11Fin.validMats) :
    _root_.N11Fin.inKNf M = true ∧ _root_.N11Fin.rowsSmall M ∧
      _root_.N11Fin.rankOneRowsBool M = true := by
  have hmap : M ∈ _root_.N11Fin.validUVList.map
      (fun p => _root_.N11Fin.uvMatList p.1 p.2) := by
    rwa [_root_.N11Fin.validMats_eq]
  rw [List.mem_map] at hmap
  rcases hmap with ⟨p, hp, rfl⟩
  let us := p.1
  let v := p.2
  have hfilter := List.mem_filter.mp hp
  have hallUV := hfilter.1
  have hvalid := hfilter.2
  rw [_root_.N11Fin.allUV, List.mem_flatMap] at hallUV
  rcases hallUV with ⟨us0, hus0, hvmem⟩
  rw [List.mem_map] at hvmem
  rcases hvmem with ⟨v0, hv0mem, hpair⟩
  have hpair1 : (us0, v0) = p := hpair
  have husEq : us = us0 := (congrArg Prod.fst hpair1).symm
  have hvEq : v = v0 := (congrArg Prod.snd hpair1).symm
  have hlen : us.length = 6 := by
    rw [husEq]
    exact boolLists_length 6 us0 hus0
  have hvlt : v < 64 := by
    rw [hvEq]
    exact List.mem_range.mp hv0mem
  simp only [_root_.N11Fin.validUV, Bool.and_eq_true_iff] at hvalid
  obtain ⟨⟨hne, htrue⟩, hin⟩ := hvalid
  have hvne : v ≠ 0 := by
    intro hz
    have hb : Nat.beq v 0 = false := _root_.N11Fin.not_true_eq_false hne
    rw [hz] at hb
    exact absurd hb.symm Bool.false_ne_true
  exact ⟨hin, rowsSmall_uvMatList hlen hvlt,
    rankOneRowsBool_uvMatList hlen hvne htrue⟩

lemma validMats_rankOneKNf {M : _root_.Mat} (hM : M ∈ _root_.N11Fin.validMats) :
    _root_.N11Fin.rankOneKNf M := by
  obtain ⟨hin, hsmall, hrank⟩ := validMats_spec hM
  exact ⟨(isKNf_iff_enc_mem_KNf hsmall).mpr
    ((enc_mem_KNf_iff_of_rowsSmall hsmall).mpr hin), hrank⟩

noncomputable def rankOneEquivValid :
    {A : KNf F2 // A.1.rank = 1} ≃
      {M : _root_.Mat // M ∈ _root_.N11Fin.validMats} where
  toFun A := by
    have hsmall : _root_.N11Fin.rowsSmall (dec A.1.1) := rowsSmall_dec A.1.1
    have hKNf : _root_.N11Fin.IsKNf (dec A.1.1) := by
      apply (isKNf_iff_enc_mem_KNf hsmall).mpr
      rw [enc_dec A.1.1]
      exact A.1.2
    have hR : _root_.N11Fin.rankOneRowsBool (dec A.1.1) = true :=
      rankOneRowsBool_of_rank_eq_one hsmall (by rw [enc_dec A.1.1]; exact A.2)
    exact ⟨dec A.1.1, _root_.N11Fin.rankOneKNf_mem_validMats ⟨hKNf, hR⟩⟩
  invFun M := by
    have hspec := validMats_spec M.2
    have hmem : enc M.1 ∈ KNf F2 :=
      (enc_mem_KNf_iff_of_rowsSmall hspec.2.1).mpr hspec.1
    exact ⟨⟨enc M.1, hmem⟩,
      rank_eq_one_of_rankOneRowsBool hspec.2.1 hspec.2.2⟩
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    exact enc_dec A.1.1
  right_inv M := by
    apply Subtype.ext
    exact dec_enc (validMats_spec M.2).2.1

lemma validMats_subtype_card :
    Fintype.card {M : _root_.Mat // M ∈ _root_.N11Fin.validMats} = 385 := by
  have hnodup := _root_.N11Fin.validMats_nodup
  have hlen := _root_.N11Fin.validMats_length
  let invFun : {M : _root_.Mat // M ∈ _root_.N11Fin.validMats} →
      Fin _root_.N11Fin.validMats.length :=
    fun M => ⟨(List.mem_iff_getElem.mp M.2).choose,
      (List.mem_iff_getElem.mp M.2).choose_spec.1⟩
  let e : Fin _root_.N11Fin.validMats.length ≃
      {M : _root_.Mat // M ∈ _root_.N11Fin.validMats} :=
    { toFun := fun i =>
        ⟨_root_.N11Fin.validMats[i.val]'i.isLt, List.getElem_mem i.isLt⟩
      invFun := invFun
      left_inv := fun i => by
        apply Fin.ext
        have hmem : _root_.N11Fin.validMats[i.val]'i.isLt ∈
            _root_.N11Fin.validMats := List.getElem_mem i.isLt
        have hget := (List.mem_iff_getElem.mp hmem).choose_spec.2
        have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hget
        exact hidx
      right_inv := fun M => by
        apply Subtype.ext
        exact (List.mem_iff_getElem.mp M.2).choose_spec.2 }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_fin, hlen] at hcard
  exact hcard.symm

lemma rankOneCount_proved : rankOneCount := by
  classical
  haveI : Fintype (KNf F2) := Fintype.ofFinite (KNf F2)
  rw [rankOneCount, Nat.card_eq_fintype_card]
  have h := Fintype.card_congr rankOneEquivValid
  rw [h, validMats_subtype_card]


/-! ## Transport of `L0`, complement spans, and exception spans -/

lemma span_rowsSmall {P : _root_.Mat → Prop}
    (hP : ∀ M, P M → _root_.N11Fin.rowsSmall M) {x : _root_.Mat}
    (h : _root_.N11Fin.Span P x) : _root_.N11Fin.rowsSmall x := by
  induction h with
  | zero => exact _root_.N11Fin.rowsSmall_zero
  | single hp => exact hP _ hp
  | add _ _ ih1 ih2 => exact _root_.N11Fin.rowsSmall_mxor ih1 ih2

/-- The span of the encoded `P`-matrices inside `KNf F₂`. -/
noncomputable def knfSpanOf (P : _root_.Mat → Prop)
    (hP : ∀ M, P M → _root_.N11Fin.IsKNf M) : Submodule F2 (KNf F2) :=
  Submodule.span F2 (Set.range (fun M : {M : _root_.Mat // P M} =>
    ⟨enc M.1, (enc_mem_KNf_iff_of_rowsSmall
      (_root_.N11Fin.rowsSmall_of_isKNf (hP M.1 M.2))).mpr
      (_root_.N11Fin.inKNf_of_isKNf (hP M.1 M.2))⟩))

lemma knfSpanOf_map_subtype (P : _root_.Mat → Prop)
    (hP : ∀ M, P M → _root_.N11Fin.IsKNf M) :
    (knfSpanOf P hP).map (KNf F2).subtype =
      Submodule.span F2 (enc '' {M : _root_.Mat | P M}) := by
  rw [knfSpanOf, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨x, ⟨⟨M, hM⟩, rfl⟩, rfl⟩
    exact ⟨M, hM, rfl⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨_, ⟨⟨M, hM⟩, rfl⟩, rfl⟩

lemma map_subtype_injective {S T : Submodule F2 (KNf F2)}
    (h : S.map (KNf F2).subtype = T.map (KNf F2).subtype) : S = T := by
  ext A
  constructor
  · intro hA
    have hmem : A.1 ∈ T.map (KNf F2).subtype := by
      rw [← h]
      exact Submodule.mem_map.mpr ⟨A, hA, rfl⟩
    rcases Submodule.mem_map.mp hmem with ⟨B, hB, hBA⟩
    have hAB : B = A := Subtype.ext hBA
    rwa [hAB] at hB
  · intro hA
    have hmem : A.1 ∈ S.map (KNf F2).subtype := by
      rw [h]
      exact Submodule.mem_map.mpr ⟨A, hA, rfl⟩
    rcases Submodule.mem_map.mp hmem with ⟨B, hB, hBA⟩
    have hAB : B = A := Subtype.ext hBA
    rwa [hAB] at hB

lemma knfSpanOf_eq_of_ambient {P Q : _root_.Mat → Prop}
    (hP : ∀ M, P M → _root_.N11Fin.IsKNf M)
    (hQ : ∀ M, Q M → _root_.N11Fin.IsKNf M)
    (h : Submodule.span F2 (enc '' {M : _root_.Mat | P M}) =
      Submodule.span F2 (enc '' {M : _root_.Mat | Q M})) :
    knfSpanOf P hP = knfSpanOf Q hQ := by
  apply map_subtype_injective
  rw [knfSpanOf_map_subtype, knfSpanOf_map_subtype, h]

lemma spans_equal_of_span_iff {P Q : _root_.Mat → Prop}
    (hP : ∀ M, P M → _root_.N11Fin.rowsSmall M)
    (hQ : ∀ M, Q M → _root_.N11Fin.rowsSmall M)
    (h : ∀ x, _root_.N11Fin.Span P x ↔ _root_.N11Fin.Span Q x) :
    Submodule.span F2 (enc '' {M : _root_.Mat | P M}) =
      Submodule.span F2 (enc '' {M : _root_.Mat | Q M}) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨M, hM, rfl⟩
    have hM' := (h M).mp (_root_.N11Fin.Span.single hM)
    exact (enc_mem_span_iff hQ (hP M hM)).mpr hM'
  · rw [Submodule.span_le]
    rintro z ⟨M, hM, rfl⟩
    have hM' := (h M).mpr (_root_.N11Fin.Span.single hM)
    exact (enc_mem_span_iff hP (hQ M hM)).mpr hM'

lemma compPred_isKNf (n m : Nat) :
    ∀ M, _root_.N11Fin.compPred n m M → _root_.N11Fin.IsKNf M :=
  fun _ h => h.1.1

lemma compSpanK_eq_complementSpan (n m : Nat) :
    knfSpanOf (_root_.N11Fin.compPred n m) (compPred_isKNf n m) =
      complementSpan (v6OfNat n) (v6OfNat m) := by
  apply le_antisymm
  · rw [knfSpanOf, Submodule.span_le]
    rintro A ⟨⟨M, hM⟩, rfl⟩
    apply Submodule.subset_span
    have hsmall : _root_.N11Fin.rowsSmall M :=
      _root_.N11Fin.rowsSmall_of_isKNf hM.1.1
    have hrank : (enc M).rank = 1 :=
      rank_eq_one_of_rankOneRowsBool hsmall hM.1.2
    have hcond : Matrix.vecMul (v6OfNat m) (enc M) ≠ 0 ∨
        Matrix.mulVec (enc M) (v6OfNat n) ≠ 0 := by
      obtain ⟨_, hc⟩ := hM
      rw [Bool.or_eq_true_iff] at hc
      rcases hc with hv | hm
      · left; exact (vecMulNZ_eq_true_iff hsmall).mp hv
      · right; exact (mulVecNZ_eq_true_iff hsmall).mp hm
    exact ⟨hrank, hcond⟩
  · rw [complementSpan, Submodule.span_le]
    rintro A ⟨hArank, hAcond⟩
    let M : _root_.Mat := dec A.1
    have hMsmall : _root_.N11Fin.rowsSmall M := rowsSmall_dec A.1
    have hMenc : enc M = A.1 := enc_dec A.1
    have hMKNf : _root_.N11Fin.IsKNf M := by
      apply (isKNf_iff_enc_mem_KNf hMsmall).mpr
      rw [hMenc]
      exact A.2
    have hMrank : _root_.N11Fin.rankOneRowsBool M = true :=
      rankOneRowsBool_of_rank_eq_one hMsmall (by rw [hMenc]; exact hArank)
    have hMcond : (_root_.N11Fin.vecMulNZ m M ||
        _root_.N11Fin.mulVecNZ M n) = true := by
      rw [Bool.or_eq_true_iff]
      rcases hAcond with hv | hm
      · left
        apply (vecMulNZ_eq_true_iff hMsmall).mpr
        rw [← hMenc] at hv
        exact hv
      · right
        apply (mulVecNZ_eq_true_iff hMsmall).mpr
        rw [← hMenc] at hm
        exact hm
    have hcomp : _root_.N11Fin.compPred n m M := ⟨⟨hMKNf, hMrank⟩, hMcond⟩
    have hAeq : A = (⟨enc M, (enc_mem_KNf_iff_of_rowsSmall hMsmall).mpr
        (_root_.N11Fin.inKNf_of_isKNf hMKNf)⟩ : KNf F2) := by
      apply Subtype.ext
      exact hMenc.symm
    rw [hAeq]
    apply Submodule.subset_span
    exact ⟨⟨M, hcomp⟩, rfl⟩

lemma rankOnePred_isKNf :
    ∀ M, _root_.N11Fin.rankOneKNf M → _root_.N11Fin.IsKNf M :=
  fun _ h => h.1

lemma rankOneSpanK_eq_L0 :
    knfSpanOf (fun M => _root_.N11Fin.rankOneKNf M) rankOnePred_isKNf = L0 := by
  apply le_antisymm
  · rw [knfSpanOf, Submodule.span_le]
    rintro A ⟨⟨M, hM⟩, rfl⟩
    apply Submodule.subset_span
    exact rank_eq_one_of_rankOneRowsBool
      (_root_.N11Fin.rowsSmall_of_isKNf hM.1) hM.2
  · rw [L0, Submodule.span_le]
    rintro A hArank
    let M : _root_.Mat := dec A.1
    have hMsmall : _root_.N11Fin.rowsSmall M := rowsSmall_dec A.1
    have hMenc : enc M = A.1 := enc_dec A.1
    have hMKNf : _root_.N11Fin.IsKNf M := by
      apply (isKNf_iff_enc_mem_KNf hMsmall).mpr
      rw [hMenc]
      exact A.2
    have hMrank : _root_.N11Fin.rankOneRowsBool M = true :=
      rankOneRowsBool_of_rank_eq_one hMsmall (by rw [hMenc]; exact hArank)
    have hAeq : A = (⟨enc M, (enc_mem_KNf_iff_of_rowsSmall hMsmall).mpr
        (_root_.N11Fin.inKNf_of_isKNf hMKNf)⟩ : KNf F2) := by
      apply Subtype.ext
      exact hMenc.symm
    rw [hAeq]
    apply Submodule.subset_span
    exact ⟨⟨M, ⟨hMKNf, hMrank⟩⟩, rfl⟩

lemma compSpan_eq_L0_iff_L0Covered (n m : Nat) :
    complementSpan (v6OfNat n) (v6OfNat m) = L0 ↔ _root_.N11Fin.L0Covered n m := by
  constructor
  · intro heq
    rw [_root_.N11Fin.L0Covered_iff]
    have hcomp := compSpanK_eq_complementSpan n m
    have hrank := rankOneSpanK_eq_L0
    have hamb : Submodule.span F2 (enc '' {M : _root_.Mat | _root_.N11Fin.compPred n m M}) =
        Submodule.span F2 (enc '' {M : _root_.Mat | _root_.N11Fin.rankOneKNf M}) := by
      have hknf : knfSpanOf (_root_.N11Fin.compPred n m) (compPred_isKNf n m) =
          knfSpanOf (fun M => _root_.N11Fin.rankOneKNf M) rankOnePred_isKNf := by
        rw [hcomp, hrank, heq]
      have h1 := knfSpanOf_map_subtype (_root_.N11Fin.compPred n m)
        (compPred_isKNf n m)
      have h2 := knfSpanOf_map_subtype (fun M => _root_.N11Fin.rankOneKNf M)
        rankOnePred_isKNf
      rw [← h1, ← h2, hknf]
    intro x
    by_cases hx : _root_.N11Fin.rowsSmall x
    · rw [← enc_mem_span_iff (fun M h => _root_.N11Fin.rowsSmall_of_isKNf (compPred_isKNf n m M h)) hx,
        ← enc_mem_span_iff (fun M h => _root_.N11Fin.rowsSmall_of_isKNf (rankOnePred_isKNf M h)) hx,
        hamb]
    · constructor
      · intro hs
        exact absurd (span_rowsSmall
          (fun M h => _root_.N11Fin.rowsSmall_of_isKNf (compPred_isKNf n m M h)) hs) hx
      · intro hs
        exact absurd (span_rowsSmall
          (fun M h => _root_.N11Fin.rowsSmall_of_isKNf (rankOnePred_isKNf M h)) hs) hx
  · intro hcov
    have hall := (_root_.N11Fin.L0Covered_iff).mp hcov
    have hamb := spans_equal_of_span_iff
      (fun M h => _root_.N11Fin.rowsSmall_of_isKNf (compPred_isKNf n m M h))
      (fun M h => _root_.N11Fin.rowsSmall_of_isKNf (rankOnePred_isKNf M h))
      hall
    have hknf := knfSpanOf_eq_of_ambient (compPred_isKNf n m) rankOnePred_isKNf hamb
    rw [← compSpanK_eq_complementSpan n m, hknf, rankOneSpanK_eq_L0]

/-! ## Exception spans -/

/-- Pure rank-two generators of the exceptional span. -/
def rankTwoPred (n m : Nat) (M : _root_.Mat) : Prop :=
  _root_.N11Fin.IsKNf M ∧ _root_.N11Fin.rankTwoRowsBool M = true ∧
    (_root_.N11Fin.vecMulNZ m M && _root_.N11Fin.mulVecNZ M n) = true

lemma rankTwoPred_isKNf (n m : Nat) :
    ∀ M, rankTwoPred n m M → _root_.N11Fin.IsKNf M :=
  fun _ h => h.1

lemma excPred_isKNf (n m : Nat) :
    ∀ M, _root_.N11Fin.excPred n m M → _root_.N11Fin.IsKNf M := by
  intro M hM
  rcases hM with h1 | h2
  · exact h1.1.1
  · exact h2.1

lemma rankTwoSpanK_eq (n m : Nat) :
    knfSpanOf (rankTwoPred n m) (rankTwoPred_isKNf n m) =
      Submodule.span F2 {A : KNf F2 | A.1.rank = 2 ∧
        Matrix.vecMul (v6OfNat m) A.1 ≠ 0 ∧
        Matrix.mulVec A.1 (v6OfNat n) ≠ 0} := by
  apply le_antisymm
  · rw [knfSpanOf, Submodule.span_le]
    rintro A ⟨⟨M, hM⟩, rfl⟩
    apply Submodule.subset_span
    have hsmall : _root_.N11Fin.rowsSmall M :=
      _root_.N11Fin.rowsSmall_of_isKNf hM.1
    have hrank : (enc M).rank = 2 :=
      rank_eq_two_of_rankTwoRowsBool hsmall hM.2.1
    have hcond : Matrix.vecMul (v6OfNat m) (enc M) ≠ 0 ∧
        Matrix.mulVec (enc M) (v6OfNat n) ≠ 0 := by
      obtain ⟨_, _, hc⟩ := hM
      rw [Bool.and_eq_true_iff] at hc
      exact ⟨(vecMulNZ_eq_true_iff hsmall).mp hc.1,
        (mulVecNZ_eq_true_iff hsmall).mp hc.2⟩
    exact ⟨hrank, hcond.1, hcond.2⟩
  · rw [Submodule.span_le]
    rintro A ⟨hArank, hAv, hAm⟩
    let M : _root_.Mat := dec A.1
    have hMsmall : _root_.N11Fin.rowsSmall M := rowsSmall_dec A.1
    have hMenc : enc M = A.1 := enc_dec A.1
    have hMKNf : _root_.N11Fin.IsKNf M := by
      apply (isKNf_iff_enc_mem_KNf hMsmall).mpr
      rw [hMenc]
      exact A.2
    have hMrank : _root_.N11Fin.rankTwoRowsBool M = true :=
      rankTwoRowsBool_of_rank_eq_two hMsmall (by rw [hMenc]; exact hArank)
    have hMcond : (_root_.N11Fin.vecMulNZ m M &&
        _root_.N11Fin.mulVecNZ M n) = true := by
      rw [Bool.and_eq_true_iff]
      constructor
      · apply (vecMulNZ_eq_true_iff hMsmall).mpr
        rw [← hMenc] at hAv
        exact hAv
      · apply (mulVecNZ_eq_true_iff hMsmall).mpr
        rw [← hMenc] at hAm
        exact hAm
    have hAeq : A = (⟨enc M, (enc_mem_KNf_iff_of_rowsSmall hMsmall).mpr
        (_root_.N11Fin.inKNf_of_isKNf hMKNf)⟩ : KNf F2) := by
      apply Subtype.ext
      exact hMenc.symm
    rw [hAeq]
    apply Submodule.subset_span
    exact ⟨⟨M, ⟨hMKNf, hMrank, hMcond⟩⟩, rfl⟩

lemma excSpanK_eq_exceptionSpan (n m : Nat) :
    knfSpanOf (_root_.N11Fin.excPred n m) (excPred_isKNf n m) =
      exceptionSpan (v6OfNat n) (v6OfNat m) := by
  have hsplit : knfSpanOf (_root_.N11Fin.excPred n m) (excPred_isKNf n m) =
      knfSpanOf (_root_.N11Fin.compPred n m) (compPred_isKNf n m) ⊔
        knfSpanOf (rankTwoPred n m) (rankTwoPred_isKNf n m) := by
    rw [knfSpanOf, knfSpanOf, knfSpanOf]
    have hset : Set.range (fun M : {M : _root_.Mat // _root_.N11Fin.excPred n m M} =>
        (⟨enc M.1, (enc_mem_KNf_iff_of_rowsSmall
          (_root_.N11Fin.rowsSmall_of_isKNf (excPred_isKNf n m M.1 M.2))).mpr
          (_root_.N11Fin.inKNf_of_isKNf (excPred_isKNf n m M.1 M.2))⟩ : KNf F2)) =
        Set.range (fun M : {M : _root_.Mat // _root_.N11Fin.compPred n m M} =>
          (⟨enc M.1, (enc_mem_KNf_iff_of_rowsSmall
            (_root_.N11Fin.rowsSmall_of_isKNf (compPred_isKNf n m M.1 M.2))).mpr
            (_root_.N11Fin.inKNf_of_isKNf (compPred_isKNf n m M.1 M.2))⟩ : KNf F2)) ∪
        Set.range (fun M : {M : _root_.Mat // rankTwoPred n m M} =>
          (⟨enc M.1, (enc_mem_KNf_iff_of_rowsSmall
            (_root_.N11Fin.rowsSmall_of_isKNf (rankTwoPred_isKNf n m M.1 M.2))).mpr
            (_root_.N11Fin.inKNf_of_isKNf (rankTwoPred_isKNf n m M.1 M.2))⟩ : KNf F2)) := by
      ext z
      constructor
      · rintro ⟨⟨M, hM⟩, rfl⟩
        rcases hM with h1 | h2
        · exact Or.inl ⟨⟨M, h1⟩, Subtype.ext rfl⟩
        · exact Or.inr ⟨⟨M, h2⟩, Subtype.ext rfl⟩
      · intro hz
        rcases hz with ⟨⟨M, hM⟩, rfl⟩ | ⟨⟨M, hM⟩, rfl⟩
        · exact ⟨⟨M, Or.inl hM⟩, Subtype.ext rfl⟩
        · exact ⟨⟨M, Or.inr hM⟩, Subtype.ext rfl⟩
    rw [hset, Submodule.span_union]
  rw [hsplit, compSpanK_eq_complementSpan, rankTwoSpanK_eq]
  rw [exceptionSpan]

lemma exc_full_implies_exceptionSpan_finrank {n m : Nat}
    (h : ∀ x : _root_.Mat, _root_.N11Fin.Span (_root_.N11Fin.excPred n m) x ↔
      _root_.N11Fin.IsKNf x) :
    Module.finrank F2 (exceptionSpan (v6OfNat n) (v6OfNat m)) = 31 := by
  rw [← excSpanK_eq_exceptionSpan]
  let S := knfSpanOf (_root_.N11Fin.excPred n m) (excPred_isKNf n m)
  have htop : S = ⊤ := by
    ext A
    constructor
    · intro _
      trivial
    · intro _
      have hsmall : _root_.N11Fin.rowsSmall (dec A.1) := rowsSmall_dec A.1
      have hMKNf : _root_.N11Fin.IsKNf (dec A.1) := by
        apply (isKNf_iff_enc_mem_KNf hsmall).mpr
        rw [enc_dec A.1]
        exact A.2
      have hsp := (h (dec A.1)).mpr hMKNf
      have hamb : A.1 ∈ Submodule.span F2
          (enc '' {M : _root_.Mat | _root_.N11Fin.excPred n m M}) := by
        have := enc_mem_span_of_span hsp
        rwa [enc_dec A.1] at this
      have hmap := knfSpanOf_map_subtype (_root_.N11Fin.excPred n m)
        (excPred_isKNf n m)
      have hmem : A.1 ∈ S.map (KNf F2).subtype := by
        rw [hmap]
        exact hamb
      rcases Submodule.mem_map.mp hmem with ⟨B, hB, hBA⟩
      have hAB : B = A := Subtype.ext hBA
      rwa [hAB] at hB
  rw [show knfSpanOf (_root_.N11Fin.excPred n m) (excPred_isKNf n m) = S from rfl,
    htop, finrank_top, finrank_KNf]


/-! ## The 19 exceptional pairs and `lem_exceptions` -/

/-- Boolean check that all exceptional pairs have entries below 64. -/
def exceptionPairsLt64Check : Bool :=
  _root_.N11Fin.exceptionPairs.all fun p => Nat.blt p.1 64 && Nat.blt p.2 64

/-- Kernel-checked truth of `exceptionPairsLt64Check`. -/
theorem exceptionPairsLt64Check_true : exceptionPairsLt64Check = true := by rfl

lemma exceptionPairs_mem_props {p : Nat × Nat}
    (hp : p ∈ _root_.N11Fin.exceptionPairs) :
    p.1 < 64 ∧ p.2 < 64 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  have hlt := (List.all_eq_true.mp exceptionPairsLt64Check_true) p hp
  rw [Bool.and_eq_true_iff] at hlt
  have hlt1 : p.1 < 64 := by
    have h := hlt.1
    rwa [Nat.blt_eq] at h
  have hlt2 : p.2 < 64 := by
    have h := hlt.2
    rwa [Nat.blt_eq] at h
  have hnz := (List.all_eq_true.mp _root_.N11Fin.exceptionPairs_nonzero) p hp
  rw [Bool.and_eq_true_iff] at hnz
  have hn1 : p.1 ≠ 0 := (not_beq_zero_true_iff p.1).mp hnz.1
  have hn2 : p.2 ≠ 0 := (not_beq_zero_true_iff p.2).mp hnz.2
  exact ⟨hlt1, hlt2, hn1, hn2⟩

lemma isExceptional_iff_mask (n m : Nat) (hn : n < 64) (hm : m < 64)
    (hn0 : n ≠ 0) (hm0 : m ≠ 0) :
    IsExceptional (v6OfNat n) (v6OfNat m) ↔
      _root_.N11Fin.exceptionPairBool n m = true := by
  unfold IsExceptional
  change (¬ (complementSpan (v6OfNat n) (v6OfNat m) = L0)) ↔
    _root_.N11Fin.exceptionPairBool n m = true
  rw [compSpan_eq_L0_iff_L0Covered]
  exact (_root_.N11Fin.exceptionPairBool_iff_not_L0Covered (mu := n) (nu := m)
    hn hm hn0 hm0).symm

noncomputable def v6Equiv : Fin 64 ≃ (Fin 6 → F2) :=
  Equiv.ofBijective (fun n : Fin 64 => v6OfNat n.val) (by
    constructor
    · intro a b h
      exact Fin.ext ((v6OfNat_eq_iff a.isLt b.isLt).mp h)
    · intro v
      obtain ⟨n, hnlt, hnv⟩ := v6OfNat_surj v
      exact ⟨⟨n, hnlt⟩, hnv⟩)

noncomputable def excMaskEquiv :
    {p : Fin 64 × Fin 64 // p.1.val ≠ 0 ∧ p.2.val ≠ 0 ∧
      _root_.N11Fin.exceptionPairBool p.1.val p.2.val = true} ≃
    {p : (Fin 6 → F2) × (Fin 6 → F2) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      IsExceptional p.1 p.2} where
  toFun p :=
    ⟨(v6OfNat p.1.1.val, v6OfNat p.1.2.val),
      ⟨by
        intro hv
        exact p.2.1 ((v6OfNat_eq_zero_iff p.1.1.isLt).mp hv),
       by
        intro hv
        exact p.2.2.1 ((v6OfNat_eq_zero_iff p.1.2.isLt).mp hv),
       (isExceptional_iff_mask p.1.1.val p.1.2.val p.1.1.isLt p.1.2.isLt
         p.2.1 p.2.2.1).mpr p.2.2.2⟩⟩
  invFun q :=
    let n : Fin 64 := v6Equiv.symm q.1.1
    let m : Fin 64 := v6Equiv.symm q.1.2
    have hnv : v6OfNat n.val = q.1.1 := v6Equiv.apply_symm_apply q.1.1
    have hmv : v6OfNat m.val = q.1.2 := v6Equiv.apply_symm_apply q.1.2
    have hn0 : n.val ≠ 0 := by
      intro hz
      apply q.2.1
      rw [← hnv, hz]
      exact v6OfNat_zero
    have hm0 : m.val ≠ 0 := by
      intro hz
      apply q.2.2.1
      rw [← hmv, hz]
      exact v6OfNat_zero
    have hexc' : IsExceptional (v6OfNat n.val) (v6OfNat m.val) := by
      rw [hnv, hmv]
      exact q.2.2.2
    ⟨(n, m), hn0, hm0,
      (isExceptional_iff_mask n.val m.val n.isLt m.isLt hn0 hm0).mp hexc'⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have hnv : v6OfNat (v6Equiv.symm (v6OfNat p.1.1.val)).val =
          v6OfNat p.1.1.val := v6Equiv.apply_symm_apply _
      exact (v6OfNat_eq_iff (v6Equiv.symm _).isLt p.1.1.isLt).mp hnv
    · apply Fin.ext
      have hmv : v6OfNat (v6Equiv.symm (v6OfNat p.1.2.val)).val =
          v6OfNat p.1.2.val := v6Equiv.apply_symm_apply _
      exact (v6OfNat_eq_iff (v6Equiv.symm _).isLt p.1.2.isLt).mp hmv
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · exact v6Equiv.apply_symm_apply q.1.1
    · exact v6Equiv.apply_symm_apply q.1.2

/-- The mask space of the 19 example pairs is equivalent to the list of 19 pairs. -/
noncomputable def maskExceptionEquivPairs :
    {p : Fin 64 × Fin 64 // p.1.val ≠ 0 ∧ p.2.val ≠ 0 ∧
      _root_.N11Fin.exceptionPairBool p.1.val p.2.val = true} ≃
    {q : Nat × Nat // q ∈ _root_.N11Fin.exceptionPairs} where
  toFun p :=
    ⟨(p.1.1.val, p.1.2.val),
      (_root_.N11Fin.isExceptionPair_iff p.1.1.val p.1.2.val).mp p.2.2.2⟩
  invFun q := by
    have hprops := exceptionPairs_mem_props q.2
    refine ⟨(⟨q.1.1, hprops.1⟩, ⟨q.1.2, hprops.2.1⟩),
      hprops.2.2.1, hprops.2.2.2, ?_⟩
    exact (_root_.N11Fin.isExceptionPair_iff q.1.1 q.1.2).mpr q.2
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> rfl
  right_inv q := by
    apply Subtype.ext
    rfl

lemma exceptionPairs_subtype_card :
    Fintype.card {q : Nat × Nat // q ∈ _root_.N11Fin.exceptionPairs} = 19 := by
  have hnodup := _root_.N11Fin.exceptionPairs_nodup
  have hlen := _root_.N11Fin.exceptionPairs_length
  let invFun : {q : Nat × Nat // q ∈ _root_.N11Fin.exceptionPairs} →
      Fin _root_.N11Fin.exceptionPairs.length :=
    fun q => ⟨(List.mem_iff_getElem.mp q.2).choose,
      (List.mem_iff_getElem.mp q.2).choose_spec.1⟩
  let e : Fin _root_.N11Fin.exceptionPairs.length ≃
      {q : Nat × Nat // q ∈ _root_.N11Fin.exceptionPairs} :=
    { toFun := fun i =>
        ⟨_root_.N11Fin.exceptionPairs[i.val]'i.isLt, List.getElem_mem i.isLt⟩
      invFun := invFun
      left_inv := fun i => by
        apply Fin.ext
        have hmem : _root_.N11Fin.exceptionPairs[i.val]'i.isLt ∈
            _root_.N11Fin.exceptionPairs := List.getElem_mem i.isLt
        have hget := (List.mem_iff_getElem.mp hmem).choose_spec.2
        exact (List.Nodup.getElem_inj_iff hnodup).mp hget
      right_inv := fun q => by
        apply Subtype.ext
        exact (List.mem_iff_getElem.mp q.2).choose_spec.2 }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_fin, hlen] at hcard
  exact hcard.symm

lemma exception_count_proved :
    Nat.card {p : (Fin 6 → F2) × (Fin 6 → F2) //
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ IsExceptional p.1 p.2} = 19 := by
  classical
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_congr excMaskEquiv.symm]
  rw [Fintype.card_congr maskExceptionEquivPairs]
  exact exceptionPairs_subtype_card

theorem lem_exceptions_proved : lem_exceptions := by
  refine ⟨rankOneCount_proved, finrank_L0_eq_28, exception_count_proved, ?_, ?_⟩
  · intro μ ν hμ hν hexc
    obtain ⟨n, hnlt, hnv⟩ := v6OfNat_surj μ
    obtain ⟨m, hmlt, hmv⟩ := v6OfNat_surj ν
    have hn0 : n ≠ 0 := by
      intro hz
      apply hμ
      rw [← hnv, hz]
      exact v6OfNat_zero
    have hm0 : m ≠ 0 := by
      intro hz
      apply hν
      rw [← hmv, hz]
      exact v6OfNat_zero
    have hexc' : IsExceptional (v6OfNat n) (v6OfNat m) := by
      rw [hnv, hmv]
      exact hexc
    have hpair : _root_.N11Fin.exceptionPairBool n m = true :=
      (isExceptional_iff_mask n m hnlt hmlt hn0 hm0).mp hexc'
    have hfull := _root_.N11Fin.exc_full_of_exceptionPair (mu := n) (nu := m)
      hnlt hmlt hn0 hm0 hpair
    have hfin := exc_full_implies_exceptionSpan_finrank hfull
    rw [← hnv, ← hmv]
    exact hfin
  · intro μ ν hμ hν hexc
    obtain ⟨n, hnlt, hnv⟩ := v6OfNat_surj μ
    obtain ⟨m, hmlt, hmv⟩ := v6OfNat_surj ν
    have hn0 : n ≠ 0 := by
      intro hz
      apply hμ
      rw [← hnv, hz]
      exact v6OfNat_zero
    have hm0 : m ≠ 0 := by
      intro hz
      apply hν
      rw [← hmv, hz]
      exact v6OfNat_zero
    have hnotexc : ¬ IsExceptional (v6OfNat n) (v6OfNat m) := by
      intro h'
      apply hexc
      rw [← hnv, ← hmv]
      exact h'
    have hpairFalse : _root_.N11Fin.exceptionPairBool n m = false := by
      cases hb : _root_.N11Fin.exceptionPairBool n m with
      | false => rfl
      | true =>
          exact absurd ((isExceptional_iff_mask n m hnlt hmlt hn0 hm0).mpr hb) hnotexc
    have hcov := _root_.N11Fin.covered_of_not_exceptionPair_fast hnlt hmlt hn0 hm0 hpairFalse
    have heq := (compSpan_eq_L0_iff_L0Covered n m).mpr hcov
    rw [← hnv, ← hmv]
    exact heq

end N11
end ZpdAffineRank
