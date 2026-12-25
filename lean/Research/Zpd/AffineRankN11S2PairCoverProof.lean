import Research.Zpd.AffineRankN11S2PairCoverSlices

/-!
# No two-dimensional pair space covers a nonzero `s = 2` slice

A pair space `Q` is projected onto its two coordinates. If a projection has
rank two, the corresponding column or row certificate applies. Otherwise both
projections have rank at most one and the joint certificate applies.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace N11
namespace S2PairCover

open N11PairCover

/-- The coordinate functional `A ↦ A₁₄`. -/
def coord14 : Module.Dual F2 (KNf F2) where
  toFun A := A.1 1 4
  map_add' A B := rfl
  map_smul' a A := rfl

/-- The coordinate functional `A ↦ A₃₄`. -/
def coord34 : Module.Dual F2 (KNf F2) where
  toFun A := A.1 3 4
  map_add' A B := rfl
  map_smul' a A := rfl

/-- The coordinate functional `A ↦ A₄₅`. -/
def coord45 : Module.Dual F2 (KNf F2) where
  toFun A := A.1 4 5
  map_add' A B := rfl
  map_smul' a A := rfl

/-- The functional whose three coefficients are the low bits of `c`. -/
def phiOfCoeff (c : Nat) : Module.Dual F2 (KNf F2) :=
  boolF2 (c.testBit 0) • coord14 + boolF2 (c.testBit 1) • coord34 +
    boolF2 (c.testBit 2) • coord45

lemma phiOfCoeff_apply (c : Nat) (A : KNf F2) :
    phiOfCoeff c A = boolF2 (c.testBit 0) * A.1 1 4 +
      boolF2 (c.testBit 1) * A.1 3 4 + boolF2 (c.testBit 2) * A.1 4 5 := rfl

/-- `2` vanishes in `F₂`. -/
lemma s2_two_eq_zero_f2 : (2 : F2) = 0 := ZMod.natCast_self 2

/-- `3` equals `1` in `F₂`. -/
lemma s2_three_eq_one_f2 : (3 : F2) = 1 := by
  apply ZMod.val_injective 2
  rw [ZMod.val_ofNat, ZMod.val_one_eq_one_mod]

/-- `phiAt` is the Boolean computation of `phiOfCoeff` on a coded matrix. -/
lemma phiOfCoeff_matOfCode (c x : Nat) :
    phiOfCoeff c (matOfCodeKNf x) = boolF2 (phiAt c x) := by
  change boolF2 (c.testBit 0) * boolF2 (N11PairCover.entryBit x 1 4) +
    boolF2 (c.testBit 1) * boolF2 (N11PairCover.entryBit x 3 4) +
    boolF2 (c.testBit 2) * boolF2 (N11PairCover.entryBit x 4 5) =
      boolF2 (phiAt c x)
  cases h0 : c.testBit 0 <;> cases h1 : c.testBit 1 <;> cases h2 : c.testBit 2 <;>
    cases e0 : N11PairCover.entryBit x 1 4 <;>
    cases e1 : N11PairCover.entryBit x 3 4 <;>
    cases e2 : N11PairCover.entryBit x 4 5 <;>
    simp only [phiAt, h0, h1, h2, e0, e1, e2, boolF2, Bool.false_eq_true,
      Bool.true_eq_false, ite_true, ite_false, Bool.xor_false, Bool.false_xor,
      Bool.xor_true, Bool.true_xor, Bool.not_true, Bool.not_false] <;>
    first
      | rfl
      | exact s2_two_eq_zero_f2
      | exact s2_three_eq_one_f2

/-- The certified matrix belongs to the rank-two slice of `phiOfCoeff`. -/
lemma coded_mem_slice (s : SliceCert) {i : Nat} (hi : i < 9) :
    (matOfCodeKNf (s.codes.getD i 0)).1.rank = 2 ∧
      phiOfCoeff s.coeff (matOfCodeKNf (s.codes.getD i 0)) = 1 := by
  refine ⟨rank_two_at s hi, ?_⟩
  rw [phiOfCoeff_matOfCode, (cert_data_at s hi).1]
  rfl

/-- The pair of row and column vectors killing a matrix. -/
def PairCoversC (q : (Fin 6 → F2) × (Fin 6 → F2)) (A : KNf F2) : Prop :=
  Matrix.vecMul q.1 A.1 = 0 ∧ Matrix.mulVec A.1 q.2 = 0

/-- A pair space covers all rank-two points of a slice. -/
def PairSpaceCoversC (Q : Submodule F2 ((Fin 6 → F2) × (Fin 6 → F2)))
    (φ : Module.Dual F2 (KNf F2)) : Prop :=
  ∀ A : KNf F2, A.1.rank = 2 ∧ φ A = 1 →
    ∃ q ∈ Q, q ≠ 0 ∧ PairCoversC q A

/-- First projection from a pair space. -/
def fstQ (Q : Submodule F2 ((Fin 6 → F2) × (Fin 6 → F2))) :
    Q →ₗ[F2] (Fin 6 → F2) := (LinearMap.fst F2 _ _).comp Q.subtype

/-- Second projection from a pair space. -/
def sndQ (Q : Submodule F2 ((Fin 6 → F2) × (Fin 6 → F2))) :
    Q →ₗ[F2] (Fin 6 → F2) := (LinearMap.snd F2 _ _).comp Q.subtype

lemma rank_range_fst_le (Q : Submodule F2 ((Fin 6 → F2) × (Fin 6 → F2)))
    (hQ : Module.finrank F2 Q ≤ 2) :
    Module.finrank F2 (LinearMap.range (fstQ Q)) ≤ 2 :=
  le_trans (LinearMap.finrank_range_le (fstQ Q)) hQ

lemma rank_range_snd_le (Q : Submodule F2 ((Fin 6 → F2) × (Fin 6 → F2)))
    (hQ : Module.finrank F2 Q ≤ 2) :
    Module.finrank F2 (LinearMap.range (sndQ Q)) ≤ 2 :=
  le_trans (LinearMap.finrank_range_le (sndQ Q)) hQ

/-- Rank-two image in a domain of dimension at most two forces injectivity. -/
lemma injective_of_range_two {W : Type*} [AddCommGroup W] [Module F2 W]
    [Module.Finite F2 W] (f : W →ₗ[F2] (Fin 6 → F2))
    (hW : Module.finrank F2 W ≤ 2) (hr : Module.finrank F2 (LinearMap.range f) = 2) :
    Function.Injective f := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hk
  have hkpos : 1 ≤ Module.finrank F2 (LinearMap.ker f) :=
    Submodule.one_le_finrank_iff.mpr hk
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  linarith

/-- A rank-two submodule has two nonzero distinct generators and exactly four elements. -/
lemma exists_two_generators {W : Type*} [AddCommGroup W] [Module F2 W]
    [Module.Finite F2 W] (f : W →ₗ[F2] (Fin 6 → F2))
    (hr : Module.finrank F2 (LinearMap.range f) = 2) :
    ∃ x y : Fin 6 → F2, x ∈ LinearMap.range f ∧ y ∈ LinearMap.range f ∧
      x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      ∀ z ∈ LinearMap.range f, z = 0 ∨ z = x ∨ z = y ∨ z = x + y := by
  obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_finrank
    (R := F2) (M := LinearMap.range f) (n := 2) (by rw [hr])
  let x : Fin 6 → F2 := (g 0).1
  let y : Fin 6 → F2 := (g 1).1
  have hfun : (![x, y] : Fin 2 → (Fin 6 → F2)) = fun i => (g i : Fin 6 → F2) := by
    funext i
    fin_cases i <;> rfl
  have hsub : LinearIndependent F2 (fun i => (g i : Fin 6 → F2)) :=
    hg.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)
  have hli : LinearIndependent F2 ![x, y] := by
    rw [hfun]
    exact hsub
  have hp := linearIndependent_fin2.mp hli
  have hy0 : y ≠ 0 := hp.1
  have hx0 : x ≠ 0 := by
    intro hx
    have h0 := hp.2 0
    rw [zero_smul, hx] at h0
    exact h0 rfl
  have hxy : x ≠ y := by
    intro heq
    have h1 := hp.2 1
    rw [one_smul, heq] at h1
    exact h1 rfl
  have hrangeSet : Set.range (![x, y] : Fin 2 → (Fin 6 → F2)) =
      ({x, y} : Set (Fin 6 → F2)) := by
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
  have hspanfin : Module.finrank F2 (Submodule.span F2 ({x, y} : Set (Fin 6 → F2))) = 2 := by
    rw [← hrangeSet, finrank_span_eq_card hli]
    simp only [Fintype.card_fin]
  have hspanle : Submodule.span F2 ({x, y} : Set (Fin 6 → F2)) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    intro z hz
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact (g 0).2
    · exact (g 1).2
  have heq : Submodule.span F2 ({x, y} : Set (Fin 6 → F2)) = LinearMap.range f :=
    Submodule.eq_of_le_of_finrank_eq hspanle (by rw [hspanfin, hr])
  refine ⟨x, y, (g 0).2, (g 1).2, hx0, hy0, hxy, ?_⟩
  intro z hz
  have hzspan : z ∈ Submodule.span F2 ({x, y} : Set (Fin 6 → F2)) := by
    rw [heq]
    exact hz
  rw [Submodule.mem_span_pair] at hzspan
  rcases hzspan with ⟨a, b, hab⟩
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl
  · left
    simpa only [zero_smul, add_zero] using hab.symm
  · right; right; left
    simpa only [zero_smul, one_smul, zero_add] using hab.symm
  · right; left
    simpa only [zero_smul, one_smul, add_zero] using hab.symm
  · right; right; right
    simpa only [one_smul] using hab.symm

/-- A nonzero submodule of dimension at most one is generated by one nonzero vector. -/
lemma exists_generator_of_ne_bot_of_le_one {W : Type*} [AddCommGroup W] [Module F2 W]
    [Module.Finite F2 W] (V : Submodule F2 W) (hV : Module.finrank F2 V ≤ 1)
    (hbot : V ≠ ⊥) : ∃ u : W, u ≠ 0 ∧ ∀ z ∈ V, z = 0 ∨ z = u := by
  obtain ⟨u, huV, hu0⟩ := V.ne_bot_iff.mp hbot
  have hVone : Module.finrank F2 V = 1 :=
    le_antisymm hV (Submodule.one_le_finrank_iff.mpr hbot)
  have hspan : Submodule.span F2 ({u} : Set W) ≤ V := by
    rw [Submodule.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact huV
  have heq : Submodule.span F2 ({u} : Set W) = V :=
    Submodule.eq_of_le_of_finrank_eq hspan (by rw [finrank_span_singleton hu0, hVone])
  refine ⟨u, hu0, ?_⟩
  intro z hz
  have hzspan : z ∈ Submodule.span F2 ({u} : Set W) := by
    rw [heq]
    exact hz
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hzspan
  rcases f2_eq_zero_or_one a with rfl | rfl
  · left
    simpa only [zero_smul] using ha.symm
  · right
    simpa only [one_smul] using ha.symm

/-- The zero submodule of `F₂⁶` has a convenient nonzero generator for the joint case. -/
lemma exists_generator_six_of_le_one (V : Submodule F2 (Fin 6 → F2))
    (hV : Module.finrank F2 V ≤ 1) :
    ∃ u : Fin 6 → F2, u ≠ 0 ∧ ∀ z ∈ V, z = 0 ∨ z = u := by
  by_cases hbot : V = ⊥
  · let e : Fin 6 → F2 := fun i => if i = 0 then 1 else 0
    have he0 : e ≠ 0 := by
      intro he
      have h0 := congrFun he 0
      simp only [e, Pi.zero_apply, if_true] at h0
      exact one_ne_zero_f2 h0
    refine ⟨e, he0, ?_⟩
    intro z hz
    left
    rw [hbot] at hz
    exact hz
  · exact exists_generator_of_ne_bot_of_le_one V hV hbot

/-- No pair space of dimension at most two covers a certified slice. -/
theorem no_pairSpaceCover_of_slice (s : SliceCert)
    (Q : Submodule F2 ((Fin 6 → F2) × (Fin 6 → F2)))
    (hQ : Module.finrank F2 Q ≤ 2) : ¬ PairSpaceCoversC Q (phiOfCoeff s.coeff) := by
  intro hcover
  by_cases hf2 : Module.finrank F2 (LinearMap.range (fstQ Q)) = 2
  · obtain ⟨x, y, hxR, hyR, hx0, hy0, hxy, hall⟩ :=
      exists_two_generators (fstQ Q) hf2
    have hmx0 := maskOfVec_ne_zero hx0
    have hmy0 := maskOfVec_ne_zero hy0
    have hmxy : maskOfVec x ≠ maskOfVec y := by
      intro hm
      apply hxy
      rw [← vecOfMask_maskOfVec x, ← vecOfMask_maskOfVec y, hm]
    obtain ⟨i, hi, hux, huy, huxy⟩ := exists_col_witness s hmx0 hmy0 hmxy
      (maskOfVec_lt64 x) (maskOfVec_lt64 y)
    obtain ⟨q, hqQ, hq0, hqc⟩ := hcover _ (coded_mem_slice s hi)
    have hzR : q.1 ∈ LinearMap.range (fstQ Q) := ⟨⟨q, hqQ⟩, rfl⟩
    have hfinj : Function.Injective (fstQ Q) := injective_of_range_two (fstQ Q) hQ hf2
    rcases hall q.1 hzR with hz | hz | hz | hz
    · apply hq0
      have hsub : (⟨q, hqQ⟩ : Q) = 0 := by
        apply hfinj
        change q.1 = 0
        exact hz
      exact congrArg Subtype.val hsub
    · have hn := vecMul_ne_zero_of_rowCombNZ hux
      apply hn
      rw [vecOfMask_maskOfVec x, ← hz]
      exact hqc.1
    · have hn := vecMul_ne_zero_of_rowCombNZ huy
      apply hn
      rw [vecOfMask_maskOfVec y, ← hz]
      exact hqc.1
    · rw [← maskOfVec_add] at huxy
      have hn := vecMul_ne_zero_of_rowCombNZ huxy
      apply hn
      rw [vecOfMask_maskOfVec (x + y), ← hz]
      exact hqc.1
  · by_cases hg2 : Module.finrank F2 (LinearMap.range (sndQ Q)) = 2
    · obtain ⟨x, y, hxR, hyR, hx0, hy0, hxy, hall⟩ :=
        exists_two_generators (sndQ Q) hg2
      have hmx0 := maskOfVec_ne_zero hx0
      have hmy0 := maskOfVec_ne_zero hy0
      have hmxy : maskOfVec x ≠ maskOfVec y := by
        intro hm
        apply hxy
        rw [← vecOfMask_maskOfVec x, ← vecOfMask_maskOfVec y, hm]
      obtain ⟨i, hi, hux, huy, huxy⟩ := exists_row_witness s hmx0 hmy0 hmxy
        (maskOfVec_lt64 x) (maskOfVec_lt64 y)
      obtain ⟨q, hqQ, hq0, hqc⟩ := hcover _ (coded_mem_slice s hi)
      have hzR : q.2 ∈ LinearMap.range (sndQ Q) := ⟨⟨q, hqQ⟩, rfl⟩
      have hginj : Function.Injective (sndQ Q) := injective_of_range_two (sndQ Q) hQ hg2
      rcases hall q.2 hzR with hz | hz | hz | hz
      · apply hq0
        have hsub : (⟨q, hqQ⟩ : Q) = 0 := by
          apply hginj
          change q.2 = 0
          exact hz
        exact congrArg Subtype.val hsub
      · have hn := mulVec_ne_zero_of_mulVecNZ hux
        apply hn
        rw [vecOfMask_maskOfVec x, ← hz]
        exact hqc.2
      · have hn := mulVec_ne_zero_of_mulVecNZ huy
        apply hn
        rw [vecOfMask_maskOfVec y, ← hz]
        exact hqc.2
      · rw [← maskOfVec_add] at huxy
        have hn := mulVec_ne_zero_of_mulVecNZ huxy
        apply hn
        rw [vecOfMask_maskOfVec (x + y), ← hz]
        exact hqc.2
    · have hf1 : Module.finrank F2 (LinearMap.range (fstQ Q)) ≤ 1 := by
        have hle := rank_range_fst_le Q hQ
        by_contra h
        exact hf2 (Nat.le_antisymm hle (Nat.succ_le_of_lt (not_le.mp h)))
      have hg1 : Module.finrank F2 (LinearMap.range (sndQ Q)) ≤ 1 := by
        have hle := rank_range_snd_le Q hQ
        by_contra h
        exact hg2 (Nat.le_antisymm hle (Nat.succ_le_of_lt (not_le.mp h)))
      obtain ⟨u, hu0, hu⟩ := exists_generator_six_of_le_one (LinearMap.range (fstQ Q)) hf1
      obtain ⟨v, hv0, hv⟩ := exists_generator_six_of_le_one (LinearMap.range (sndQ Q)) hg1
      obtain ⟨i, hi, hui, hvi⟩ := exists_joint_witness s
        (maskOfVec_ne_zero hu0) (maskOfVec_ne_zero hv0) (maskOfVec_lt64 u) (maskOfVec_lt64 v)
      obtain ⟨q, hqQ, hq0, hqc⟩ := hcover _ (coded_mem_slice s hi)
      have hzU : q.1 ∈ LinearMap.range (fstQ Q) := ⟨⟨q, hqQ⟩, rfl⟩
      have hzV : q.2 ∈ LinearMap.range (sndQ Q) := ⟨⟨q, hqQ⟩, rfl⟩
      rcases hu q.1 hzU with hqu | hqu <;>
        rcases hv q.2 hzV with hqv | hqv
      · apply hq0
        exact Prod.ext hqu hqv
      · have hn := mulVec_ne_zero_of_mulVecNZ hvi
        apply hn
        rw [vecOfMask_maskOfVec v, ← hqv]
        exact hqc.2
      · have hn := vecMul_ne_zero_of_rowCombNZ hui
        apply hn
        rw [vecOfMask_maskOfVec u, ← hqu]
        exact hqc.1
      · have hn := vecMul_ne_zero_of_rowCombNZ hui
        apply hn
        rw [vecOfMask_maskOfVec u, ← hqu]
        exact hqc.1

/-- Membership in the three-entry dual span. -/
def InThree (φ : Module.Dual F2 (KNf F2)) : Prop :=
  ∃ c14 c34 c45 : F2, ∀ A : KNf F2,
    φ A = c14 * A.1 1 4 + c34 * A.1 3 4 + c45 * A.1 4 5

/-- Encode three `F₂` coefficients as a numeral from zero through seven. -/
def codeOf (a b c : F2) : Nat :=
  (if a = 1 then 1 else 0) + (if b = 1 then 2 else 0) + (if c = 1 then 4 else 0)

lemma phiOfCoeff_zero : phiOfCoeff 0 = 0 := by
  apply LinearMap.ext
  intro A
  simp only [phiOfCoeff_apply, Nat.zero_testBit, boolF2, Bool.false_eq_true,
    ite_false, zero_mul, add_zero, LinearMap.zero_apply]

lemma boolF2_testBit_codeOf0 (a b c : F2) :
    boolF2 ((codeOf a b c).testBit 0) = a := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;>
      rcases f2_eq_zero_or_one c with rfl | rfl <;>
        norm_num [codeOf, boolF2, Nat.testBit]

lemma boolF2_testBit_codeOf1 (a b c : F2) :
    boolF2 ((codeOf a b c).testBit 1) = b := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;>
      rcases f2_eq_zero_or_one c with rfl | rfl <;>
        norm_num [codeOf, boolF2, Nat.testBit]

lemma boolF2_testBit_codeOf2 (a b c : F2) :
    boolF2 ((codeOf a b c).testBit 2) = c := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;>
      rcases f2_eq_zero_or_one c with rfl | rfl <;>
        norm_num [codeOf, boolF2, Nat.testBit]

lemma eq_phiOfCoeff_of_coeffs (φ : Module.Dual F2 (KNf F2)) (a b c : F2)
    (hval : ∀ A : KNf F2,
      φ A = a * A.1 1 4 + b * A.1 3 4 + c * A.1 4 5) :
    φ = phiOfCoeff (codeOf a b c) := by
  apply LinearMap.ext
  intro A
  rw [hval A, phiOfCoeff_apply, boolF2_testBit_codeOf0 a b c,
    boolF2_testBit_codeOf1 a b c, boolF2_testBit_codeOf2 a b c]

lemma eq_phiOfCoeff_codeOf (φ : Module.Dual F2 (KNf F2)) (hφ : InThree φ) :
    ∃ k : Nat, k < 8 ∧ φ = phiOfCoeff k := by
  rcases hφ with ⟨a, b, c, hval⟩
  refine ⟨codeOf a b c, ?_, eq_phiOfCoeff_of_coeffs φ a b c hval⟩
  unfold codeOf
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;>
      rcases f2_eq_zero_or_one c with rfl | rfl <;> norm_num

/-- A complete family of seven certificates proves `TripleFree` for every
nonzero functional in the three-entry span. -/
theorem no_pairSpaceCover_of_inThree (S : Nat → SliceCert)
    (hS : ∀ k : Nat, k ≠ 0 → k < 8 → (S k).coeff = k)
    (φ : Module.Dual F2 (KNf F2)) (hφ : InThree φ) (hφ0 : φ ≠ 0)
    (Q : Submodule F2 ((Fin 6 → F2) × (Fin 6 → F2)))
    (hQ : Module.finrank F2 Q ≤ 2) : ¬ PairSpaceCoversC Q φ := by
  obtain ⟨k, hklt, heq⟩ := eq_phiOfCoeff_codeOf φ hφ
  by_cases hk0 : k = 0
  · exfalso
    apply hφ0
    rw [heq, hk0, phiOfCoeff_zero]
  · have hn := no_pairSpaceCover_of_slice (S k) Q hQ
    rw [hS k hk0 hklt, ← heq] at hn
    exact hn

end S2PairCover
end N11
end ZpdAffineRank
