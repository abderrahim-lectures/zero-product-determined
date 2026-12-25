import Research.Zpd.FzpdM2Deg3

/-!
# Bit certificates for degree-three `f`-zpd positivity over characteristic two
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

namespace Zpd.FZPDM2.PaperBits

open Zpd Zpd.FzpdM2 Zpd.FZPDM2

variable {F : Type*} [Field F]

/-! ## Boolean matrices and their interpretation over a characteristic-two field -/

/-- A `2 × 2` Boolean matrix. -/
abbrev BitMat := Fin 2 → Fin 2 → Bool

/-- The field element `0` or `1` of a Boolean value. -/
def bitF (b : Bool) : F := if b then (1 : F) else 0

lemma bitF_mul (b c : Bool) :
    bitF (F := F) b * bitF (F := F) c = bitF (F := F) (b && c) := by
  cases b <;> cases c <;> simp [bitF]

lemma one_add_one_char2 [CharP F 2] : (1 : F) + 1 = 0 := by
  have h2 : (2 : F) = 0 := by simpa using (CharP.cast_eq_zero F 2)
  simpa [one_add_one_eq_two] using h2

lemma bitF_add [CharP F 2] (b c : Bool) :
    bitF (F := F) b + bitF (F := F) c = bitF (F := F) (Bool.xor b c) := by
  cases b <;> cases c
  · simp [bitF]
  · simp [bitF]
  · simp [bitF]
  · simp only [bitF, Bool.xor_false, ite_true]
    exact one_add_one_char2 (F := F)

/-- Interpret a Boolean matrix over `F`. -/
def matBits (b : BitMat) : Zpd.M2 F := fun i j => bitF (b i j)

/-- Entrywise XOR (addition in characteristic two). -/
def addBits (a b : BitMat) : BitMat := fun i j => Bool.xor (a i j) (b i j)

/-- Multiplication by a Boolean scalar. -/
def maskBits (c : Bool) (a : BitMat) : BitMat := fun i j => c && a i j

/-- Boolean matrix multiplication (products of `0/1` entries, sums mod `2`). -/
def mulBits (a b : BitMat) : BitMat := fun i j =>
  Bool.xor (a i 0 && b 0 j) (a i 1 && b 1 j)

lemma matBits_add [CharP F 2] (a b : BitMat) :
    matBits (F := F) (addBits a b) = matBits a + matBits b := by
  ext i j
  simp only [matBits, addBits, Matrix.add_apply, bitF_add]

lemma matBits_mask (c : Bool) (a : BitMat) :
    matBits (F := F) (maskBits c a) = bitF (F := F) c • matBits a := by
  ext i j
  simp only [matBits, maskBits, Matrix.smul_apply, smul_eq_mul, bitF_mul]

lemma matBits_mul [CharP F 2] (a b : BitMat) :
    matBits (F := F) (mulBits a b) = matBits a * matBits b := by
  ext i j
  simp only [matBits, mulBits, Matrix.mul_apply, Fin.sum_univ_two, bitF_add, bitF_mul]

/-- The six lexicographic words in Boolean form. -/
def word0 (x : Fin 3 → BitMat) : BitMat := mulBits (mulBits (x 0) (x 1)) (x 2)
def word1 (x : Fin 3 → BitMat) : BitMat := mulBits (mulBits (x 0) (x 2)) (x 1)
def word2 (x : Fin 3 → BitMat) : BitMat := mulBits (mulBits (x 1) (x 0)) (x 2)
def word3 (x : Fin 3 → BitMat) : BitMat := mulBits (mulBits (x 1) (x 2)) (x 0)
def word4 (x : Fin 3 → BitMat) : BitMat := mulBits (mulBits (x 2) (x 0)) (x 1)
def word5 (x : Fin 3 → BitMat) : BitMat := mulBits (mulBits (x 2) (x 1)) (x 0)

lemma matBits_word0 [CharP F 2] (x : Fin 3 → BitMat) :
    matBits (F := F) (word0 x) = matBits (x 0) * matBits (x 1) * matBits (x 2) := by
  simp only [word0, matBits_mul]

lemma matBits_word1 [CharP F 2] (x : Fin 3 → BitMat) :
    matBits (F := F) (word1 x) = matBits (x 0) * matBits (x 2) * matBits (x 1) := by
  simp only [word1, matBits_mul]

lemma matBits_word2 [CharP F 2] (x : Fin 3 → BitMat) :
    matBits (F := F) (word2 x) = matBits (x 1) * matBits (x 0) * matBits (x 2) := by
  simp only [word2, matBits_mul]

lemma matBits_word3 [CharP F 2] (x : Fin 3 → BitMat) :
    matBits (F := F) (word3 x) = matBits (x 1) * matBits (x 2) * matBits (x 0) := by
  simp only [word3, matBits_mul]

lemma matBits_word4 [CharP F 2] (x : Fin 3 → BitMat) :
    matBits (F := F) (word4 x) = matBits (x 2) * matBits (x 0) * matBits (x 1) := by
  simp only [word4, matBits_mul]

lemma matBits_word5 [CharP F 2] (x : Fin 3 → BitMat) :
    matBits (F := F) (word5 x) = matBits (x 2) * matBits (x 1) * matBits (x 0) := by
  simp only [word5, matBits_mul]

/-- A coefficient vector over `F` with `0/1` entries. -/
noncomputable def coeffOfBits (c : Fin 6 → Bool) : Zpd.FzpdM2.P3c F :=
  fun i => bitF (F := F) (c i)

/-- Boolean evaluation of a ternary form with `0/1` coefficients. -/
def evalBit3 (c : Fin 6 → Bool) (x : Fin 3 → BitMat) : BitMat :=
  addBits (addBits (addBits (addBits (addBits
    (maskBits (c 0) (word0 x)) (maskBits (c 1) (word1 x)))
    (maskBits (c 4) (word4 x))) (maskBits (c 5) (word5 x)))
    (maskBits (c 3) (word3 x))) (maskBits (c 2) (word2 x))

@[simp] lemma lp0 : lexPos3 0 = 0 := rfl
@[simp] lemma lp1 : lexPos3 1 = 1 := rfl
@[simp] lemma lp2 : lexPos3 2 = 4 := rfl
@[simp] lemma lp3 : lexPos3 3 = 5 := rfl
@[simp] lemma lp4 : lexPos3 4 = 3 := rfl
@[simp] lemma lp5 : lexPos3 5 = 2 := rfl

/-- The Boolean evaluation agrees with the field evaluation of a `0/1` form. -/
lemma eval3_coeffOfBits [CharP F 2] (c : Fin 6 → Bool) (x : Fin 3 → BitMat) :
    Zpd.FzpdM2.eval3 (coeffOfBits (F := F) c) (fun k => matBits (x k)) =
      matBits (F := F) (evalBit3 c x) := by
  rw [Zpd.FzpdM2.eval3_eq_sum]
  simp only [Fin.sum_univ_six, evalBit3, coeffOfBits, matBits_add, matBits_mask,
    matBits_word0, matBits_word1, matBits_word2, matBits_word3, matBits_word4,
    matBits_word5, lp0, lp1, lp2, lp3, lp4, lp5,
    Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five,
    Zpd.wordEval, Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1,
    Zpd.pv2_2, Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
    Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2]

/-- The zero Boolean matrix. -/
def zeroBit : BitMat := fun _ _ => false

lemma matBits_zeroBit : matBits (F := F) zeroBit = 0 := by
  ext i j; simp [matBits, zeroBit, bitF]


/-! ## Coordinate functionals and Boolean pairing -/

/-- The `k`-th bit of a natural number, with `k ≤ 5`. -/
def bitAt (v k : Nat) : Bool := (v / 2 ^ k) % 2 == 1

/-- Coerce a Boolean to `Fin 2`. -/
def fin2OfBool (b : Bool) : Fin 2 := if b then 1 else 0

/-- Decode the six bits of a coordinate `q : Fin 64` into three matrix entries:
slot `0` uses bits `0,1`, slot `1` uses bits `2,3`, slot `2` uses bits `4,5`. -/
def slotCoord (q : Fin 64) (s : Fin 3) : Fin 2 × Fin 2 :=
  match s with
  | ⟨0, _⟩ => (fin2OfBool (bitAt q.val 0), fin2OfBool (bitAt q.val 1))
  | ⟨1, _⟩ => (fin2OfBool (bitAt q.val 2), fin2OfBool (bitAt q.val 3))
  | _ => (fin2OfBool (bitAt q.val 4), fin2OfBool (bitAt q.val 5))

/-- The `q`-th coordinate trilinear functional on `M₂(F)³`. -/
noncomputable def coordForm3 (q : Fin 64) : Zpd.FzpdM2.WGen F 3 :=
  MultilinearMap.mk'
    (fun x : Fin 3 → Zpd.M2 F =>
      x 0 (slotCoord q 0).1 (slotCoord q 0).2 *
        x 1 (slotCoord q 1).1 (slotCoord q 1).2 *
        x 2 (slotCoord q 2).1 (slotCoord q 2).2)
    (fun x i a b => by
      fin_cases i <;>
        simp [Function.update, Matrix.add_apply, add_mul, mul_add])
    (fun x i c a => by
      fin_cases i <;>
        simp [Function.update, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      all_goals ring)

/-- The Boolean value of the `q`-th tensor coordinate of a bit matrix triple. -/
def coordBit3 (q : Fin 64) (x : Fin 3 → BitMat) : Bool :=
  x 0 (slotCoord q 0).1 (slotCoord q 0).2 &&
    x 1 (slotCoord q 1).1 (slotCoord q 1).2 &&
    x 2 (slotCoord q 2).1 (slotCoord q 2).2

lemma coordForm3_apply_matBits (q : Fin 64) (x : Fin 3 → BitMat) :
    coordForm3 (F := F) q (fun k => matBits (x k)) =
      bitF (F := F) (coordBit3 q x) := by
  simp only [coordForm3, MultilinearMap.mk'_apply, coordBit3, matBits, bitF_mul]

/-- The multilinear functional attached to a `0/1` coefficient vector on
`A^{⊗3}`. -/
noncomputable def mkFormBits (D : Fin 64 → Bool) : Zpd.FzpdM2.WGen F 3 :=
  ∑ q : Fin 64, bitF (F := F) (D q) • coordForm3 (F := F) q

/-- Evaluation of a multilinear functional at a tuple of `0/1` matrices. -/
lemma mkFormBits_apply (D : Fin 64 → Bool) (x : Fin 3 → BitMat) :
    mkFormBits (F := F) D (fun k => matBits (x k)) =
      ∑ q : Fin 64, bitF (F := F) (D q) * bitF (F := F) (coordBit3 q x) := by
  rw [mkFormBits]
  have h : ∀ q : Fin 64,
      (bitF (F := F) (D q) • coordForm3 (F := F) q) (fun k => matBits (x k)) =
        bitF (F := F) (D q) * bitF (F := F) (coordBit3 q x) := by
    intro q
    rw [smul_apply, coordForm3_apply_matBits, smul_eq_mul]
  rw [show (∑ q : Fin 64, bitF (F := F) (D q) • coordForm3 (F := F) q)
      (fun k => matBits (x k)) =
      ∑ q : Fin 64, (bitF (F := F) (D q) • coordForm3 (F := F) q)
        (fun k => matBits (x k)) from by
    exact map_sum (Zpd.FZPDM2.evalAt (F := F) (m := 3) (fun k => matBits (x k)))
      (fun q => bitF (F := F) (D q) • coordForm3 (F := F) q) Finset.univ]
  exact Finset.sum_congr rfl (fun q _ => h q)

/-! ## Bitwise XOR of a finite family of Booleans -/

/-- XOR of a family of Booleans indexed by `Fin n`, defined recursively on `n`. -/
def xorFin (n : ℕ) (f : Fin n → Bool) : Bool :=
  match n with
  | 0 => false
  | n + 1 => Bool.xor (xorFin n (fun i => f i.castSucc)) (f (Fin.last n))

lemma bitF_xorFin [CharP F 2] (n : ℕ) (f : Fin n → Bool) :
    bitF (F := F) (xorFin n f) = ∑ i : Fin n, bitF (F := F) (f i) := by
  induction n with
  | zero => simp [xorFin, bitF]
  | succ n ih =>
      rw [xorFin, ← bitF_add, ih, Fin.sum_univ_castSucc]


/-- Boolean pairing of a functional coefficient vector with a zero tensor. -/
def bitPair (D : Fin 64 → Bool) (x : Fin 3 → BitMat) : Bool :=
  xorFin 64 (fun q => D q && coordBit3 q x)

lemma mkFormBits_apply_bitPair [CharP F 2] (D : Fin 64 → Bool)
    (x : Fin 3 → BitMat) :
    mkFormBits (F := F) D (fun k => matBits (x k)) =
      bitF (F := F) (bitPair D x) := by
  rw [mkFormBits_apply]
  have h : ∀ q : Fin 64,
      bitF (F := F) (D q) * bitF (F := F) (coordBit3 q x) =
        bitF (F := F) (D q && coordBit3 q x) := by
    intro q; rw [bitF_mul]
  rw [Finset.sum_congr rfl (fun q _ => h q)]
  rw [← bitF_xorFin]
  rfl

/-- Boolean equality of two indices. -/
def eqBit {ι : Type*} [DecidableEq ι] (i j : ι) : Bool :=
  if i = j then true else false

lemma bitF_eqBit {ι : Type*} [DecidableEq ι] (i j : ι) :
    bitF (F := F) (eqBit i j) = if i = j then (1 : F) else 0 := by
  by_cases h : i = j
  · simp [eqBit, h, bitF]
  · simp [eqBit, h, bitF]

/-- Evaluation of a functional on a linear functional of `WGen`. -/
noncomputable def evalDual (Φ : Zpd.FzpdM2.WGen F 3) :
    Module.Dual F (Module.Dual F (Zpd.FzpdM2.WGen F 3)) where
  toFun ψ := ψ Φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalDual_apply (Φ : Zpd.FzpdM2.WGen F 3)
    (ψ : Module.Dual F (Zpd.FzpdM2.WGen F 3)) :
    evalDual (F := F) Φ ψ = ψ Φ := rfl

/-- If the Boolean pairing matrix is the identity, the evaluation
functionals at the corresponding zeros are linearly independent. -/
lemma linearIndependent_evAt_of_bitPair [CharP F 2] {N : ℕ}
    (Z : Fin N → Fin 3 → BitMat) (D : Fin N → Fin 64 → Bool)
    (hpair : ∀ i j : Fin N, bitPair (D j) (Z i) = eqBit i j) :
    LinearIndependent F (fun i : Fin N =>
      Zpd.FZPDM2.evalAt (F := F) (fun k => matBits (Z i k))) := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  let Φj : Zpd.FzpdM2.WGen F 3 := mkFormBits (F := F) (D j)
  let v : Fin N → Module.Dual F (Zpd.FzpdM2.WGen F 3) :=
    fun i => Zpd.FZPDM2.evalAt (F := F) (fun k => matBits (Z i k))
  have h0 : evalDual (F := F) Φj (∑ i ∈ s, g i • v i) = 0 := by
    have h := congrArg (evalDual (F := F) Φj) hg
    simpa using h
  have hsum : ∑ i ∈ s, g i * bitF (F := F) (bitPair (D j) (Z i)) = 0 := by
    rw [← h0]
    have hlin : evalDual (F := F) Φj (∑ i ∈ s, g i • v i) =
        ∑ i ∈ s, g i * (Φj (fun k => matBits (Z i k))) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      rfl
    rw [hlin]
    apply Finset.sum_congr rfl
    intro i _
    rw [mkFormBits_apply_bitPair]
  have hrewrite : ∑ i ∈ s, g i * bitF (F := F) (bitPair (D j) (Z i)) =
      ∑ i ∈ s, g i * (if i = j then (1 : F) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hpair i j, bitF_eqBit]
  rw [hrewrite] at hsum
  have hcollapse : ∑ i ∈ s, g i * (if i = j then (1 : F) else 0) = g j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b hb hbj
      simp [hbj]
    · intro hnot
      exact absurd hj hnot
  rw [hcollapse] at hsum
  exact hsum

/-- A positive bit certificate proves `f`-zpd over every characteristic-two
field, provided the number of zeros equals `4³ - r_f`. -/
theorem isFZPD3_of_bitCertificate [CharP F 2] {N : ℕ}
    (c : Fin 6 → Bool) (Z : Fin N → Fin 3 → BitMat)
    (D : Fin N → Fin 64 → Bool)
    (hzero : ∀ i : Fin N, evalBit3 c (Z i) = zeroBit)
    (hpair : ∀ i j : Fin N, bitPair (D j) (Z i) = eqBit i j)
    (hN : Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3
        (Zpd.FzpdM2.coeffP3 (coeffOfBits (F := F) c))) + N = 64) :
    Zpd.FzpdM2.IsFZPD3 (coeffOfBits (F := F) c) := by
  let α : Zpd.FzpdM2.P3c F := coeffOfBits (F := F) c
  let f : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Zpd.M2 F) (Zpd.M2 F) :=
    Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)
  have hzero3 : ∀ i : Fin N,
      f (fun k => matBits (Z i k)) = 0 := by
    intro i
    rw [Zpd.FZPDM2.toML3_apply]
    have hz := eval3_coeffOfBits (F := F) c (Z i)
    rw [hzero i] at hz
    rw [matBits_zeroBit] at hz
    exact hz
  have hv_mem : ∀ i : Fin N,
      Zpd.FZPDM2.evalAt (F := F) (fun k => matBits (Z i k)) ∈
        Zpd.FZPDM2.Ef f := by
    intro i
    exact Zpd.FZPDM2.mem_Ef_of_zero f (hzero3 i)
  have hli := linearIndependent_evAt_of_bitPair (F := F) Z D hpair
  have hfin_ge : N ≤ Module.finrank F (Zpd.FZPDM2.Ef f) := by
    have hspan_le : Submodule.span F (Set.range fun i : Fin N =>
        Zpd.FZPDM2.evalAt (F := F) (fun k => matBits (Z i k))) ≤
        Zpd.FZPDM2.Ef f := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hv_mem i
    have hmono := Submodule.finrank_mono hspan_le
    rw [finrank_span_eq_card hli] at hmono
    simpa using hmono
  have hfin_le : Module.finrank F (Zpd.FZPDM2.Ef f) ≤ N := by
    have hsum := Zpd.FZPDM2.finrank_Ef_add_ZFunc f
    have hm := Zpd.FZPDM2.finrank_multilinearMap_M2 (F := F) 3
    have hmono : Module.finrank F (Zpd.FZPDM2.Uf f) ≤
        Module.finrank F (Zpd.FZPDM2.ZFunc f) :=
      Submodule.finrank_mono (Zpd.FZPDM2.Uf_le_ZFunc f)
    have hrf := Zpd.FZPDM2.finrank_Uf_eq_rf f
    have h64 : Module.finrank F (Zpd.FZPDM2.Ef f) + Zpd.FZPDM2.rf f ≤ 64 := by
      have h := Nat.add_le_add_left hmono (Module.finrank F (Zpd.FZPDM2.Ef f))
      rw [hrf] at h
      have hpow : (4 : ℕ) ^ 3 = 64 := by norm_num
      rw [hpow] at hsum
      exact le_trans h (le_of_eq hsum)
    have hrfN : N + Zpd.FZPDM2.rf f = 64 := by
      rw [Nat.add_comm]; simpa [f, α] using hN
    have h64' : Module.finrank F (Zpd.FZPDM2.Ef f) + Zpd.FZPDM2.rf f ≤
        N + Zpd.FZPDM2.rf f := by
      rw [← hrfN] at h64
      exact h64
    exact Nat.le_of_add_le_add_right h64'
  have hrfNout : N + Zpd.FZPDM2.rf f = 64 := by
    rw [Nat.add_comm]; simpa [f, α] using hN
  have hfin_eq : Module.finrank F (Zpd.FZPDM2.Ef f) = N :=
    le_antisymm hfin_le hfin_ge
  have hcrit : Zpd.IsFZPD 3 f ↔
      Module.finrank F (Zpd.FZPDM2.Ef f) = 4 ^ 3 - Zpd.FZPDM2.rf f :=
    Zpd.FZPDM2.isFZPD_iff_finrank_Ef_eq f
  have hNsub : N = 4 ^ 3 - Zpd.FZPDM2.rf f := by
    rw [show (4 : ℕ) ^ 3 = 64 by norm_num]
    exact Nat.eq_sub_of_add_eq hrfNout
  change Zpd.IsFZPD 3 f
  exact hcrit.mpr (by rw [hfin_eq, hNsub])

end Zpd.FZPDM2.PaperBits
