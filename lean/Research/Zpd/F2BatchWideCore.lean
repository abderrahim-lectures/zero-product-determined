import Research.Zpd.F2BatchSemantics

/-!
# Wide packed slices for bitsliced certificates

This version computes each of the 24 unit-table reconstructions once per
matrix triple.  Sixteen coordinate blocks are then extracted by shifts.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.Squarefree4

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FZPDM2.F2NegCert

/-- A finite XOR all of whose entries are false is false. -/
lemma xorFin_eq_false : ∀ (n : Nat) (f : Fin n → Bool),
    (∀ j, f j = false) → xorFin n f = false := by
  intro n
  induction n with
  | zero =>
      intro f hf
      rw [xorFin]
  | succ n ih =>
      intro f hf
      rw [xorFin, ih (fun q => f q.castSucc) (fun q => hf q.castSucc),
        hf (Fin.last n), Bool.xor_false]

/-- A finite XOR with at most one non-false entry equals that entry. -/
lemma xorFin_eq_single : ∀ (n : Nat) (f : Fin n → Bool) (k : Fin n),
    (∀ q, q ≠ k → f q = false) → xorFin n f = f k := by
  intro n
  induction n with
  | zero =>
      intro f k hk
      exact Fin.elim0 k
  | succ n ih =>
      intro f k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · intro hk
        rw [xorFin, xorFin_eq_false n (fun q => f q.castSucc), Bool.false_xor]
        intro q
        exact hk q.castSucc (Fin.castSucc_ne_last q)
      · intro hk
        rw [xorFin, hk (Fin.last n) (Fin.castSucc_ne_last j).symm, Bool.xor_false]
        apply ih
        intro q hq
        exact hk q.castSucc (fun heq => hq (Fin.castSucc_injective n heq))

/-- Bits at or above a power-of-two bound vanish. -/
lemma testBit_high {c N j : Nat} (hc : c < 2 ^ N) (hj : N ≤ j) :
    c.testBit j = false := by
  have hp : 2 ^ N ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  have hcj : c < 2 ^ j := lt_of_lt_of_le hc hp
  exact Nat.testBit_lt_two_pow hcj

/-- The low `N` bits are all set. -/
def laneMask : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.bit true (laneMask n)

/-- Bit specification of the low-`N` mask. -/
lemma testBit_laneMask : ∀ (N i : Nat), (laneMask N).testBit i = decide (i < N) := by
  intro N
  induction N with
  | zero =>
      intro i
      simp only [laneMask, Nat.zero_testBit, Nat.not_lt_zero, decide_false]
  | succ n ih =>
      intro i
      cases i with
      | zero =>
          simp only [laneMask, Nat.testBit_bit_zero, Nat.zero_lt_succ, decide_true]
      | succ i =>
          rw [laneMask, Nat.testBit_bit_succ, ih] <;> simp only [Nat.succ_lt_succ_iff]

/-- Spread one 16-bit slice into sixteen disjoint lane blocks. -/
def spreadWord (N c s : Nat) : Nat :=
  xorNatFin 16 (fun k => if s.testBit k.val then c <<< (k.val * N) else 0)

/-- Read one lane from one coordinate block of a spread slice. -/
lemma testBit_spreadWord {N c s i : Nat} (hc : c < 2 ^ N) (hi : i < N) (k : Fin 16) :
    (spreadWord N c s).testBit (k.val * N + i) =
      if s.testBit k.val then c.testBit i else false := by
  rw [spreadWord, testBit_xorNatFin]
  calc
    xorFin 16 (fun q => Nat.testBit
        (if s.testBit q.val then c <<< (q.val * N) else 0) (k.val * N + i)) =
        Nat.testBit (if s.testBit k.val then c <<< (k.val * N) else 0)
          (k.val * N + i) := by
      apply xorFin_eq_single
      intro q hq
      cases hs : s.testBit q.val with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
      | true =>
          simp only [ite_true, Nat.testBit_shiftLeft]
          by_cases hlt : k.val < q.val
          · have hsmall : k.val * N + i < (k.val + 1) * N := by
              rw [Nat.add_mul, Nat.one_mul]
              exact Nat.add_lt_add_left hi _
            have hle : (k.val + 1) * N ≤ q.val * N :=
              Nat.mul_le_mul_right N (Nat.succ_le_of_lt hlt)
            have hge : ¬ k.val * N + i ≥ q.val * N :=
              Nat.not_le_of_gt (lt_of_lt_of_le hsmall hle)
            rw [decide_eq_false hge, Bool.false_and]
          · have hqk : q.val < k.val :=
              Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (fun hval => hq (Fin.ext hval))
            have hmul : (k.val - q.val) * N = k.val * N - q.val * N := by
              calc
                (k.val - q.val) * N = N * (k.val - q.val) := Nat.mul_comm _ _
                _ = N * k.val - N * q.val := Nat.mul_sub_left_distrib _ _ _
                _ = k.val * N - q.val * N := by
                  rw [Nat.mul_comm N k.val, Nat.mul_comm N q.val]
            have hqle : q.val * N ≤ k.val * N :=
              Nat.mul_le_mul_right N (Nat.le_of_lt hqk)
            have hsub : k.val * N + i - q.val * N = (k.val - q.val) * N + i := by
              rw [Nat.sub_add_comm hqle, ← hmul]
            have hN0 : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
            have hN : N ≤ (k.val - q.val) * N :=
              Nat.le_mul_of_pos_left N (Nat.sub_pos_of_lt hqk)
            have hindex : N ≤ k.val * N + i - q.val * N := by
              rw [hsub]
              exact Nat.le_add_right_of_le hN
            have hfalse : c.testBit (k.val * N + i - q.val * N) = false :=
              testBit_high hc hindex
            rw [hfalse, Bool.and_false]
    _ = if s.testBit k.val then c.testBit i else false := by
      cases hs : s.testBit k.val with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
      | true =>
          have hge : k.val * N + i ≥ k.val * N := Nat.le_add_right _ _
          have hsub : k.val * N + i - k.val * N = i := Nat.add_sub_cancel_left _ _
          simp only [ite_true, Nat.testBit_shiftLeft, hge, decide_true, hsub, Bool.true_and]

/-- Compute one 16-bit word slice directly, without a 64-entry reconstruction. -/
def directPack (j : Fin 24) (a b d : Fin 16) : Nat :=
  packColumns (fun s => codeOfMatF2 (wordBits4 j
    (Z4 a.val b.val d.val (codeUnit s))))

/-- The direct packed slice has exactly the canonical word-evaluation bits. -/
lemma directPack_spec (j : Fin 24) (a b d : Fin 16) (r s : Fin 4) :
    (directPack j a b d).testBit (4 * s.val + r.val) =
      wordBits4 j (Z4 a.val b.val d.val (codeUnit s)) (row4 r) (col4 r) := by
  rw [directPack, testBit_packColumns]
  exact codeOfMatNatF2_bit _ r

/-- Pack all 24 word slices into sixteen disjoint wide coordinate blocks. -/
def packWordsWide (N : Nat) : (n : Nat) → (Fin n → Nat) → (Fin n → Fin 24) →
    Fin 16 → Fin 16 → Fin 16 → Nat
  | 0, _, _, _, _, _ => 0
  | n + 1, c, w, a, b, d =>
      packWordsWide N n (fun i => c i.castSucc) (fun i => w i.castSucc) a b d ^^^
        spreadWord N (c (Fin.last n)) (directPack (w (Fin.last n)) a b d)

/-- Bitwise specification of wide word packing. -/
lemma testBit_packWordsWide {N : Nat} : ∀ (n : Nat) (c : Fin n → Nat)
    (hc : ∀ j, c j < 2 ^ N) (w : Fin n → Fin 24) (a b d : Fin 16)
    (k : Fin 16) (i : Nat) (hi : i < N),
    (packWordsWide N n c w a b d).testBit (k.val * N + i) =
      xorFin n (fun j => (c j).testBit i &&
        (directPack (w j) a b d).testBit k.val) := by
  intro n
  induction n with
  | zero =>
      intro c hc w a b d k i hi
      rw [packWordsWide, xorFin, Nat.zero_testBit]
  | succ n ih =>
      intro c hc w a b d k i hi
      rw [packWordsWide, Nat.testBit_xor,
        ih (fun j => c j.castSucc) (fun j => hc j.castSucc) (fun j => w j.castSucc) a b d k i hi,
        testBit_spreadWord (hc (Fin.last n)) hi k, xorFin]
      cases hs : (directPack (w (Fin.last n)) a b d).testBit k.val <;>
        simp only [hs, Bool.false_eq_true, ↓reduceIte, ite_true,
          Bool.true_and, Bool.false_and, Bool.xor_false, Bool.and_true, Bool.and_false] <;> rfl

/-- All word slices for every lane, reconstructed only once per word. -/
def codedPackWide (N : Nat) (c : Fin 24 → Nat) (a b d : Fin 16) : Nat :=
  packWordsWide N 24 c id a b d

/-- Extracting a wide lane gives the canonical matrix entry. -/
lemma codedPackWide_spec {N : Nat} (c : Fin 24 → Nat) (hc : ∀ j, c j < 2 ^ N)
    (a b d : Fin 16) (r s : Fin 4) (i : Nat) (hi : i < N) :
    (codedPackWide N c a b d).testBit ((4 * r.val + s.val) * N + i) =
      codedM4 (laneCoeff c i) a.val b.val d.val s r := by
  calc
    (codedPackWide N c a b d).testBit ((4 * r.val + s.val) * N + i) =
        Nat.testBit (codedPackT (laneCoeff c i) a b d) (4 * r.val + s.val) := by
      rw [codedPackWide, codedPackT,
        testBit_packWordsWide 24 c hc id a b d ⟨(4 * r.val + s.val), by
          have hr := r.isLt
          have hs := s.isLt
          omega <;> rfl⟩ i hi, packWordsT_spec]
      simp only [id_eq, directPack_spec, laneCoeff]
    _ = codedM4 (laneCoeff c i) a.val b.val d.val s r :=
      codedPackT_spec _ _ _ _ _ _

/-- Extract one low-`N` coordinate block from a wide slice. -/
def wideEntry (N packed mask k : Nat) : Nat := (packed >>> (k * N)) &&& mask

/-- Read a lane from an extracted coordinate block. -/
lemma testBit_wideEntry {N packed i : Nat} (hi : i < N) (k : Nat) :
    (wideEntry N packed (laneMask N) k).testBit i = packed.testBit (k * N + i) := by
  rw [wideEntry, Nat.testBit_and, Nat.testBit_shiftRight, testBit_laneMask,
    decide_eq_true hi, Bool.and_true]

/-- Parallel row-factor check using one wide packed slice per triple. -/
def batchFactorCheckWideAt (N : Nat) (a : Fin 16) (c : Fin 24 → Nat)
    (phi : Fin 256 → Nat) : Bool :=
  allFin 16 fun b => allFin 16 fun d =>
    let packed := codedPackWide N c a b d
    let mask := laneMask N
    let M : Fin 4 → Fin 4 → Nat := fun s r => wideEntry N packed mask (4 * r.val + s.val)
    let ell : Fin 4 → Nat := fun r => rawFormBatch phi ![a.val, b.val, d.val, codeUnit r]
    let u := solveBatched mask M ell
    allFin 4 fun r => decide (rowCombBatched u M r = ell r)

/-- All sixteen first-slot blocks of the wide parallel check. -/
def batchFactorCheckWide (N : Nat) (c : Fin 24 → Nat) (phi : Fin 256 → Nat) : Bool :=
  allFin 16 (fun a => batchFactorCheckWideAt N a c phi)

/-- A successful wide check gives an ordinary row relation in every valid lane. -/
lemma batchFactorCheckWideAt_spec {N : Nat} {c : Fin 24 → Nat}
    (hc : ∀ j, c j < 2 ^ N) {phi : Fin 256 → Nat}
    (h : batchFactorCheckWideAt N a c phi = true) (b d : Fin 16) (r : Fin 4)
    (i : Nat) (hi : i < N) :
    rowCombB
      (fun s => Nat.testBit (solveBatched (laneMask N)
        (fun s r => wideEntry N (codedPackWide N c a b d) (laneMask N) (4 * r.val + s.val))
        (fun r => rawFormBatch phi ![a.val, b.val, d.val, codeUnit r]) s) i)
      (codedM4 (laneCoeff c i) a.val b.val d.val) r =
    ellBits (suppOfMask (fun q => Nat.testBit (phi q) i)) a.val b.val d.val r := by
  have heq : rowCombBatched
      (solveBatched (laneMask N)
        (fun s r => wideEntry N (codedPackWide N c a b d) (laneMask N) (4 * r.val + s.val))
        (fun r => rawFormBatch phi ![a.val, b.val, d.val, codeUnit r]))
      (fun s r => wideEntry N (codedPackWide N c a b d) (laneMask N) (4 * r.val + s.val)) r =
      rawFormBatch phi ![a.val, b.val, d.val, codeUnit r] :=
    of_decide_eq_true (allFin_spec (allFin_spec (allFin_spec h b) d) r)
  have hiBit := congrArg (fun x : Nat => Nat.testBit x i) heq
  rw [testBit_rowCombBatched, rawFormBatch_spec] at hiBit
  rw [rowCombB, ellBits]
  rw [← hiBit]
  apply congrArg (xorFin 4)
  funext s
  rw [testBit_wideEntry hi, codedPackWide_spec c hc a b d r s i hi]

end Zpd.FZPDM2.F2NegCert
