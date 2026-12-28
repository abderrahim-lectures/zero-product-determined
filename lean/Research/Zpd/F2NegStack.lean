import Research.Zpd.F2NegCert

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.Squarefree4

set_option maxHeartbeats 800000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FZPDM2.F2NegCert

/-- Append one four-bit matrix code below an already packed natural. -/
def appendCode (m : Fin 16) (tail : Nat) : Nat :=
  Nat.bit (bitAt m.val 0) (Nat.bit (bitAt m.val 1)
    (Nat.bit (bitAt m.val 2) (Nat.bit (bitAt m.val 3) tail)))

/-- Pack four four-bit matrix-unit columns in one natural. -/
def packColumns (m : Fin 4 → Fin 16) : Nat :=
  appendCode (m 0) (appendCode (m 1) (appendCode (m 2) (appendCode (m 3) 0)))

lemma testBit_packColumns (m : Fin 4 → Fin 16) (r s : Fin 4) :
    Nat.testBit (packColumns m) (4 * s.val + r.val) = bitAt (m s).val r.val := by
  fin_cases r <;> fin_cases s <;>
    simp [packColumns, appendCode, Nat.testBit_bit_zero, Nat.testBit_bit_succ] <;>
    first | rfl | assumption

/-- Matrix units as finite codes. -/
def codeUnitFin : Fin 4 → Fin 16 := ![1, 2, 4, 8]

/-- Reference packed word slices on unit matrices. -/
def unitPackRef (j : Fin 24) (a b d : Fin 4) : Nat :=
  packColumns (fun s => codeOfMatF2 (wordBits4 j
    (Z4 (codeUnit a) (codeUnit b) (codeUnit d) (codeUnit s))))

lemma codeOfMatNatF2_bit (X : BitMat) (r : Fin 4) :
    bitAt (codeOfMatNatF2 X) r.val = X (row4 r) (col4 r) := by
  have h := congrFun (congrFun (matOfCode_codeOfMatF2 X) (row4 r)) (col4 r)
  fin_cases r <;> exact h

lemma unitPackRef_spec (j : Fin 24) (a b d : Fin 4) (r s : Fin 4) :
    Nat.testBit (unitPackRef j a b d) (4 * s.val + r.val) =
      wordBits4 j (Z4 (codeUnit a) (codeUnit b) (codeUnit d) (codeUnit s))
        (row4 r) (col4 r) := by
  rw [unitPackRef, testBit_packColumns]
  exact codeOfMatNatF2_bit _ r

/-- Packed conditional sum of a finite family. -/
def packIf : (n : Nat) → (Fin n → Nat) → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | n + 1, v, c => packIf n (fun i => v i.castSucc) (fun i => c i.castSucc) ^^^
      (if c (Fin.last n) then v (Fin.last n) else 0)

lemma packIf_spec : ∀ (n : Nat) (v : Fin n → Nat) (c : Fin n → Bool) (k : Nat),
    Nat.testBit (packIf n v c) k =
      xorFin n (fun i => c i && Nat.testBit (v i) k) := by
  intro n
  induction n with
  | zero =>
      intro v c k
      rw [packIf, xorFin, Nat.zero_testBit]
  | succ n ih =>
      intro v c k
      rw [packIf, Nat.testBit_xor, ih, xorFin]
      by_cases hc : c (Fin.last n) = true
      · simp only [hc, ite_true, Bool.true_and] <;> rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
          Nat.zero_testBit, Bool.xor_false] <;> rfl

/-- Reconstruct all four columns from a table indexed by the first three
matrix-unit slots. -/
def packFromTable (T : Fin 24 → Fin 4 → Fin 4 → Fin 4 → Nat)
    (j : Fin 24) (a b d : Fin 16) : Nat :=
  packIf 4 (fun i => packIf 4 (fun k => packIf 4 (fun l => T j i k l)
    (fun l => bitAt d.val l)) (fun k => bitAt b.val k)) (fun i => bitAt a.val i)

lemma coord4_decode (a : Fin 16) (r : Fin 4) :
    coord4 (decodeCode a.val) r = bitF (F := ZMod 2) (bitAt a.val r) := by
  fin_cases r <;> rfl

lemma decode_z4_tr4 (a b d : Nat) (s : Fin 4) :
    (fun t => matBits (F := ZMod 2) ((Z4 a b d (codeUnit s)) t)) =
      Zpd.M2Deg4.tr4 (decodeCode a) (decodeCode b) (decodeCode d)
        (basisMat4 (R := ZMod 2) s) := by
  funext t
  fin_cases t
  · rfl
  · rfl
  · rfl
  · exact decodeCode_codeUnit s

lemma rawLM_wordBits (j : Fin 24) (x : Fin 4 → BitMat) (r : Fin 4) :
    rawLM r (Zpd.M2Deg4.word4 j (fun s => matBits (F := ZMod 2) (x s))) =
      bitF (F := ZMod 2) (wordBits4 j x (row4 r) (col4 r)) := by
  have hm := matBits_wordBits4 (F := ZMod 2) j x
  calc
    rawLM r (Zpd.M2Deg4.word4 j (fun s => matBits (F := ZMod 2) (x s))) =
        rawLM r (matBits (F := ZMod 2) (wordBits4 j x)) := congrArg (rawLM r) hm.symm
    _ = bitF (F := ZMod 2) (wordBits4 j x (row4 r) (col4 r)) := by
      fin_cases r <;> rfl

/-- Scalar-coordinate form of `multilinear_expand4` for one word. -/
lemma word_scalar_expand (j : Fin 24) (a b d : Fin 16) (r s : Fin 4) :
    bitF (F := ZMod 2) (wordBits4 j (Z4 a.val b.val d.val (codeUnit s))
      (row4 r) (col4 r)) =
      ∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ∑ u : Fin 4,
        bitF (F := ZMod 2) (wordBits4 j
          (Z4 (codeUnit i) (codeUnit k) (codeUnit l) (codeUnit u)) (row4 r) (col4 r)) *
        (bitF (F := ZMod 2) (bitAt a.val i) * bitF (F := ZMod 2) (bitAt b.val k) *
          bitF (F := ZMod 2) (bitAt d.val l) * coord4 (basisMat4 (R := ZMod 2) s) u) := by
  let φ := (rawLM r).compMultilinearMap (wordML4 (F := ZMod 2) j)
  have h := multilinear_expand4 φ (decodeCode a.val) (decodeCode b.val)
    (decodeCode d.val) (basisMat4 (R := ZMod 2) s)
  have hleft : φ (Zpd.M2Deg4.tr4 (decodeCode a.val) (decodeCode b.val)
      (decodeCode d.val) (basisMat4 (R := ZMod 2) s)) =
      bitF (F := ZMod 2) (wordBits4 j (Z4 a.val b.val d.val (codeUnit s))
        (row4 r) (col4 r)) := by
    simp only [φ, LinearMap.compMultilinearMap_apply, wordML4_apply]
    rw [← decode_z4_tr4]
    exact rawLM_wordBits j (Z4 a.val b.val d.val (codeUnit s)) r
  rw [hleft] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro u _
  have hunit : φ (Zpd.M2Deg4.tr4 (basisMat4 (R := ZMod 2) i) (basisMat4 k)
      (basisMat4 l) (basisMat4 u)) =
      bitF (F := ZMod 2) (wordBits4 j
        (Z4 (codeUnit i) (codeUnit k) (codeUnit l) (codeUnit u)) (row4 r) (col4 r)) := by
    simp only [φ, LinearMap.compMultilinearMap_apply, wordML4_apply]
    rw [← decodeCode_codeUnit i, ← decodeCode_codeUnit k,
      ← decodeCode_codeUnit l, ← decode_z4_tr4]
    exact rawLM_wordBits j (Z4 (codeUnit i) (codeUnit k) (codeUnit l) (codeUnit u)) r
  rw [hunit, coord4_decode, coord4_decode, coord4_decode]

lemma bitF_injective : Function.Injective (bitF (F := ZMod 2)) := by
  intro b c
  cases b <;> cases c <;> simp [bitF] <;> first | rfl | assumption

/-- Correctness of reconstruction from any correct 64-entry unit table. -/
theorem packFromTable_spec (T : Fin 24 → Fin 4 → Fin 4 → Fin 4 → Nat)
    (hT : ∀ j i k l r s, Nat.testBit (T j i k l) (4 * s.val + r.val) =
      wordBits4 j (Z4 (codeUnit i) (codeUnit k) (codeUnit l) (codeUnit s))
        (row4 r) (col4 r))
    (j : Fin 24) (a b d : Fin 16) (r s : Fin 4) :
    Nat.testBit (packFromTable T j a b d) (4 * s.val + r.val) =
      wordBits4 j (Z4 a.val b.val d.val (codeUnit s)) (row4 r) (col4 r) := by
  simp only [packFromTable, packIf_spec, hT]
  apply bitF_injective
  rw [word_scalar_expand]
  simp only [bitF_xorFin, coord4_basisMat4]
  apply Finset.sum_congr rfl
  intro i _
  rw [← bitF_mul, bitF_xorFin]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← bitF_mul, bitF_xorFin]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← bitF_mul]
  symm
  calc
    (∑ u : Fin 4,
        bitF (F := ZMod 2) (wordBits4 j
          (Z4 (codeUnit i) (codeUnit k) (codeUnit l) (codeUnit u)) (row4 r) (col4 r)) *
        (bitF (F := ZMod 2) (bitAt a.val i) * bitF (F := ZMod 2) (bitAt b.val k) *
          bitF (F := ZMod 2) (bitAt d.val l) *
            if u = s then 1 else 0)) =
        bitF (F := ZMod 2) (wordBits4 j
          (Z4 (codeUnit i) (codeUnit k) (codeUnit l) (codeUnit s)) (row4 r) (col4 r)) *
        (bitF (F := ZMod 2) (bitAt a.val i) * bitF (F := ZMod 2) (bitAt b.val k) *
          bitF (F := ZMod 2) (bitAt d.val l) * if s = s then 1 else 0) := by
      apply Finset.sum_eq_single s
      · intro u _ hus
        rw [if_neg hus]
        ring
      · intro hs
        exact (hs (Finset.mem_univ s)).elim
    _ = bitF (F := ZMod 2) (bitAt a.val i) *
        (bitF (F := ZMod 2) (bitAt b.val k) *
          (bitF (F := ZMod 2) (bitAt d.val l) *
            bitF (F := ZMod 2) (wordBits4 j
              (Z4 (codeUnit i) (codeUnit k) (codeUnit l) (codeUnit s))
                (row4 r) (col4 r)))) := by
      rw [if_pos rfl]
      ring

/-- The reference unit table is a correct 64-entry table. -/
theorem packFromTable_unitPackRef (j : Fin 24) (a b d : Fin 16) (r s : Fin 4) :
    Nat.testBit (packFromTable (fun j i k l => unitPackRef j i k l) j a b d)
      (4 * s.val + r.val) =
    wordBits4 j (Z4 a.val b.val d.val (codeUnit s)) (row4 r) (col4 r) := by
  exact packFromTable_spec _ (fun j i k l => unitPackRef_spec j i k l) j a b d r s

end Zpd.FZPDM2.F2NegCert


open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.Squarefree4

set_option maxHeartbeats 800000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.F2NegCert

/-- Concrete packed slices at the 64 unit triples of every word. -/
def unitPackTable : Fin 24 → Fin 4 → Fin 4 → Fin 4 → Nat := ![![![![33, 8448, 0, 0], ![0, 0, 33, 8448], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![33, 8448, 0, 0], ![0, 0, 33, 8448]], ![![132, 33792, 0, 0], ![0, 0, 132, 33792], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![132, 33792, 0, 0], ![0, 0, 132, 33792]]], ![![![1, 2, 16, 32], ![256, 512, 4096, 8192], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 2, 16, 32], ![256, 512, 4096, 8192]], ![![4, 8, 64, 128], ![1024, 2048, 16384, 32768], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![4, 8, 64, 128], ![1024, 2048, 16384, 32768]]], ![![![33, 0, 0, 0], ![8448, 0, 0, 0], ![0, 33, 0, 0], ![0, 8448, 0, 0]], ![![0, 0, 33, 0], ![0, 0, 8448, 0], ![0, 0, 0, 33], ![0, 0, 0, 8448]], ![![132, 0, 0, 0], ![33792, 0, 0, 0], ![0, 132, 0, 0], ![0, 33792, 0, 0]], ![![0, 0, 132, 0], ![0, 0, 33792, 0], ![0, 0, 0, 132], ![0, 0, 0, 33792]]], ![![![1, 256, 0, 0], ![2, 512, 0, 0], ![16, 4096, 0, 0], ![32, 8192, 0, 0]], ![![0, 0, 1, 256], ![0, 0, 2, 512], ![0, 0, 16, 4096], ![0, 0, 32, 8192]], ![![4, 1024, 0, 0], ![8, 2048, 0, 0], ![64, 16384, 0, 0], ![128, 32768, 0, 0]], ![![0, 0, 4, 1024], ![0, 0, 8, 2048], ![0, 0, 64, 16384], ![0, 0, 128, 32768]]], ![![![1, 2, 0, 0], ![0, 0, 1, 2], ![16, 32, 0, 0], ![0, 0, 16, 32]], ![![256, 512, 0, 0], ![0, 0, 256, 512], ![4096, 8192, 0, 0], ![0, 0, 4096, 8192]], ![![4, 8, 0, 0], ![0, 0, 4, 8], ![64, 128, 0, 0], ![0, 0, 64, 128]], ![![1024, 2048, 0, 0], ![0, 0, 1024, 2048], ![16384, 32768, 0, 0], ![0, 0, 16384, 32768]]], ![![![1, 0, 16, 0], ![2, 0, 32, 0], ![0, 1, 0, 16], ![0, 2, 0, 32]], ![![256, 0, 4096, 0], ![512, 0, 8192, 0], ![0, 256, 0, 4096], ![0, 512, 0, 8192]], ![![4, 0, 64, 0], ![8, 0, 128, 0], ![0, 4, 0, 64], ![0, 8, 0, 128]], ![![1024, 0, 16384, 0], ![2048, 0, 32768, 0], ![0, 1024, 0, 16384], ![0, 2048, 0, 32768]]], ![![![33, 8448, 0, 0], ![0, 0, 0, 0], ![132, 33792, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 33, 8448], ![0, 0, 0, 0], ![0, 0, 132, 33792], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![33, 8448, 0, 0], ![0, 0, 0, 0], ![132, 33792, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 33, 8448], ![0, 0, 0, 0], ![0, 0, 132, 33792]]], ![![![1, 2, 16, 32], ![0, 0, 0, 0], ![4, 8, 64, 128], ![0, 0, 0, 0]], ![![256, 512, 4096, 8192], ![0, 0, 0, 0], ![1024, 2048, 16384, 32768], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![1, 2, 16, 32], ![0, 0, 0, 0], ![4, 8, 64, 128]], ![![0, 0, 0, 0], ![256, 512, 4096, 8192], ![0, 0, 0, 0], ![1024, 2048, 16384, 32768]]], ![![![33, 0, 0, 0], ![0, 0, 33, 0], ![132, 0, 0, 0], ![0, 0, 132, 0]], ![![8448, 0, 0, 0], ![0, 0, 8448, 0], ![33792, 0, 0, 0], ![0, 0, 33792, 0]], ![![0, 33, 0, 0], ![0, 0, 0, 33], ![0, 132, 0, 0], ![0, 0, 0, 132]], ![![0, 8448, 0, 0], ![0, 0, 0, 8448], ![0, 33792, 0, 0], ![0, 0, 0, 33792]]], ![![![1, 256, 0, 0], ![0, 0, 1, 256], ![4, 1024, 0, 0], ![0, 0, 4, 1024]], ![![2, 512, 0, 0], ![0, 0, 2, 512], ![8, 2048, 0, 0], ![0, 0, 8, 2048]], ![![16, 4096, 0, 0], ![0, 0, 16, 4096], ![64, 16384, 0, 0], ![0, 0, 64, 16384]], ![![32, 8192, 0, 0], ![0, 0, 32, 8192], ![128, 32768, 0, 0], ![0, 0, 128, 32768]]], ![![![1, 2, 0, 0], ![256, 512, 0, 0], ![4, 8, 0, 0], ![1024, 2048, 0, 0]], ![![0, 0, 1, 2], ![0, 0, 256, 512], ![0, 0, 4, 8], ![0, 0, 1024, 2048]], ![![16, 32, 0, 0], ![4096, 8192, 0, 0], ![64, 128, 0, 0], ![16384, 32768, 0, 0]], ![![0, 0, 16, 32], ![0, 0, 4096, 8192], ![0, 0, 64, 128], ![0, 0, 16384, 32768]]], ![![![1, 0, 16, 0], ![256, 0, 4096, 0], ![4, 0, 64, 0], ![1024, 0, 16384, 0]], ![![2, 0, 32, 0], ![512, 0, 8192, 0], ![8, 0, 128, 0], ![2048, 0, 32768, 0]], ![![0, 1, 0, 16], ![0, 256, 0, 4096], ![0, 4, 0, 64], ![0, 1024, 0, 16384]], ![![0, 2, 0, 32], ![0, 512, 0, 8192], ![0, 8, 0, 128], ![0, 2048, 0, 32768]]], ![![![33, 0, 132, 0], ![8448, 0, 33792, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![33, 0, 132, 0], ![8448, 0, 33792, 0]], ![![0, 33, 0, 132], ![0, 8448, 0, 33792], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 33, 0, 132], ![0, 8448, 0, 33792]]], ![![![1, 0, 4, 0], ![2, 0, 8, 0], ![16, 0, 64, 0], ![32, 0, 128, 0]], ![![256, 0, 1024, 0], ![512, 0, 2048, 0], ![4096, 0, 16384, 0], ![8192, 0, 32768, 0]], ![![0, 1, 0, 4], ![0, 2, 0, 8], ![0, 16, 0, 64], ![0, 32, 0, 128]], ![![0, 256, 0, 1024], ![0, 512, 0, 2048], ![0, 4096, 0, 16384], ![0, 8192, 0, 32768]]], ![![![33, 0, 132, 0], ![0, 0, 0, 0], ![0, 33, 0, 132], ![0, 0, 0, 0]], ![![8448, 0, 33792, 0], ![0, 0, 0, 0], ![0, 8448, 0, 33792], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![33, 0, 132, 0], ![0, 0, 0, 0], ![0, 33, 0, 132]], ![![0, 0, 0, 0], ![8448, 0, 33792, 0], ![0, 0, 0, 0], ![0, 8448, 0, 33792]]], ![![![1, 0, 4, 0], ![256, 0, 1024, 0], ![0, 1, 0, 4], ![0, 256, 0, 1024]], ![![2, 0, 8, 0], ![512, 0, 2048, 0], ![0, 2, 0, 8], ![0, 512, 0, 2048]], ![![16, 0, 64, 0], ![4096, 0, 16384, 0], ![0, 16, 0, 64], ![0, 4096, 0, 16384]], ![![32, 0, 128, 0], ![8192, 0, 32768, 0], ![0, 32, 0, 128], ![0, 8192, 0, 32768]]], ![![![1, 256, 4, 1024], ![2, 512, 8, 2048], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 256, 4, 1024], ![2, 512, 8, 2048]], ![![16, 4096, 64, 16384], ![32, 8192, 128, 32768], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![16, 4096, 64, 16384], ![32, 8192, 128, 32768]]], ![![![1, 256, 4, 1024], ![0, 0, 0, 0], ![16, 4096, 64, 16384], ![0, 0, 0, 0]], ![![2, 512, 8, 2048], ![0, 0, 0, 0], ![32, 8192, 128, 32768], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![1, 256, 4, 1024], ![0, 0, 0, 0], ![16, 4096, 64, 16384]], ![![0, 0, 0, 0], ![2, 512, 8, 2048], ![0, 0, 0, 0], ![32, 8192, 128, 32768]]], ![![![1025, 2050, 0, 0], ![0, 0, 1025, 2050], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1025, 2050, 0, 0], ![0, 0, 1025, 2050]], ![![16400, 32800, 0, 0], ![0, 0, 16400, 32800], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![16400, 32800, 0, 0], ![0, 0, 16400, 32800]]], ![![![1025, 0, 0, 0], ![2050, 0, 0, 0], ![0, 1025, 0, 0], ![0, 2050, 0, 0]], ![![0, 0, 1025, 0], ![0, 0, 2050, 0], ![0, 0, 0, 1025], ![0, 0, 0, 2050]], ![![16400, 0, 0, 0], ![32800, 0, 0, 0], ![0, 16400, 0, 0], ![0, 32800, 0, 0]], ![![0, 0, 16400, 0], ![0, 0, 32800, 0], ![0, 0, 0, 16400], ![0, 0, 0, 32800]]], ![![![1025, 2050, 0, 0], ![0, 0, 0, 0], ![16400, 32800, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 1025, 2050], ![0, 0, 0, 0], ![0, 0, 16400, 32800], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![1025, 2050, 0, 0], ![0, 0, 0, 0], ![16400, 32800, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 1025, 2050], ![0, 0, 0, 0], ![0, 0, 16400, 32800]]], ![![![1025, 0, 0, 0], ![0, 0, 1025, 0], ![16400, 0, 0, 0], ![0, 0, 16400, 0]], ![![2050, 0, 0, 0], ![0, 0, 2050, 0], ![32800, 0, 0, 0], ![0, 0, 32800, 0]], ![![0, 1025, 0, 0], ![0, 0, 0, 1025], ![0, 16400, 0, 0], ![0, 0, 0, 16400]], ![![0, 2050, 0, 0], ![0, 0, 0, 2050], ![0, 32800, 0, 0], ![0, 0, 0, 32800]]], ![![![1025, 0, 16400, 0], ![2050, 0, 32800, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1025, 0, 16400, 0], ![2050, 0, 32800, 0]], ![![0, 1025, 0, 16400], ![0, 2050, 0, 32800], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1025, 0, 16400], ![0, 2050, 0, 32800]]], ![![![1025, 0, 16400, 0], ![0, 0, 0, 0], ![0, 1025, 0, 16400], ![0, 0, 0, 0]], ![![2050, 0, 32800, 0], ![0, 0, 0, 0], ![0, 2050, 0, 32800], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![1025, 0, 16400, 0], ![0, 0, 0, 0], ![0, 1025, 0, 16400]], ![![0, 0, 0, 0], ![2050, 0, 32800, 0], ![0, 0, 0, 0], ![0, 2050, 0, 32800]]]]

lemma unitPackTable_eq_ref (j : Fin 24) (a b d : Fin 4) :
    unitPackTable j a b d = unitPackRef j a b d := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases d <;> rfl

theorem unitPackTable_spec (j : Fin 24) (a b d : Fin 4) (r s : Fin 4) :
    Nat.testBit (unitPackTable j a b d) (4 * s.val + r.val) =
      wordBits4 j (Z4 (codeUnit a) (codeUnit b) (codeUnit d) (codeUnit s))
        (row4 r) (col4 r) := by
  rw [unitPackTable_eq_ref]
  exact unitPackRef_spec j a b d r s

/-- The concrete 64-entry table correctly reconstructs every word slice. -/
theorem packFromTable_unitPackTable (j : Fin 24) (a b d : Fin 16) (r s : Fin 4) :
    Nat.testBit (packFromTable unitPackTable j a b d) (4 * s.val + r.val) =
      wordBits4 j (Z4 a.val b.val d.val (codeUnit s)) (row4 r) (col4 r) := by
  exact packFromTable_spec _ (fun j i k l => unitPackTable_spec j i k l) j a b d r s

end Zpd.FZPDM2.F2NegCert


open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.Squarefree4

set_option maxHeartbeats 800000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FZPDM2.F2NegCert

/-- Packed XOR of word slices reconstructed from the unit table. -/
def packWordsT : (n : Nat) → (Fin n → Bool) → (Fin n → Fin 24) →
    Fin 16 → Fin 16 → Fin 16 → Nat
  | 0, _, _, _, _, _ => 0
  | n + 1, c, w, a, b, d =>
      packWordsT n (fun i => c i.castSucc) (fun i => w i.castSucc) a b d ^^^
        (if c (Fin.last n) then packFromTable unitPackTable (w (Fin.last n)) a b d else 0)

lemma packWordsT_spec : ∀ (n : Nat) (c : Fin n → Bool) (w : Fin n → Fin 24)
    (a b d : Fin 16) (r s : Fin 4),
    Nat.testBit (packWordsT n c w a b d) (4 * s.val + r.val) =
      xorFin n (fun j => c j && wordBits4 (w j)
        (Z4 a.val b.val d.val (codeUnit s)) (row4 r) (col4 r)) := by
  intro n
  induction n with
  | zero =>
      intro c w a b d r s
      rw [packWordsT, xorFin, Nat.zero_testBit]
  | succ n ih =>
      intro c w a b d r s
      rw [packWordsT, Nat.testBit_xor, ih, xorFin]
      by_cases hc : c (Fin.last n) = true
      · simp only [hc, ite_true, Bool.true_and, packFromTable_unitPackTable] <;> rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
          Nat.zero_testBit, Bool.xor_false] <;> rfl

/-- A full packed slice using only the 64-entry table. -/
def codedPackT (c : Fin 24 → Bool) (a b d : Fin 16) : Nat :=
  packWordsT 24 c id a b d

lemma codedPackT_spec (c : Fin 24 → Bool) (a b d : Fin 16) (r s : Fin 4) :
    Nat.testBit (codedPackT c a b d) (4 * r.val + s.val) = codedM4 c a.val b.val d.val s r := by
  exact packWordsT_spec 24 c id a b d s r

/-- Four bits of an externally supplied row factor at one triple. -/
def factorAt (factors : Nat) (a b d : Fin 16) : Nat :=
  factors >>> (4 * (a.val * 256 + b.val * 16 + d.val))

/-- The same row factor as a Boolean vector. -/
def factorVec (factors : Nat) (a b d : Fin 16) : Fin 4 → Bool :=
  fun r => Nat.testBit (factorAt factors a b d) r.val

lemma rowCombB_table (c : Fin 24 → Bool) (factors : Nat)
    (a b d : Fin 16) (r : Fin 4) :
    rowCombB (factorVec factors a b d) (codedM4 c a.val b.val d.val) r =
      xorFin 4 (fun s => Nat.testBit
        (factorAt factors a b d &&& (codedPackT c a b d >>> (4 * r.val))) s.val) := by
  simp only [rowCombB, factorVec, Nat.testBit_and, Nat.testBit_shiftRight,
    codedPackT_spec] <;> rfl

/-- Independently check every supplied row factor against the unit table. -/
def packedCheckT (c : Fin 24 → Bool) (supp : List (Fin 256)) (factors : Nat) : Bool :=
  allFin 16 fun a => allFin 16 fun b => allFin 16 fun d => allFin 4 fun r =>
    decide (xorFin 4 (fun s => Nat.testBit
      (factorAt factors a b d &&& (codedPackT c a b d >>> (4 * r.val))) s.val) =
      ellBits supp a.val b.val d.val r)

lemma packedCheckT_spec {c : Fin 24 → Bool} {supp : List (Fin 256)} {factors : Nat}
    (h : packedCheckT c supp factors = true) (a b d : Fin 16) (r : Fin 4) :
    rowCombB (factorVec factors a b d) (codedM4 c a.val b.val d.val) r =
      ellBits supp a.val b.val d.val r := by
  have hr := of_decide_eq_true
    (allFin_spec (allFin_spec (allFin_spec (allFin_spec h a) b) d) r)
  rw [rowCombB_table]
  exact hr

lemma rawForm_zero_of_packedCheckT {c : Fin 24 → Bool} {supp : List (Fin 256)}
    {factors : Nat} (hcheck : packedCheckT c supp factors = true)
    (x : Fin 4 → M2 (ZMod 2)) (hx : eval4 (coeffOfBits4 (F := ZMod 2) c) x = 0) :
    rawForm supp x = 0 := by
  let X : Fin 4 → BitMat := fun s => bitsOfM2F2 (x s)
  let codes : Fin 4 → Fin 16 := fun s => codeOfMatF2 (X s)
  have hdecode (s : Fin 4) : decodeCode (codes s).val = x s := by
    change matBits (F := ZMod 2) (matOfCode (codes s).val) = x s
    rw [matOfCode_codeOfMatF2]
    exact matBits_bitsOfM2F2 (x s)
  let y : Fin 4 → M2 (ZMod 2) := Zpd.M2Deg4.tr4
    (decodeCode (codes 0).val) (decodeCode (codes 1).val) (decodeCode (codes 2).val) (x 3)
  have hxy : y = x := by
    funext s
    fin_cases s
    · exact hdecode 0
    · exact hdecode 1
    · exact hdecode 2
    · rfl
  have hy : eval4 (coeffOfBits4 (F := ZMod 2) c) y = 0 := by
    rw [hxy]
    exact hx
  have hz := zero_of_rowFactor c supp (codes 0).val (codes 1).val (codes 2).val (x 3)
    (factorVec factors (codes 0) (codes 1) (codes 2)) hy
    (packedCheckT_spec hcheck (codes 0) (codes 1) (codes 2))
  change rawForm supp y = 0 at hz
  rw [hxy] at hz
  exact hz

/-- A negative representative together with its packed row-factor table. -/
structure TableNegData extends NegData where
  factors : Nat

/-- The table-based slice check and small independence check imply negativity. -/
theorem not_isFZPD4_of_tableChecks (d : TableNegData)
    (hfactor : packedCheckT d.coeff d.supp d.factors = true)
    (htest : testCheck d.toNegData = true) : ¬ IsFZPD4 (coeffOfBits4 (F := ZMod 2) d.coeff) := by
  have hparts := Zpd.FZPDM2.LieBoundary.bool_and_true htest
  have hleft := Zpd.FZPDM2.LieBoundary.bool_and_true hparts.1
  have hXbit (i : Fin 4) : rawFormBit d.supp (d.X i) = false :=
    Zpd.FZPDM2.LieBoundary.boolEq_true (allFin_spec hleft.1 i)
  have hYbit : rawFormBit d.supp d.Y = true := hleft.2
  have hrelbit := Zpd.FZPDM2.LieBoundary.bitMatEq_true hparts.2
  have hzero : ∀ x, eval4 (coeffOfBits4 (F := ZMod 2) d.coeff) x = 0 →
      rawForm d.supp x = 0 := rawForm_zero_of_packedCheckT hfactor
  have hX : ∀ i, rawForm d.supp (fun s => decodeCode (d.X i s)) = 0 := by
    intro i
    change rawForm d.supp (fun s => matBits (F := ZMod 2) (matOfCode (d.X i s))) = 0
    rw [rawForm_apply_coded, hXbit i]
    rfl
  have hY : rawForm d.supp (fun s => decodeCode (d.Y s)) = 1 := by
    change rawForm d.supp (fun s => matBits (F := ZMod 2) (matOfCode (d.Y s))) = 1
    rw [rawForm_apply_coded, hYbit]
    rfl
  exact not_isFZPD4_of_witness_relation _ _ _ _ _ hzero hX
    (eval4_relation d.toNegData hrelbit) hY

end Zpd.FZPDM2.F2NegCert
