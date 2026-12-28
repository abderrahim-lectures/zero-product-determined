import Research.Zpd.V0F4FastAction

/-!
# Bit-packed codes and sparse-column certificates for `V₀/F₄`

A vector is coded by sixteen Boolean digits.  `Nat.xor_bit` makes the code
additive with respect to the characteristic-two vector addition.  A packed
column certificate stores the two matrix columns associated with `1` and `ω`
for every coordinate.  The main specification converts every later XOR
computation back to an actual matrix-vector product.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Zpd.FZPDM2.V0F4

/-- Little-endian natural-number code of a list of Boolean digits. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: t => Nat.bit b (bitsToNat t)

/-- `List.ofFn` commutes with pointwise zipping. -/
lemma ofFn_zipWith {α β γ : Type*} (op : α → β → γ) {n : ℕ}
    (f : Fin n → α) (g : Fin n → β) :
    List.zipWith op (List.ofFn f) (List.ofFn g) =
      List.ofFn (fun i => op (f i) (g i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, List.zipWith_cons_cons, List.cons.injEq]
    exact ⟨trivial, ih (fun i => f i.succ) (fun i => g i.succ)⟩

/-- Boolean-list coding turns digitwise XOR into natural-number XOR. -/
theorem bitsToNat_zipWith_xor (l₁ l₂ : List Bool)
    (hlen : l₁.length = l₂.length) :
    bitsToNat (l₁.zipWith Bool.xor l₂) = bitsToNat l₁ ^^^ bitsToNat l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ <;> simp [bitsToNat] at hlen ⊢
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      have htail : as.length = bs.length := by simpa using hlen
      simp only [List.zipWith_cons_cons, bitsToNat, Nat.xor_bit, Bool.bne_eq_xor]
      rw [ih bs htail]

/-- One Boolean digit of a computational `GF₄` element (`false` is the
constant bit and `true` the `ω` bit). -/
def gf4Bit : GF4c → Bool → Bool
  | .zero, _ => false
  | .one, b => !b
  | .omega, b => b
  | .omegaOne, _ => true

/-- The two bits of a characteristic-two sum are the XORs of the input bits. -/
lemma gf4Bit_add (a b : GF4c) (s : Bool) :
    gf4Bit (a + b) s = Bool.xor (gf4Bit a s) (gf4Bit b s) := by
  cases a <;> cases b <;> cases s <;> rfl

/-- The vector coordinate carrying a packed bit. -/
def bitWord (i : Fin 16) : Fin 8 := ⟨i.val / 2, by omega⟩

/-- Whether a packed bit is the `ω` bit (`true`) or constant bit (`false`). -/
def bitSide (i : Fin 16) : Bool := i.val % 2 == 1

/-- Two Boolean digits for each coordinate of a `GF₄` vector. -/
def vecBits {n : ℕ} (v : Fin n → GF4c) : List Bool :=
  (List.ofFn (fun i => [gf4Bit (v i) false, gf4Bit (v i) true])).flatten

/-- The sixteen Boolean digits of an eight-coordinate `GF₄` vector. -/
def vecBits16 (v : Fin 8 → GF4c) : List Bool := vecBits v

/-- Vector addition is digitwise XOR on paired Boolean coordinates. -/
lemma vecBits_add {n : ℕ} (v w : Fin n → GF4c) :
    vecBits (v + w) = List.zipWith Bool.xor (vecBits v) (vecBits w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [vecBits, List.ofFn_succ, List.flatten_cons, List.zipWith_cons_cons,
      List.cons_append, List.nil_append, Pi.add_apply]
    rw [gf4Bit_add, gf4Bit_add]
    have ht := ih (fun i => v i.succ) (fun i => w i.succ)
    exact congrArg (fun t =>
      (gf4Bit (v 0) false ^^ gf4Bit (w 0) false) ::
        (gf4Bit (v 0) true ^^ gf4Bit (w 0) true) :: t) ht

/-- Vector addition is digitwise XOR on the sixteen-bit representation. -/
lemma vecBits16_add (v w : Fin 8 → GF4c) :
    vecBits16 (v + w) = List.zipWith Bool.xor (vecBits16 v) (vecBits16 w) := by
  exact vecBits_add v w

/-- The paired representation has two bits per coordinate. -/
lemma vecBits_length {n : ℕ} (v : Fin n → GF4c) :
    (vecBits v).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [vecBits, List.ofFn_succ, List.flatten_cons, List.length_cons,
      List.length_append, List.length_nil]
    change 2 + (vecBits (fun i => v i.succ)).length = 2 * (n + 1)
    rw [ih]
    have h_arith : 2 + 2 * n = 2 * (n + 1) := by ring
    exact h_arith

/-- Packed natural-number code of an eight-coordinate `GF₄` vector. -/
def packedVecCode (v : Fin 8 → GF4c) : Nat := bitsToNat (vecBits16 v)

/-- Packed vector coding is additive, with addition becoming `Nat.xor`. -/
theorem packedVecCode_add (v w : Fin 8 → GF4c) :
    packedVecCode (v + w) = packedVecCode v ^^^ packedVecCode w := by
  unfold packedVecCode
  rw [vecBits16_add, bitsToNat_zipWith_xor]
  simp only [vecBits16, vecBits_length]

/-- The zero vector has packed code zero. -/
lemma packedVecCode_zero : packedVecCode (0 : Fin 8 → GF4c) = 0 := by
  exact of_decide_eq_true rfl

/-- Packed code of a finite sum is the XOR fold of the summand codes. -/
theorem packedVecCode_sum {n : ℕ} (f : Fin n → (Fin 8 → GF4c)) :
    packedVecCode (∑ i, f i) =
      (List.ofFn (fun i => packedVecCode (f i))).foldr Nat.xor 0 := by
  induction n with
  | zero => exact packedVecCode_zero
  | succ n ih =>
    rw [Fin.sum_univ_succ, packedVecCode_add, ih]
    conv_rhs => rw [List.ofFn_succ]
    rfl

/-- The constant-bit component of a `GF₄` element. -/
def gf4Lo (a : GF4c) : GF4c := if gf4Bit a false then 1 else 0

/-- The `ω`-bit component of a `GF₄` element. -/
def gf4Hi (a : GF4c) : GF4c := if gf4Bit a true then GF4c.omega else 0

/-- The constant and `ω` components reconstruct every field element. -/
lemma gf4Lo_add_hi (a : GF4c) : gf4Lo a + gf4Hi a = a := by
  cases a <;> rfl

/-- Sparse action columns for an eight-by-eight `GF₄` matrix.  The Boolean
selects the basis element `1` (`false`) or `ω` (`true`). -/
structure PackedColumns (M : Matrix (Fin 8) (Fin 8) GF4c) where
  col : Fin 8 → Bool → (Fin 8 → GF4c)
  col_false : ∀ j, col j false = M *ᵥ Pi.single j 1
  col_true : ∀ j, col j true = M *ᵥ Pi.single j GF4c.omega

/-- Reconstruction of a matrix action from its certified sparse columns. -/
def linearColumns {M : Matrix (Fin 8) (Fin 8) GF4c}
    (cols : PackedColumns M) (z : Fin 8 → GF4c) : Fin 8 → GF4c :=
  ∑ j : Fin 8,
    ((if gf4Bit (z j) false then cols.col j false else 0) +
      (if gf4Bit (z j) true then cols.col j true else 0))

/-- XOR evaluation of the packed codes of the selected sparse columns. -/
def packedLinearColumns {M : Matrix (Fin 8) (Fin 8) GF4c}
    (cols : PackedColumns M) (z : Fin 8 → GF4c) : Nat :=
  (List.ofFn (fun j : Fin 8 =>
    packedVecCode
      ((if gf4Bit (z j) false then cols.col j false else 0) +
        (if gf4Bit (z j) true then cols.col j true else 0)))).foldr Nat.xor 0

/-- Certified sparse columns compute the actual matrix action. -/
theorem linearColumns_eq {M : Matrix (Fin 8) (Fin 8) GF4c}
    (cols : PackedColumns M) (z : Fin 8 → GF4c) :
    linearColumns cols z = M *ᵥ z := by
  have hz : (∑ j : Fin 8,
      (Pi.single j (gf4Lo (z j)) + Pi.single j (gf4Hi (z j)))) = z := by
    funext r
    simp only [Finset.sum_apply, Pi.add_apply]
    rw [Finset.sum_eq_single r]
    · simp only [Pi.single_eq_same, Pi.add_apply, gf4Lo_add_hi]
    · intro b _ hbr
      simp [Pi.single_apply, hbr]
    · intro hr
      exact False.elim (hr (Finset.mem_univ r))
  have hmain : M *ᵥ z = linearColumns cols z := by
    calc
      M *ᵥ z = M *ᵥ (∑ j : Fin 8,
          (Pi.single j (gf4Lo (z j)) + Pi.single j (gf4Hi (z j)))) := by
        rw [hz]
      _ = ∑ j : Fin 8, M *ᵥ
          (Pi.single j (gf4Lo (z j)) + Pi.single j (gf4Hi (z j))) := by
        rw [Matrix.mulVec_sum]
      _ = linearColumns cols z := by
        apply Finset.sum_congr rfl
        intro j _hj
        rw [Matrix.mulVec_add]
        simp only [gf4Lo, gf4Hi]
        by_cases hlo : gf4Bit (z j) false <;>
          by_cases hhi : gf4Bit (z j) true <;>
          simp [hlo, hhi, cols.col_false, cols.col_true]
  exact hmain.symm

/-- The packed sparse-column computation equals the packed code of the actual
matrix-vector product. -/
theorem packedLinearColumns_eq {M : Matrix (Fin 8) (Fin 8) GF4c}
    (cols : PackedColumns M) (z : Fin 8 → GF4c) :
    packedLinearColumns cols z = packedVecCode (M *ᵥ z) := by
  unfold packedLinearColumns
  rw [← packedVecCode_sum]
  change packedVecCode (linearColumns cols z) = _
  rw [linearColumns_eq]

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.bitsToNat
#print axioms Zpd.FZPDM2.V0F4.ofFn_zipWith
#print axioms Zpd.FZPDM2.V0F4.bitsToNat_zipWith_xor
#print axioms Zpd.FZPDM2.V0F4.gf4Bit
#print axioms Zpd.FZPDM2.V0F4.gf4Bit_add
#print axioms Zpd.FZPDM2.V0F4.bitWord
#print axioms Zpd.FZPDM2.V0F4.bitSide
#print axioms Zpd.FZPDM2.V0F4.vecBits
#print axioms Zpd.FZPDM2.V0F4.vecBits16
#print axioms Zpd.FZPDM2.V0F4.vecBits_add
#print axioms Zpd.FZPDM2.V0F4.vecBits16_add
#print axioms Zpd.FZPDM2.V0F4.vecBits_length
#print axioms Zpd.FZPDM2.V0F4.packedVecCode
#print axioms Zpd.FZPDM2.V0F4.packedVecCode_add
#print axioms Zpd.FZPDM2.V0F4.packedVecCode_zero
#print axioms Zpd.FZPDM2.V0F4.packedVecCode_sum
#print axioms Zpd.FZPDM2.V0F4.gf4Lo
#print axioms Zpd.FZPDM2.V0F4.gf4Hi
#print axioms Zpd.FZPDM2.V0F4.gf4Lo_add_hi
#print axioms Zpd.FZPDM2.V0F4.PackedColumns
#print axioms Zpd.FZPDM2.V0F4.linearColumns
#print axioms Zpd.FZPDM2.V0F4.packedLinearColumns
#print axioms Zpd.FZPDM2.V0F4.linearColumns_eq
#print axioms Zpd.FZPDM2.V0F4.packedLinearColumns_eq
