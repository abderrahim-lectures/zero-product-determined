import Research.Zpd.AffineRankMonomialS0Lin

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial
namespace S0Finite

open S0Bits

/-- XOR of selected entries of a single group, returning the remaining combo bits. -/
def xorRun (comb : Nat) : List Nat → Nat × Nat
  | [] => (0, comb)
  | m :: ms =>
      let r := xorRun (comb >>> 1) ms
      ((if comb.testBit 0 then m else 0) ^^^ r.1, r.2)

lemma xorRun_fst (comb : Nat) : ∀ g : List Nat,
    (xorRun comb g).1 = xorLinear comb g := by
  intro g
  induction g generalizing comb with
  | nil => rfl
  | cons m ms ih =>
      simp [xorRun, xorLinear, ih (comb >>> 1)]

lemma xorRun_snd (comb : Nat) : ∀ g : List Nat,
    (xorRun comb g).2 = comb >>> g.length := by
  intro g
  induction g generalizing comb with
  | nil => rfl
  | cons m ms ih =>
      simp only [xorRun, ih (comb >>> 1), List.length_cons]
      rw [← Nat.shiftRight_add comb 1 ms.length]
      congr 1
      exact Nat.add_comm 1 ms.length

/-- XORs per group, indexed by shifting the combo mask through the flattened list. -/
def splitXorAt (comb : Nat) : List (List Nat) → List Nat
  | [] => []
  | g :: gs => xorLinear comb g :: splitXorAt (comb >>> g.length) gs

def splitXor (comb : Nat) (groups : List (List Nat)) : List Nat :=
  splitXorAt comb groups

/-- Right-associated XOR of a list of natural numbers. -/
def xorFold : List Nat → Nat
  | [] => 0
  | a :: l => a ^^^ xorFold l

lemma xorLinear_append (comb : Nat) (g h : List Nat) :
    xorLinear comb (g ++ h) = xorLinear comb g ^^^ xorLinear (comb >>> g.length) h := by
  induction g generalizing comb with
  | nil => simp [xorLinear]
  | cons m ms ih =>
      simp only [List.cons_append, xorLinear, List.length_cons]
      rw [ih (comb >>> 1)]
      have hsh : (comb >>> 1) >>> ms.length = comb >>> (ms.length + 1) := by
        rw [← Nat.shiftRight_add]
        congr 1
        exact Nat.add_comm 1 ms.length
      rw [hsh, Nat.xor_assoc]

lemma xorLinear_flatten_split (comb : Nat) :
    ∀ groups : List (List Nat),
      xorLinear comb groups.flatten = xorFold (splitXor comb groups) := by
  intro groups
  induction groups generalizing comb with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.flatten_cons, splitXorAt, xorFold]
      rw [xorLinear_append, ih (comb >>> g.length)]
      rfl

/-- Right-associated sum of a list of vectors. -/
def vecSum : List Vec20 → Vec20
  | [] => 0
  | v :: vs => v + vecSum vs

def zsum : List (ZMod 2) → ZMod 2
  | [] => 0
  | a :: l => a + zsum l

lemma dotVec_vecSum (l : List Vec20) (x : Vec20) :
    dotVec (vecSum l) x = zsum (l.map (fun v => dotVec v x)) := by
  induction l with
  | nil => simp [vecSum, zsum, dotVec_zero_left]
  | cons v vs ih =>
      simp only [vecSum, List.map_cons, zsum, dotVec_add_left, ih]

lemma vecOfNat_xorLinear_flatten (comb : Nat) (groups : List (List Nat)) :
    vecOfNat (xorLinear comb groups.flatten) =
      vecSum ((splitXor comb groups).map vecOfNat) := by
  induction groups generalizing comb with
  | nil => exact vecOfNat_zero
  | cons g gs ih =>
      simp only [List.flatten_cons, splitXorAt, List.map_cons, vecSum]
      rw [xorLinear_append, vecOfNat_xor, ih (comb >>> g.length)]
      rfl

/-- Vector sum of the values `if b then v else 0` for a list `vs` and Bool list `bs`. -/
def vecSelectSum : List Bool → List Vec20 → Vec20
  | [], _ => 0
  | b :: bs, v :: vs => (if b then v else 0) + vecSelectSum bs vs
  | _, [] => 0

lemma vecSelectSum_map_cons (b : Bool) (bs : List Bool) (v : Vec20) (vs : List Vec20) :
    vecSelectSum (b :: bs) (v :: vs) = (if b then v else 0) + vecSelectSum bs vs := rfl

/-- The Bool value of a `ZMod 2` element which is `0` or `1`. -/
def zmodBool (a : ZMod 2) : Bool := bdec (a ≠ 0)

lemma zmodBool_add (a b : ZMod 2) :
    zmodBool (a + b) = xor (zmodBool a) (zmodBool b) := by
  -- every element of ZMod 2 is 0 or 1
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
    intro x
    have hx : (x.val : ZMod 2) = x := ZMod.natCast_zmod_val x
    have hlt : x.val < 2 := ZMod.val_lt x
    have h0 : x.val = 0 ∨ x.val = 1 := by
      interval_cases x.val <;> simp
    rcases h0 with h | h
    · left; rw [← hx, h]; norm_num
    · right; rw [← hx, h]; norm_num
  unfold zmodBool
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
    simp [bdec, Bool.xor, CharTwo.add_self_eq_zero, zmod2_one_ne_zero]

end S0Finite
end Monomial
end ZpdAffineRank
