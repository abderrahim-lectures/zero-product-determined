import Research.Zpd.AffineRankN11MaskCore

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace MaskN11

/-- A literal code `c` denotes the positive variable `c/2` if its low bit is
zero and the negative variable `c/2` if its low bit is one. -/
def litTrue (v : Nat → Prop) (code : Nat) : Prop :=
  if code.testBit 0 then ¬ v (code / 2) else v (code / 2)

/-- Mask satisfiability: some set bit of the mask is a true literal. -/
def MaskSat (v : Nat → Prop) (M : Nat) : Prop :=
  ∃ l, M.testBit l = true ∧ litTrue v l

/-- All bits set in `A` are false literals. -/
def AllFalse (v : Nat → Prop) (A : Nat) : Prop :=
  ∀ l, A.testBit l = true → ¬ litTrue v l

/-- The low bit of the literal code flips under `c ↦ c ^^^ 1`. -/
theorem testBit_zero_xor_one (c : Nat) :
    (c ^^^ 1).testBit 0 = !(c.testBit 0) := by
  rw [Nat.testBit_xor]
  have h1 : (1 : Nat).testBit 0 = true := by
    rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow_self]
  rw [h1]
  cases c.testBit 0 <;> rfl

/-- The variable index `c / 2` is unchanged by flipping the sign bit. -/
theorem div_two_xor_one (c : Nat) : (c ^^^ 1) / 2 = c / 2 := by
  rw [Nat.xor_div_two]
  have h1 : (1 : Nat) / 2 = 0 := rfl
  rw [h1, Nat.xor_zero]

/-- Complementing the literal code negates its truth value. -/
theorem litTrue_neg (v : Nat → Prop) (c : Nat) :
    litTrue v (c ^^^ 1) ↔ ¬ litTrue v c := by
  unfold litTrue
  rw [div_two_xor_one c, testBit_zero_xor_one c]
  cases hc : c.testBit 0
  · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
    rw [Classical.not_not]

/-- A single-bit mask tests true at its own index. -/
theorem litBit_testBit_self (n : Nat) : (litBit n).testBit n = true := by
  unfold litBit
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.testBit_two_pow_self

/-- A single-bit mask tests false away from its index. -/
theorem litBit_testBit_ne {n l : Nat} (h : l ≠ n) :
    (litBit n).testBit l = false := by
  unfold litBit
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.testBit_two_pow_of_ne (fun hnl => h hnl.symm)

/-- Only the index of a single-bit mask can test true. -/
theorem litBit_bound {n l : Nat} (h : (litBit n).testBit l = true) : l = n := by
  apply Classical.byContradiction
  intro hne
  have hf := litBit_testBit_ne (n := n) (l := l) hne
  rw [h] at hf
  exact Bool.noConfusion hf

/-- If the intersection mask equals the left mask, the left bits are also
present on the right. -/
theorem and_eq_left_bits {x y l : Nat} (h : (x &&& y) = x)
    (hx : x.testBit l = true) : y.testBit l = true := by
  have hb := congrArg (fun n : Nat => n.testBit l) h
  rw [Nat.testBit_and] at hb
  rw [hx] at hb
  cases hy : y.testBit l
  · simp only [hy, Bool.and_false, Bool.true_and] at hb
    exact Bool.noConfusion hb
  · rfl

/-- A RUP hint mask that reduces to a single unit literal gives both the unit
bit and the bits of the clause already contained in the falsified set. -/
theorem xor_and_unit_bits {m A c : Nat}
    (h : (m ^^^ (m &&& A)) = litBit c) :
    (∀ l, l ≠ c → m.testBit l = true → A.testBit l = true) ∧
      m.testBit c = true ∧ A.testBit c = false := by
  constructor
  · intro l hne hm
    have hb := congrArg (fun n : Nat => n.testBit l) h
    rw [Nat.testBit_xor, Nat.testBit_and] at hb
    have hlc : l ≠ c := hne
    rw [litBit_testBit_ne (n := c) (l := l) hlc] at hb
    rw [hm] at hb
    cases hA : A.testBit l
    · simp only [hA, Bool.and_false, Bool.xor_false] at hb
      exact Bool.noConfusion hb
    · rfl
  · have hb := congrArg (fun n : Nat => n.testBit c) h
    rw [Nat.testBit_xor, Nat.testBit_and, litBit_testBit_self] at hb
    cases hm : m.testBit c with
    | true =>
        cases hA : A.testBit c with
        | false => exact ⟨rfl, rfl⟩
        | true =>
            simp only [hm, hA, Bool.and_true, Bool.xor_true,
              Bool.not_true, Bool.false_eq_true] at hb
    | false =>
        cases hA : A.testBit c <;>
          simp only [hm, hA, Bool.and_true, Bool.and_false, Bool.xor_false,
            Bool.false_eq_true] at hb

/-- The complement mask has its single set bit at `c ^^^ 1`. -/
theorem negBit_testBit_self (c : Nat) : (negBit c).testBit (c ^^^ 1) = true := by
  unfold negBit
  exact litBit_testBit_self (c ^^^ 1)

/-- Away from `c ^^^ 1` the complement mask tests false. -/
theorem negBit_testBit_ne {c l : Nat} (h : l ≠ (c ^^^ 1)) :
    (negBit c).testBit l = false := by
  unfold negBit
  exact litBit_testBit_ne (n := c ^^^ 1) (l := l) h

/-- No bit of the empty mask is true. -/
theorem maskSat_zero (v : Nat → Prop) : ¬ MaskSat v 0 := by
  rintro ⟨l, hbit, _⟩
  rw [Nat.zero_testBit] at hbit
  exact Bool.noConfusion hbit

/-- The negation of `MaskSat` says every set bit is a false literal. -/
theorem not_maskSat_all_false {v : Nat → Prop} {M : Nat}
    (h : ¬ MaskSat v M) : AllFalse v M := by
  intro l hbit htrue
  exact h ⟨l, hbit, htrue⟩

/-- Reverse unit propagation preserves soundness: if all set bits of `A` are
false literals and every hint clause is satisfied, the loop cannot report a
conflict. -/
theorem rupLoop_sound {v : Nat → Prop} {A : Nat} {hs : List Hint}
    (hA : AllFalse v A)
    (hsat : ∀ h ∈ hs, MaskSat v h.mask)
    (hrun : rupLoop A hs = true) : False := by
  induction hs generalizing A with
  | nil =>
      rw [rupLoop] at hrun
      exact Bool.noConfusion hrun
  | cons h hs ih =>
      have hhead : MaskSat v h.mask := hsat h (List.Mem.head _)
      have htail : ∀ x ∈ hs, MaskSat v x.mask :=
        fun x hx => hsat x (List.Mem.tail _ hx)
      rw [rupLoop] at hrun
      by_cases htag : h.tag = 0
      · have hbeq : Nat.beq h.tag 0 = true := by
          rw [Nat.beq_eq]
          exact htag
        rw [if_pos hbeq] at hrun
        have heq : (h.mask &&& A) = h.mask := Nat.eq_of_beq_eq_true hrun
        obtain ⟨l, hbit, htrue⟩ := hhead
        exact hA l (and_eq_left_bits heq hbit) htrue
      · have hbeq : Nat.beq h.tag 0 = false := by
          cases hb : Nat.beq h.tag 0 with
          | false => rfl
          | true =>
              rw [Nat.beq_eq] at hb
              exact (htag hb).elim
        have hbeqF : ¬ (Nat.beq h.tag 0 = true) := by
          intro hb
          rw [hbeq] at hb
          exact Bool.noConfusion hb
        rw [if_neg hbeqF] at hrun
        let code := h.tag - 1
        by_cases hcond : Nat.beq (h.mask ^^^ (h.mask &&& A)) (litBit code) = true
        · rw [if_pos hcond] at hrun
          have heq : (h.mask ^^^ (h.mask &&& A)) = litBit code :=
            Nat.eq_of_beq_eq_true hcond
          have hunit := xor_and_unit_bits (m := h.mask) (A := A) (c := code) heq
          have hcodeTrue : litTrue v code := by
            obtain ⟨l, hbit, htrue⟩ := hhead
            by_cases hlc : l = code
            · rw [← hlc]
              exact htrue
            · have hAlem := hunit.1 l hlc hbit
              exact (hA l hAlem htrue).elim
          have hA' : AllFalse v (A ||| negBit code) := by
            intro l hbit htrue
            rw [Nat.testBit_or] at hbit
            cases hAl : A.testBit l
            · simp only [hAl, Bool.false_or] at hbit
              have hl : l = (code ^^^ 1) := by
                unfold negBit at hbit
                exact litBit_bound hbit
              rw [hl] at htrue
              exact (litTrue_neg v code).mp htrue hcodeTrue
            · exact hA l hAl htrue
          exact ih hA' htail hrun
        · have hcondFalse : Nat.beq (h.mask ^^^ (h.mask &&& A)) (litBit code) = false := by
            cases hb : Nat.beq (h.mask ^^^ (h.mask &&& A)) (litBit code) with
            | false => rfl
            | true => exact (hcond hb).elim
          have hcondF : ¬ (Nat.beq (h.mask ^^^ (h.mask &&& A)) (litBit code) = true) := by
            intro hb
            rw [hcondFalse] at hb
            exact Bool.noConfusion hb
          rw [if_neg hcondF] at hrun
          exact Bool.noConfusion hrun

/-- If the RUP check succeeds for a target, then every assignment satisfying
all hint clauses also satisfies the target clause. -/
theorem rupCheck_sound {v : Nat → Prop} {target : Nat} {hs : List Hint}
    (hrun : rupCheck target hs = true)
    (hsat : ∀ h ∈ hs, MaskSat v h.mask) : MaskSat v target := by
  apply Classical.byContradiction
  intro hnot
  exact rupLoop_sound (not_maskSat_all_false hnot) hsat hrun

end MaskN11
