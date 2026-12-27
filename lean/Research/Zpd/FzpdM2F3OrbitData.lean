import Research.Zpd.FzpdM2F3CertAll
import Research.Zpd.FzpdM2OrbitBridge

/-!
# Generated characteristic-three census module: G3 orbit table and representative positivity

All finite tables in this file are generated from the independently verified
JSON data in `.ultramath/smy5eg7fy/m10/.scratch/f3_orbits.json` and `.ultramath/smy5eg7fy/m10/.scratch/f3_certificates.json`.
Every Boolean certificate is proved by kernel reduction, not by an external
decision procedure.
-/

open scoped BigOperators
open Matrix Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 20000000
set_option maxRecDepth 4000000

namespace Zpd.FzpdM2.Char3Cert

open Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg3


/-- The 51 projective G3-orbit representatives over F3. -/
noncomputable def reps : Fin 51 → P3c (ZMod 3) := ![(αof cert_0.αcode), (αof cert_1.αcode), (αof cert_2.αcode), (αof cert_3.αcode), (αof cert_4.αcode), (αof cert_5.αcode), ![0, 0, 0, 1, 2, 0], (αof cert_6.αcode), (αof cert_7.αcode), (αof cert_8.αcode), (αof cert_9.αcode), (αof cert_10.αcode), (αof cert_11.αcode), (αof cert_12.αcode), (αof cert_13.αcode), (αof cert_14.αcode), (αof cert_15.αcode), ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 2, 1, 2], (αof cert_16.αcode), ![0, 1, 1, 0, 0, 1], (αof cert_17.αcode), (αof cert_18.αcode), (αof cert_19.αcode), (αof cert_20.αcode), (αof cert_21.αcode), (αof cert_22.αcode), (αof cert_23.αcode), (αof cert_24.αcode), (αof cert_25.αcode), ![0, 1, 1, 1, 2, 1], (αof cert_26.αcode), (αof cert_27.αcode), (αof cert_28.αcode), (αof cert_29.αcode), (αof cert_30.αcode), (αof cert_31.αcode), (αof cert_32.αcode), (αof cert_33.αcode), ![0, 1, 2, 1, 2, 0], (αof cert_34.αcode), ![0, 1, 2, 2, 1, 0], (αof cert_35.αcode), ![1, 1, 1, 1, 1, 1], (αof cert_36.αcode), (αof cert_37.αcode), (αof cert_38.αcode), (αof cert_39.αcode), (αof cert_40.αcode), (αof cert_41.αcode), ![1, 2, 2, 1, 1, 2]]

/-- Every rank-three representative is positive by the proved trace-zero theorem. -/
lemma positive_traceRep (i : Fin 51)
    (hT : Cplus (reps i) = 0 ∧ Cminus (reps i) = 0) (hne : reps i ≠ 0) :
    IsFZPD3 (reps i) := by
  have hchar2 : ¬ CharP (ZMod 3) 2 := not_charP2_of_charP3
  exact Zpd.FZPDM2.TraceZeroOdd.paper_prop_trace_zero_odd (ZMod 3) hchar2
    (reps i) (Zpd.FzpdM2.PositiveOdd.memT_of_cyclic_sums_eq_zero hT) hne

/-- Every one of the 51 orbit representatives is positive. -/
lemma repPositive (i : Fin 51) : IsFZPD3 (reps i) := by
  fin_cases i
  · change IsFZPD3 (αof cert_0.αcode)
    exact positive_cert_0
  · change IsFZPD3 (αof cert_1.αcode)
    exact positive_cert_1
  · change IsFZPD3 (αof cert_2.αcode)
    exact positive_cert_2
  · change IsFZPD3 (αof cert_3.αcode)
    exact positive_cert_3
  · change IsFZPD3 (αof cert_4.αcode)
    exact positive_cert_4
  · change IsFZPD3 (αof cert_5.αcode)
    exact positive_cert_5
  · exact positive_traceRep 6
      (by
        -- The two cyclic trace sums of the literal representative vanish.
        change Cplus (![0, 0, 0, 1, 2, 0] : P3c (ZMod 3)) = 0 ∧ Cminus (![0, 0, 0, 1, 2, 0] : P3c (ZMod 3)) = 0
        constructor
        · refine of_decide_eq_true ?_
          rfl
        · refine of_decide_eq_true ?_
          rfl)
      (by
        -- The literal representative has a nonzero coordinate.
        change (![0, 0, 0, 1, 2, 0] : P3c (ZMod 3)) ≠ 0
        refine of_decide_eq_false ?_
        rfl)
  · change IsFZPD3 (αof cert_6.αcode)
    exact positive_cert_6
  · change IsFZPD3 (αof cert_7.αcode)
    exact positive_cert_7
  · change IsFZPD3 (αof cert_8.αcode)
    exact positive_cert_8
  · change IsFZPD3 (αof cert_9.αcode)
    exact positive_cert_9
  · change IsFZPD3 (αof cert_10.αcode)
    exact positive_cert_10
  · change IsFZPD3 (αof cert_11.αcode)
    exact positive_cert_11
  · change IsFZPD3 (αof cert_12.αcode)
    exact positive_cert_12
  · change IsFZPD3 (αof cert_13.αcode)
    exact positive_cert_13
  · change IsFZPD3 (αof cert_14.αcode)
    exact positive_cert_14
  · change IsFZPD3 (αof cert_15.αcode)
    exact positive_cert_15
  · exact positive_traceRep 17
      (by
        -- The two cyclic trace sums of the literal representative vanish.
        change Cplus (![0, 0, 1, 1, 2, 2] : P3c (ZMod 3)) = 0 ∧ Cminus (![0, 0, 1, 1, 2, 2] : P3c (ZMod 3)) = 0
        constructor
        · refine of_decide_eq_true ?_
          rfl
        · refine of_decide_eq_true ?_
          rfl)
      (by
        -- The literal representative has a nonzero coordinate.
        change (![0, 0, 1, 1, 2, 2] : P3c (ZMod 3)) ≠ 0
        refine of_decide_eq_false ?_
        rfl)
  · exact positive_traceRep 18
      (by
        -- The two cyclic trace sums of the literal representative vanish.
        change Cplus (![0, 0, 1, 2, 1, 2] : P3c (ZMod 3)) = 0 ∧ Cminus (![0, 0, 1, 2, 1, 2] : P3c (ZMod 3)) = 0
        constructor
        · refine of_decide_eq_true ?_
          rfl
        · refine of_decide_eq_true ?_
          rfl)
      (by
        -- The literal representative has a nonzero coordinate.
        change (![0, 0, 1, 2, 1, 2] : P3c (ZMod 3)) ≠ 0
        refine of_decide_eq_false ?_
        rfl)
  · change IsFZPD3 (αof cert_16.αcode)
    exact positive_cert_16
  · exact positive_traceRep 20
      (by
        -- The two cyclic trace sums of the literal representative vanish.
        change Cplus (![0, 1, 1, 0, 0, 1] : P3c (ZMod 3)) = 0 ∧ Cminus (![0, 1, 1, 0, 0, 1] : P3c (ZMod 3)) = 0
        constructor
        · refine of_decide_eq_true ?_
          rfl
        · refine of_decide_eq_true ?_
          rfl)
      (by
        -- The literal representative has a nonzero coordinate.
        change (![0, 1, 1, 0, 0, 1] : P3c (ZMod 3)) ≠ 0
        refine of_decide_eq_false ?_
        rfl)
  · change IsFZPD3 (αof cert_17.αcode)
    exact positive_cert_17
  · change IsFZPD3 (αof cert_18.αcode)
    exact positive_cert_18
  · change IsFZPD3 (αof cert_19.αcode)
    exact positive_cert_19
  · change IsFZPD3 (αof cert_20.αcode)
    exact positive_cert_20
  · change IsFZPD3 (αof cert_21.αcode)
    exact positive_cert_21
  · change IsFZPD3 (αof cert_22.αcode)
    exact positive_cert_22
  · change IsFZPD3 (αof cert_23.αcode)
    exact positive_cert_23
  · change IsFZPD3 (αof cert_24.αcode)
    exact positive_cert_24
  · change IsFZPD3 (αof cert_25.αcode)
    exact positive_cert_25
  · exact positive_traceRep 30
      (by
        -- The two cyclic trace sums of the literal representative vanish.
        change Cplus (![0, 1, 1, 1, 2, 1] : P3c (ZMod 3)) = 0 ∧ Cminus (![0, 1, 1, 1, 2, 1] : P3c (ZMod 3)) = 0
        constructor
        · refine of_decide_eq_true ?_
          rfl
        · refine of_decide_eq_true ?_
          rfl)
      (by
        -- The literal representative has a nonzero coordinate.
        change (![0, 1, 1, 1, 2, 1] : P3c (ZMod 3)) ≠ 0
        refine of_decide_eq_false ?_
        rfl)
  · change IsFZPD3 (αof cert_26.αcode)
    exact positive_cert_26
  · change IsFZPD3 (αof cert_27.αcode)
    exact positive_cert_27
  · change IsFZPD3 (αof cert_28.αcode)
    exact positive_cert_28
  · change IsFZPD3 (αof cert_29.αcode)
    exact positive_cert_29
  · change IsFZPD3 (αof cert_30.αcode)
    exact positive_cert_30
  · change IsFZPD3 (αof cert_31.αcode)
    exact positive_cert_31
  · change IsFZPD3 (αof cert_32.αcode)
    exact positive_cert_32
  · change IsFZPD3 (αof cert_33.αcode)
    exact positive_cert_33
  · exact positive_traceRep 39
      (by
        -- The two cyclic trace sums of the literal representative vanish.
        change Cplus (![0, 1, 2, 1, 2, 0] : P3c (ZMod 3)) = 0 ∧ Cminus (![0, 1, 2, 1, 2, 0] : P3c (ZMod 3)) = 0
        constructor
        · refine of_decide_eq_true ?_
          rfl
        · refine of_decide_eq_true ?_
          rfl)
      (by
        -- The literal representative has a nonzero coordinate.
        change (![0, 1, 2, 1, 2, 0] : P3c (ZMod 3)) ≠ 0
        refine of_decide_eq_false ?_
        rfl)
  · change IsFZPD3 (αof cert_34.αcode)
    exact positive_cert_34
  · exact positive_traceRep 41
      (by
        -- The two cyclic trace sums of the literal representative vanish.
        change Cplus (![0, 1, 2, 2, 1, 0] : P3c (ZMod 3)) = 0 ∧ Cminus (![0, 1, 2, 2, 1, 0] : P3c (ZMod 3)) = 0
        constructor
        · refine of_decide_eq_true ?_
          rfl
        · refine of_decide_eq_true ?_
          rfl)
      (by
        -- The literal representative has a nonzero coordinate.
        change (![0, 1, 2, 2, 1, 0] : P3c (ZMod 3)) ≠ 0
        refine of_decide_eq_false ?_
        rfl)
  · change IsFZPD3 (αof cert_35.αcode)
    exact positive_cert_35
  · exact positive_traceRep 43
      (by
        -- The two cyclic trace sums of the literal representative vanish.
        change Cplus (![1, 1, 1, 1, 1, 1] : P3c (ZMod 3)) = 0 ∧ Cminus (![1, 1, 1, 1, 1, 1] : P3c (ZMod 3)) = 0
        constructor
        · refine of_decide_eq_true ?_
          rfl
        · refine of_decide_eq_true ?_
          rfl)
      (by
        -- The literal representative has a nonzero coordinate.
        change (![1, 1, 1, 1, 1, 1] : P3c (ZMod 3)) ≠ 0
        refine of_decide_eq_false ?_
        rfl)
  · change IsFZPD3 (αof cert_36.αcode)
    exact positive_cert_36
  · change IsFZPD3 (αof cert_37.αcode)
    exact positive_cert_37
  · change IsFZPD3 (αof cert_38.αcode)
    exact positive_cert_38
  · change IsFZPD3 (αof cert_39.αcode)
    exact positive_cert_39
  · change IsFZPD3 (αof cert_40.αcode)
    exact positive_cert_40
  · change IsFZPD3 (αof cert_41.αcode)
    exact positive_cert_41
  · exact positive_traceRep 50
      (by
        -- The two cyclic trace sums of the literal representative vanish.
        change Cplus (![1, 2, 2, 1, 1, 2] : P3c (ZMod 3)) = 0 ∧ Cminus (![1, 2, 2, 1, 1, 2] : P3c (ZMod 3)) = 0
        constructor
        · refine of_decide_eq_true ?_
          rfl
        · refine of_decide_eq_true ?_
          rfl)
      (by
        -- The literal representative has a nonzero coordinate.
        change (![1, 2, 2, 1, 1, 2] : P3c (ZMod 3)) ≠ 0
        refine of_decide_eq_false ?_
        rfl)

/-- A pointwise Boolean predicate over `Fin n` yields a true `allFin` check. -/
lemma allFin_of_forall {n : Nat} {p : Fin n → Bool} (h : ∀ i, p i = true) :
    allFin n p = true := by
  -- Induct on the range size; both recursions peel off the last index.
  induction n with
  | zero => exact rfl
  | succ n ih =>
      rw [allFin, ih (p := fun i => p i.castSucc) (fun i => h i.castSucc),
        h (Fin.last n)]
      rfl

/-- The block coordinate of a flat index in `Fin 729`. -/
def blockOf (i : Fin 729) : Fin 27 :=
  ⟨i.val / 27, Nat.div_lt_of_lt_mul (n := 27) (k := 27) i.isLt⟩

/-- The slot inside its block of a flat index in `Fin 729`. -/
def slotOf (i : Fin 729) : Fin 27 :=
  ⟨i.val % 27, Nat.mod_lt i.val (by norm_num : 0 < 27)⟩

/-- The flat index of a block/slot pair. -/
def flatIndex (b c : Fin 27) : Fin 729 :=
  ⟨27 * b.val + c.val, by
    -- Bound the block offset and the slot separately.
    have hb := b.isLt
    have hc := c.isLt
    calc
      27 * b.val + c.val < 27 * b.val + 27 := Nat.add_lt_add_left hc (27 * b.val)
      _ = 27 * (b.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ 27 * 27 := Nat.mul_le_mul_left 27 (Nat.succ_le_of_lt hb)⟩

/-- `flatIndex` inverts `blockOf` and `slotOf`. -/
lemma flatIndex_blockOf_slotOf (i : Fin 729) :
    flatIndex (blockOf i) (slotOf i) = i := by
  apply Fin.ext
  simp only [flatIndex, blockOf, slotOf]
  exact Nat.div_add_mod i.val 27

/-- All 729 coefficient vectors in nested `fin_cases` order, stored as a
27-by-27 table so that kernel lookups only traverse small blocks. -/
def vectorsTable : Fin 27 → Fin 27 → P3c (ZMod 3) :=
  ![![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 2], ![0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 2, 1], ![0, 0, 0, 0, 2, 2], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 0, 2], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 1], ![0, 0, 0, 1, 1, 2], ![0, 0, 0, 1, 2, 0], ![0, 0, 0, 1, 2, 1], ![0, 0, 0, 1, 2, 2], ![0, 0, 0, 2, 0, 0], ![0, 0, 0, 2, 0, 1], ![0, 0, 0, 2, 0, 2], ![0, 0, 0, 2, 1, 0], ![0, 0, 0, 2, 1, 1], ![0, 0, 0, 2, 1, 2], ![0, 0, 0, 2, 2, 0], ![0, 0, 0, 2, 2, 1], ![0, 0, 0, 2, 2, 2]],
  ![![0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 1], ![0, 0, 1, 0, 0, 2], ![0, 0, 1, 0, 1, 0], ![0, 0, 1, 0, 1, 1], ![0, 0, 1, 0, 1, 2], ![0, 0, 1, 0, 2, 0], ![0, 0, 1, 0, 2, 1], ![0, 0, 1, 0, 2, 2], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 1], ![0, 0, 1, 1, 0, 2], ![0, 0, 1, 1, 1, 0], ![0, 0, 1, 1, 1, 1], ![0, 0, 1, 1, 1, 2], ![0, 0, 1, 1, 2, 0], ![0, 0, 1, 1, 2, 1], ![0, 0, 1, 1, 2, 2], ![0, 0, 1, 2, 0, 0], ![0, 0, 1, 2, 0, 1], ![0, 0, 1, 2, 0, 2], ![0, 0, 1, 2, 1, 0], ![0, 0, 1, 2, 1, 1], ![0, 0, 1, 2, 1, 2], ![0, 0, 1, 2, 2, 0], ![0, 0, 1, 2, 2, 1], ![0, 0, 1, 2, 2, 2]],
  ![![0, 0, 2, 0, 0, 0], ![0, 0, 2, 0, 0, 1], ![0, 0, 2, 0, 0, 2], ![0, 0, 2, 0, 1, 0], ![0, 0, 2, 0, 1, 1], ![0, 0, 2, 0, 1, 2], ![0, 0, 2, 0, 2, 0], ![0, 0, 2, 0, 2, 1], ![0, 0, 2, 0, 2, 2], ![0, 0, 2, 1, 0, 0], ![0, 0, 2, 1, 0, 1], ![0, 0, 2, 1, 0, 2], ![0, 0, 2, 1, 1, 0], ![0, 0, 2, 1, 1, 1], ![0, 0, 2, 1, 1, 2], ![0, 0, 2, 1, 2, 0], ![0, 0, 2, 1, 2, 1], ![0, 0, 2, 1, 2, 2], ![0, 0, 2, 2, 0, 0], ![0, 0, 2, 2, 0, 1], ![0, 0, 2, 2, 0, 2], ![0, 0, 2, 2, 1, 0], ![0, 0, 2, 2, 1, 1], ![0, 0, 2, 2, 1, 2], ![0, 0, 2, 2, 2, 0], ![0, 0, 2, 2, 2, 1], ![0, 0, 2, 2, 2, 2]],
  ![![0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 2], ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 1, 1], ![0, 1, 0, 0, 1, 2], ![0, 1, 0, 0, 2, 0], ![0, 1, 0, 0, 2, 1], ![0, 1, 0, 0, 2, 2], ![0, 1, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 1], ![0, 1, 0, 1, 0, 2], ![0, 1, 0, 1, 1, 0], ![0, 1, 0, 1, 1, 1], ![0, 1, 0, 1, 1, 2], ![0, 1, 0, 1, 2, 0], ![0, 1, 0, 1, 2, 1], ![0, 1, 0, 1, 2, 2], ![0, 1, 0, 2, 0, 0], ![0, 1, 0, 2, 0, 1], ![0, 1, 0, 2, 0, 2], ![0, 1, 0, 2, 1, 0], ![0, 1, 0, 2, 1, 1], ![0, 1, 0, 2, 1, 2], ![0, 1, 0, 2, 2, 0], ![0, 1, 0, 2, 2, 1], ![0, 1, 0, 2, 2, 2]],
  ![![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 1], ![0, 1, 1, 0, 0, 2], ![0, 1, 1, 0, 1, 0], ![0, 1, 1, 0, 1, 1], ![0, 1, 1, 0, 1, 2], ![0, 1, 1, 0, 2, 0], ![0, 1, 1, 0, 2, 1], ![0, 1, 1, 0, 2, 2], ![0, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 0, 1], ![0, 1, 1, 1, 0, 2], ![0, 1, 1, 1, 1, 0], ![0, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 2], ![0, 1, 1, 1, 2, 0], ![0, 1, 1, 1, 2, 1], ![0, 1, 1, 1, 2, 2], ![0, 1, 1, 2, 0, 0], ![0, 1, 1, 2, 0, 1], ![0, 1, 1, 2, 0, 2], ![0, 1, 1, 2, 1, 0], ![0, 1, 1, 2, 1, 1], ![0, 1, 1, 2, 1, 2], ![0, 1, 1, 2, 2, 0], ![0, 1, 1, 2, 2, 1], ![0, 1, 1, 2, 2, 2]],
  ![![0, 1, 2, 0, 0, 0], ![0, 1, 2, 0, 0, 1], ![0, 1, 2, 0, 0, 2], ![0, 1, 2, 0, 1, 0], ![0, 1, 2, 0, 1, 1], ![0, 1, 2, 0, 1, 2], ![0, 1, 2, 0, 2, 0], ![0, 1, 2, 0, 2, 1], ![0, 1, 2, 0, 2, 2], ![0, 1, 2, 1, 0, 0], ![0, 1, 2, 1, 0, 1], ![0, 1, 2, 1, 0, 2], ![0, 1, 2, 1, 1, 0], ![0, 1, 2, 1, 1, 1], ![0, 1, 2, 1, 1, 2], ![0, 1, 2, 1, 2, 0], ![0, 1, 2, 1, 2, 1], ![0, 1, 2, 1, 2, 2], ![0, 1, 2, 2, 0, 0], ![0, 1, 2, 2, 0, 1], ![0, 1, 2, 2, 0, 2], ![0, 1, 2, 2, 1, 0], ![0, 1, 2, 2, 1, 1], ![0, 1, 2, 2, 1, 2], ![0, 1, 2, 2, 2, 0], ![0, 1, 2, 2, 2, 1], ![0, 1, 2, 2, 2, 2]],
  ![![0, 2, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 1], ![0, 2, 0, 0, 0, 2], ![0, 2, 0, 0, 1, 0], ![0, 2, 0, 0, 1, 1], ![0, 2, 0, 0, 1, 2], ![0, 2, 0, 0, 2, 0], ![0, 2, 0, 0, 2, 1], ![0, 2, 0, 0, 2, 2], ![0, 2, 0, 1, 0, 0], ![0, 2, 0, 1, 0, 1], ![0, 2, 0, 1, 0, 2], ![0, 2, 0, 1, 1, 0], ![0, 2, 0, 1, 1, 1], ![0, 2, 0, 1, 1, 2], ![0, 2, 0, 1, 2, 0], ![0, 2, 0, 1, 2, 1], ![0, 2, 0, 1, 2, 2], ![0, 2, 0, 2, 0, 0], ![0, 2, 0, 2, 0, 1], ![0, 2, 0, 2, 0, 2], ![0, 2, 0, 2, 1, 0], ![0, 2, 0, 2, 1, 1], ![0, 2, 0, 2, 1, 2], ![0, 2, 0, 2, 2, 0], ![0, 2, 0, 2, 2, 1], ![0, 2, 0, 2, 2, 2]],
  ![![0, 2, 1, 0, 0, 0], ![0, 2, 1, 0, 0, 1], ![0, 2, 1, 0, 0, 2], ![0, 2, 1, 0, 1, 0], ![0, 2, 1, 0, 1, 1], ![0, 2, 1, 0, 1, 2], ![0, 2, 1, 0, 2, 0], ![0, 2, 1, 0, 2, 1], ![0, 2, 1, 0, 2, 2], ![0, 2, 1, 1, 0, 0], ![0, 2, 1, 1, 0, 1], ![0, 2, 1, 1, 0, 2], ![0, 2, 1, 1, 1, 0], ![0, 2, 1, 1, 1, 1], ![0, 2, 1, 1, 1, 2], ![0, 2, 1, 1, 2, 0], ![0, 2, 1, 1, 2, 1], ![0, 2, 1, 1, 2, 2], ![0, 2, 1, 2, 0, 0], ![0, 2, 1, 2, 0, 1], ![0, 2, 1, 2, 0, 2], ![0, 2, 1, 2, 1, 0], ![0, 2, 1, 2, 1, 1], ![0, 2, 1, 2, 1, 2], ![0, 2, 1, 2, 2, 0], ![0, 2, 1, 2, 2, 1], ![0, 2, 1, 2, 2, 2]],
  ![![0, 2, 2, 0, 0, 0], ![0, 2, 2, 0, 0, 1], ![0, 2, 2, 0, 0, 2], ![0, 2, 2, 0, 1, 0], ![0, 2, 2, 0, 1, 1], ![0, 2, 2, 0, 1, 2], ![0, 2, 2, 0, 2, 0], ![0, 2, 2, 0, 2, 1], ![0, 2, 2, 0, 2, 2], ![0, 2, 2, 1, 0, 0], ![0, 2, 2, 1, 0, 1], ![0, 2, 2, 1, 0, 2], ![0, 2, 2, 1, 1, 0], ![0, 2, 2, 1, 1, 1], ![0, 2, 2, 1, 1, 2], ![0, 2, 2, 1, 2, 0], ![0, 2, 2, 1, 2, 1], ![0, 2, 2, 1, 2, 2], ![0, 2, 2, 2, 0, 0], ![0, 2, 2, 2, 0, 1], ![0, 2, 2, 2, 0, 2], ![0, 2, 2, 2, 1, 0], ![0, 2, 2, 2, 1, 1], ![0, 2, 2, 2, 1, 2], ![0, 2, 2, 2, 2, 0], ![0, 2, 2, 2, 2, 1], ![0, 2, 2, 2, 2, 2]],
  ![![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 2], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 1, 2], ![1, 0, 0, 0, 2, 0], ![1, 0, 0, 0, 2, 1], ![1, 0, 0, 0, 2, 2], ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 1], ![1, 0, 0, 1, 0, 2], ![1, 0, 0, 1, 1, 0], ![1, 0, 0, 1, 1, 1], ![1, 0, 0, 1, 1, 2], ![1, 0, 0, 1, 2, 0], ![1, 0, 0, 1, 2, 1], ![1, 0, 0, 1, 2, 2], ![1, 0, 0, 2, 0, 0], ![1, 0, 0, 2, 0, 1], ![1, 0, 0, 2, 0, 2], ![1, 0, 0, 2, 1, 0], ![1, 0, 0, 2, 1, 1], ![1, 0, 0, 2, 1, 2], ![1, 0, 0, 2, 2, 0], ![1, 0, 0, 2, 2, 1], ![1, 0, 0, 2, 2, 2]],
  ![![1, 0, 1, 0, 0, 0], ![1, 0, 1, 0, 0, 1], ![1, 0, 1, 0, 0, 2], ![1, 0, 1, 0, 1, 0], ![1, 0, 1, 0, 1, 1], ![1, 0, 1, 0, 1, 2], ![1, 0, 1, 0, 2, 0], ![1, 0, 1, 0, 2, 1], ![1, 0, 1, 0, 2, 2], ![1, 0, 1, 1, 0, 0], ![1, 0, 1, 1, 0, 1], ![1, 0, 1, 1, 0, 2], ![1, 0, 1, 1, 1, 0], ![1, 0, 1, 1, 1, 1], ![1, 0, 1, 1, 1, 2], ![1, 0, 1, 1, 2, 0], ![1, 0, 1, 1, 2, 1], ![1, 0, 1, 1, 2, 2], ![1, 0, 1, 2, 0, 0], ![1, 0, 1, 2, 0, 1], ![1, 0, 1, 2, 0, 2], ![1, 0, 1, 2, 1, 0], ![1, 0, 1, 2, 1, 1], ![1, 0, 1, 2, 1, 2], ![1, 0, 1, 2, 2, 0], ![1, 0, 1, 2, 2, 1], ![1, 0, 1, 2, 2, 2]],
  ![![1, 0, 2, 0, 0, 0], ![1, 0, 2, 0, 0, 1], ![1, 0, 2, 0, 0, 2], ![1, 0, 2, 0, 1, 0], ![1, 0, 2, 0, 1, 1], ![1, 0, 2, 0, 1, 2], ![1, 0, 2, 0, 2, 0], ![1, 0, 2, 0, 2, 1], ![1, 0, 2, 0, 2, 2], ![1, 0, 2, 1, 0, 0], ![1, 0, 2, 1, 0, 1], ![1, 0, 2, 1, 0, 2], ![1, 0, 2, 1, 1, 0], ![1, 0, 2, 1, 1, 1], ![1, 0, 2, 1, 1, 2], ![1, 0, 2, 1, 2, 0], ![1, 0, 2, 1, 2, 1], ![1, 0, 2, 1, 2, 2], ![1, 0, 2, 2, 0, 0], ![1, 0, 2, 2, 0, 1], ![1, 0, 2, 2, 0, 2], ![1, 0, 2, 2, 1, 0], ![1, 0, 2, 2, 1, 1], ![1, 0, 2, 2, 1, 2], ![1, 0, 2, 2, 2, 0], ![1, 0, 2, 2, 2, 1], ![1, 0, 2, 2, 2, 2]],
  ![![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 2], ![1, 1, 0, 0, 1, 0], ![1, 1, 0, 0, 1, 1], ![1, 1, 0, 0, 1, 2], ![1, 1, 0, 0, 2, 0], ![1, 1, 0, 0, 2, 1], ![1, 1, 0, 0, 2, 2], ![1, 1, 0, 1, 0, 0], ![1, 1, 0, 1, 0, 1], ![1, 1, 0, 1, 0, 2], ![1, 1, 0, 1, 1, 0], ![1, 1, 0, 1, 1, 1], ![1, 1, 0, 1, 1, 2], ![1, 1, 0, 1, 2, 0], ![1, 1, 0, 1, 2, 1], ![1, 1, 0, 1, 2, 2], ![1, 1, 0, 2, 0, 0], ![1, 1, 0, 2, 0, 1], ![1, 1, 0, 2, 0, 2], ![1, 1, 0, 2, 1, 0], ![1, 1, 0, 2, 1, 1], ![1, 1, 0, 2, 1, 2], ![1, 1, 0, 2, 2, 0], ![1, 1, 0, 2, 2, 1], ![1, 1, 0, 2, 2, 2]],
  ![![1, 1, 1, 0, 0, 0], ![1, 1, 1, 0, 0, 1], ![1, 1, 1, 0, 0, 2], ![1, 1, 1, 0, 1, 0], ![1, 1, 1, 0, 1, 1], ![1, 1, 1, 0, 1, 2], ![1, 1, 1, 0, 2, 0], ![1, 1, 1, 0, 2, 1], ![1, 1, 1, 0, 2, 2], ![1, 1, 1, 1, 0, 0], ![1, 1, 1, 1, 0, 1], ![1, 1, 1, 1, 0, 2], ![1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 2], ![1, 1, 1, 1, 2, 0], ![1, 1, 1, 1, 2, 1], ![1, 1, 1, 1, 2, 2], ![1, 1, 1, 2, 0, 0], ![1, 1, 1, 2, 0, 1], ![1, 1, 1, 2, 0, 2], ![1, 1, 1, 2, 1, 0], ![1, 1, 1, 2, 1, 1], ![1, 1, 1, 2, 1, 2], ![1, 1, 1, 2, 2, 0], ![1, 1, 1, 2, 2, 1], ![1, 1, 1, 2, 2, 2]],
  ![![1, 1, 2, 0, 0, 0], ![1, 1, 2, 0, 0, 1], ![1, 1, 2, 0, 0, 2], ![1, 1, 2, 0, 1, 0], ![1, 1, 2, 0, 1, 1], ![1, 1, 2, 0, 1, 2], ![1, 1, 2, 0, 2, 0], ![1, 1, 2, 0, 2, 1], ![1, 1, 2, 0, 2, 2], ![1, 1, 2, 1, 0, 0], ![1, 1, 2, 1, 0, 1], ![1, 1, 2, 1, 0, 2], ![1, 1, 2, 1, 1, 0], ![1, 1, 2, 1, 1, 1], ![1, 1, 2, 1, 1, 2], ![1, 1, 2, 1, 2, 0], ![1, 1, 2, 1, 2, 1], ![1, 1, 2, 1, 2, 2], ![1, 1, 2, 2, 0, 0], ![1, 1, 2, 2, 0, 1], ![1, 1, 2, 2, 0, 2], ![1, 1, 2, 2, 1, 0], ![1, 1, 2, 2, 1, 1], ![1, 1, 2, 2, 1, 2], ![1, 1, 2, 2, 2, 0], ![1, 1, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2]],
  ![![1, 2, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 1], ![1, 2, 0, 0, 0, 2], ![1, 2, 0, 0, 1, 0], ![1, 2, 0, 0, 1, 1], ![1, 2, 0, 0, 1, 2], ![1, 2, 0, 0, 2, 0], ![1, 2, 0, 0, 2, 1], ![1, 2, 0, 0, 2, 2], ![1, 2, 0, 1, 0, 0], ![1, 2, 0, 1, 0, 1], ![1, 2, 0, 1, 0, 2], ![1, 2, 0, 1, 1, 0], ![1, 2, 0, 1, 1, 1], ![1, 2, 0, 1, 1, 2], ![1, 2, 0, 1, 2, 0], ![1, 2, 0, 1, 2, 1], ![1, 2, 0, 1, 2, 2], ![1, 2, 0, 2, 0, 0], ![1, 2, 0, 2, 0, 1], ![1, 2, 0, 2, 0, 2], ![1, 2, 0, 2, 1, 0], ![1, 2, 0, 2, 1, 1], ![1, 2, 0, 2, 1, 2], ![1, 2, 0, 2, 2, 0], ![1, 2, 0, 2, 2, 1], ![1, 2, 0, 2, 2, 2]],
  ![![1, 2, 1, 0, 0, 0], ![1, 2, 1, 0, 0, 1], ![1, 2, 1, 0, 0, 2], ![1, 2, 1, 0, 1, 0], ![1, 2, 1, 0, 1, 1], ![1, 2, 1, 0, 1, 2], ![1, 2, 1, 0, 2, 0], ![1, 2, 1, 0, 2, 1], ![1, 2, 1, 0, 2, 2], ![1, 2, 1, 1, 0, 0], ![1, 2, 1, 1, 0, 1], ![1, 2, 1, 1, 0, 2], ![1, 2, 1, 1, 1, 0], ![1, 2, 1, 1, 1, 1], ![1, 2, 1, 1, 1, 2], ![1, 2, 1, 1, 2, 0], ![1, 2, 1, 1, 2, 1], ![1, 2, 1, 1, 2, 2], ![1, 2, 1, 2, 0, 0], ![1, 2, 1, 2, 0, 1], ![1, 2, 1, 2, 0, 2], ![1, 2, 1, 2, 1, 0], ![1, 2, 1, 2, 1, 1], ![1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 2, 0], ![1, 2, 1, 2, 2, 1], ![1, 2, 1, 2, 2, 2]],
  ![![1, 2, 2, 0, 0, 0], ![1, 2, 2, 0, 0, 1], ![1, 2, 2, 0, 0, 2], ![1, 2, 2, 0, 1, 0], ![1, 2, 2, 0, 1, 1], ![1, 2, 2, 0, 1, 2], ![1, 2, 2, 0, 2, 0], ![1, 2, 2, 0, 2, 1], ![1, 2, 2, 0, 2, 2], ![1, 2, 2, 1, 0, 0], ![1, 2, 2, 1, 0, 1], ![1, 2, 2, 1, 0, 2], ![1, 2, 2, 1, 1, 0], ![1, 2, 2, 1, 1, 1], ![1, 2, 2, 1, 1, 2], ![1, 2, 2, 1, 2, 0], ![1, 2, 2, 1, 2, 1], ![1, 2, 2, 1, 2, 2], ![1, 2, 2, 2, 0, 0], ![1, 2, 2, 2, 0, 1], ![1, 2, 2, 2, 0, 2], ![1, 2, 2, 2, 1, 0], ![1, 2, 2, 2, 1, 1], ![1, 2, 2, 2, 1, 2], ![1, 2, 2, 2, 2, 0], ![1, 2, 2, 2, 2, 1], ![1, 2, 2, 2, 2, 2]],
  ![![2, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 1], ![2, 0, 0, 0, 0, 2], ![2, 0, 0, 0, 1, 0], ![2, 0, 0, 0, 1, 1], ![2, 0, 0, 0, 1, 2], ![2, 0, 0, 0, 2, 0], ![2, 0, 0, 0, 2, 1], ![2, 0, 0, 0, 2, 2], ![2, 0, 0, 1, 0, 0], ![2, 0, 0, 1, 0, 1], ![2, 0, 0, 1, 0, 2], ![2, 0, 0, 1, 1, 0], ![2, 0, 0, 1, 1, 1], ![2, 0, 0, 1, 1, 2], ![2, 0, 0, 1, 2, 0], ![2, 0, 0, 1, 2, 1], ![2, 0, 0, 1, 2, 2], ![2, 0, 0, 2, 0, 0], ![2, 0, 0, 2, 0, 1], ![2, 0, 0, 2, 0, 2], ![2, 0, 0, 2, 1, 0], ![2, 0, 0, 2, 1, 1], ![2, 0, 0, 2, 1, 2], ![2, 0, 0, 2, 2, 0], ![2, 0, 0, 2, 2, 1], ![2, 0, 0, 2, 2, 2]],
  ![![2, 0, 1, 0, 0, 0], ![2, 0, 1, 0, 0, 1], ![2, 0, 1, 0, 0, 2], ![2, 0, 1, 0, 1, 0], ![2, 0, 1, 0, 1, 1], ![2, 0, 1, 0, 1, 2], ![2, 0, 1, 0, 2, 0], ![2, 0, 1, 0, 2, 1], ![2, 0, 1, 0, 2, 2], ![2, 0, 1, 1, 0, 0], ![2, 0, 1, 1, 0, 1], ![2, 0, 1, 1, 0, 2], ![2, 0, 1, 1, 1, 0], ![2, 0, 1, 1, 1, 1], ![2, 0, 1, 1, 1, 2], ![2, 0, 1, 1, 2, 0], ![2, 0, 1, 1, 2, 1], ![2, 0, 1, 1, 2, 2], ![2, 0, 1, 2, 0, 0], ![2, 0, 1, 2, 0, 1], ![2, 0, 1, 2, 0, 2], ![2, 0, 1, 2, 1, 0], ![2, 0, 1, 2, 1, 1], ![2, 0, 1, 2, 1, 2], ![2, 0, 1, 2, 2, 0], ![2, 0, 1, 2, 2, 1], ![2, 0, 1, 2, 2, 2]],
  ![![2, 0, 2, 0, 0, 0], ![2, 0, 2, 0, 0, 1], ![2, 0, 2, 0, 0, 2], ![2, 0, 2, 0, 1, 0], ![2, 0, 2, 0, 1, 1], ![2, 0, 2, 0, 1, 2], ![2, 0, 2, 0, 2, 0], ![2, 0, 2, 0, 2, 1], ![2, 0, 2, 0, 2, 2], ![2, 0, 2, 1, 0, 0], ![2, 0, 2, 1, 0, 1], ![2, 0, 2, 1, 0, 2], ![2, 0, 2, 1, 1, 0], ![2, 0, 2, 1, 1, 1], ![2, 0, 2, 1, 1, 2], ![2, 0, 2, 1, 2, 0], ![2, 0, 2, 1, 2, 1], ![2, 0, 2, 1, 2, 2], ![2, 0, 2, 2, 0, 0], ![2, 0, 2, 2, 0, 1], ![2, 0, 2, 2, 0, 2], ![2, 0, 2, 2, 1, 0], ![2, 0, 2, 2, 1, 1], ![2, 0, 2, 2, 1, 2], ![2, 0, 2, 2, 2, 0], ![2, 0, 2, 2, 2, 1], ![2, 0, 2, 2, 2, 2]],
  ![![2, 1, 0, 0, 0, 0], ![2, 1, 0, 0, 0, 1], ![2, 1, 0, 0, 0, 2], ![2, 1, 0, 0, 1, 0], ![2, 1, 0, 0, 1, 1], ![2, 1, 0, 0, 1, 2], ![2, 1, 0, 0, 2, 0], ![2, 1, 0, 0, 2, 1], ![2, 1, 0, 0, 2, 2], ![2, 1, 0, 1, 0, 0], ![2, 1, 0, 1, 0, 1], ![2, 1, 0, 1, 0, 2], ![2, 1, 0, 1, 1, 0], ![2, 1, 0, 1, 1, 1], ![2, 1, 0, 1, 1, 2], ![2, 1, 0, 1, 2, 0], ![2, 1, 0, 1, 2, 1], ![2, 1, 0, 1, 2, 2], ![2, 1, 0, 2, 0, 0], ![2, 1, 0, 2, 0, 1], ![2, 1, 0, 2, 0, 2], ![2, 1, 0, 2, 1, 0], ![2, 1, 0, 2, 1, 1], ![2, 1, 0, 2, 1, 2], ![2, 1, 0, 2, 2, 0], ![2, 1, 0, 2, 2, 1], ![2, 1, 0, 2, 2, 2]],
  ![![2, 1, 1, 0, 0, 0], ![2, 1, 1, 0, 0, 1], ![2, 1, 1, 0, 0, 2], ![2, 1, 1, 0, 1, 0], ![2, 1, 1, 0, 1, 1], ![2, 1, 1, 0, 1, 2], ![2, 1, 1, 0, 2, 0], ![2, 1, 1, 0, 2, 1], ![2, 1, 1, 0, 2, 2], ![2, 1, 1, 1, 0, 0], ![2, 1, 1, 1, 0, 1], ![2, 1, 1, 1, 0, 2], ![2, 1, 1, 1, 1, 0], ![2, 1, 1, 1, 1, 1], ![2, 1, 1, 1, 1, 2], ![2, 1, 1, 1, 2, 0], ![2, 1, 1, 1, 2, 1], ![2, 1, 1, 1, 2, 2], ![2, 1, 1, 2, 0, 0], ![2, 1, 1, 2, 0, 1], ![2, 1, 1, 2, 0, 2], ![2, 1, 1, 2, 1, 0], ![2, 1, 1, 2, 1, 1], ![2, 1, 1, 2, 1, 2], ![2, 1, 1, 2, 2, 0], ![2, 1, 1, 2, 2, 1], ![2, 1, 1, 2, 2, 2]],
  ![![2, 1, 2, 0, 0, 0], ![2, 1, 2, 0, 0, 1], ![2, 1, 2, 0, 0, 2], ![2, 1, 2, 0, 1, 0], ![2, 1, 2, 0, 1, 1], ![2, 1, 2, 0, 1, 2], ![2, 1, 2, 0, 2, 0], ![2, 1, 2, 0, 2, 1], ![2, 1, 2, 0, 2, 2], ![2, 1, 2, 1, 0, 0], ![2, 1, 2, 1, 0, 1], ![2, 1, 2, 1, 0, 2], ![2, 1, 2, 1, 1, 0], ![2, 1, 2, 1, 1, 1], ![2, 1, 2, 1, 1, 2], ![2, 1, 2, 1, 2, 0], ![2, 1, 2, 1, 2, 1], ![2, 1, 2, 1, 2, 2], ![2, 1, 2, 2, 0, 0], ![2, 1, 2, 2, 0, 1], ![2, 1, 2, 2, 0, 2], ![2, 1, 2, 2, 1, 0], ![2, 1, 2, 2, 1, 1], ![2, 1, 2, 2, 1, 2], ![2, 1, 2, 2, 2, 0], ![2, 1, 2, 2, 2, 1], ![2, 1, 2, 2, 2, 2]],
  ![![2, 2, 0, 0, 0, 0], ![2, 2, 0, 0, 0, 1], ![2, 2, 0, 0, 0, 2], ![2, 2, 0, 0, 1, 0], ![2, 2, 0, 0, 1, 1], ![2, 2, 0, 0, 1, 2], ![2, 2, 0, 0, 2, 0], ![2, 2, 0, 0, 2, 1], ![2, 2, 0, 0, 2, 2], ![2, 2, 0, 1, 0, 0], ![2, 2, 0, 1, 0, 1], ![2, 2, 0, 1, 0, 2], ![2, 2, 0, 1, 1, 0], ![2, 2, 0, 1, 1, 1], ![2, 2, 0, 1, 1, 2], ![2, 2, 0, 1, 2, 0], ![2, 2, 0, 1, 2, 1], ![2, 2, 0, 1, 2, 2], ![2, 2, 0, 2, 0, 0], ![2, 2, 0, 2, 0, 1], ![2, 2, 0, 2, 0, 2], ![2, 2, 0, 2, 1, 0], ![2, 2, 0, 2, 1, 1], ![2, 2, 0, 2, 1, 2], ![2, 2, 0, 2, 2, 0], ![2, 2, 0, 2, 2, 1], ![2, 2, 0, 2, 2, 2]],
  ![![2, 2, 1, 0, 0, 0], ![2, 2, 1, 0, 0, 1], ![2, 2, 1, 0, 0, 2], ![2, 2, 1, 0, 1, 0], ![2, 2, 1, 0, 1, 1], ![2, 2, 1, 0, 1, 2], ![2, 2, 1, 0, 2, 0], ![2, 2, 1, 0, 2, 1], ![2, 2, 1, 0, 2, 2], ![2, 2, 1, 1, 0, 0], ![2, 2, 1, 1, 0, 1], ![2, 2, 1, 1, 0, 2], ![2, 2, 1, 1, 1, 0], ![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 2], ![2, 2, 1, 1, 2, 0], ![2, 2, 1, 1, 2, 1], ![2, 2, 1, 1, 2, 2], ![2, 2, 1, 2, 0, 0], ![2, 2, 1, 2, 0, 1], ![2, 2, 1, 2, 0, 2], ![2, 2, 1, 2, 1, 0], ![2, 2, 1, 2, 1, 1], ![2, 2, 1, 2, 1, 2], ![2, 2, 1, 2, 2, 0], ![2, 2, 1, 2, 2, 1], ![2, 2, 1, 2, 2, 2]],
  ![![2, 2, 2, 0, 0, 0], ![2, 2, 2, 0, 0, 1], ![2, 2, 2, 0, 0, 2], ![2, 2, 2, 0, 1, 0], ![2, 2, 2, 0, 1, 1], ![2, 2, 2, 0, 1, 2], ![2, 2, 2, 0, 2, 0], ![2, 2, 2, 0, 2, 1], ![2, 2, 2, 0, 2, 2], ![2, 2, 2, 1, 0, 0], ![2, 2, 2, 1, 0, 1], ![2, 2, 2, 1, 0, 2], ![2, 2, 2, 1, 1, 0], ![2, 2, 2, 1, 1, 1], ![2, 2, 2, 1, 1, 2], ![2, 2, 2, 1, 2, 0], ![2, 2, 2, 1, 2, 1], ![2, 2, 2, 1, 2, 2], ![2, 2, 2, 2, 0, 0], ![2, 2, 2, 2, 0, 1], ![2, 2, 2, 2, 0, 2], ![2, 2, 2, 2, 1, 0], ![2, 2, 2, 2, 1, 1], ![2, 2, 2, 2, 1, 2], ![2, 2, 2, 2, 2, 0], ![2, 2, 2, 2, 2, 1], ![2, 2, 2, 2, 2, 2]]]

/-- The coefficient vector at flat index `i`. -/
def vectors (i : Fin 729) : P3c (ZMod 3) :=
  vectorsTable (blockOf i) (slotOf i)

/-- The dummy zero coefficient vector occupies flat index `0`. -/
lemma vectors_zero : vectors 0 = 0 := by
  funext k
  fin_cases k <;> rfl

/-- The representative assigned to each coefficient vector, as a 27-by-27
table. -/
def assignRepTable : Fin 27 → Fin 27 → Fin 51 :=
  ![![⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩],
  ![⟨0, by norm_num⟩, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, ⟨9, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨13, by norm_num⟩, ⟨16, by norm_num⟩, ⟨17, by norm_num⟩, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩, ⟨10, by norm_num⟩, ⟨15, by norm_num⟩, ⟨18, by norm_num⟩, ⟨12, by norm_num⟩, ⟨19, by norm_num⟩, ⟨16, by norm_num⟩],
  ![⟨0, by norm_num⟩, ⟨6, by norm_num⟩, ⟨3, by norm_num⟩, ⟨11, by norm_num⟩, ⟨13, by norm_num⟩, ⟨12, by norm_num⟩, ⟨8, by norm_num⟩, ⟨10, by norm_num⟩, ⟨9, by norm_num⟩, ⟨2, by norm_num⟩, ⟨7, by norm_num⟩, ⟨5, by norm_num⟩, ⟨12, by norm_num⟩, ⟨16, by norm_num⟩, ⟨19, by norm_num⟩, ⟨10, by norm_num⟩, ⟨18, by norm_num⟩, ⟨15, by norm_num⟩, ⟨1, by norm_num⟩, ⟨7, by norm_num⟩, ⟨4, by norm_num⟩, ⟨13, by norm_num⟩, ⟨17, by norm_num⟩, ⟨16, by norm_num⟩, ⟨9, by norm_num⟩, ⟨15, by norm_num⟩, ⟨14, by norm_num⟩],
  ![⟨0, by norm_num⟩, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨9, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨10, by norm_num⟩, ⟨15, by norm_num⟩, ⟨18, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨13, by norm_num⟩, ⟨16, by norm_num⟩, ⟨17, by norm_num⟩, ⟨12, by norm_num⟩, ⟨19, by norm_num⟩, ⟨16, by norm_num⟩],
  ![⟨3, by norm_num⟩, ⟨20, by norm_num⟩, ⟨21, by norm_num⟩, ⟨9, by norm_num⟩, ⟨22, by norm_num⟩, ⟨23, by norm_num⟩, ⟨12, by norm_num⟩, ⟨24, by norm_num⟩, ⟨25, by norm_num⟩, ⟨9, by norm_num⟩, ⟨22, by norm_num⟩, ⟨23, by norm_num⟩, ⟨26, by norm_num⟩, ⟨27, by norm_num⟩, ⟨28, by norm_num⟩, ⟨29, by norm_num⟩, ⟨30, by norm_num⟩, ⟨31, by norm_num⟩, ⟨12, by norm_num⟩, ⟨24, by norm_num⟩, ⟨25, by norm_num⟩, ⟨29, by norm_num⟩, ⟨30, by norm_num⟩, ⟨31, by norm_num⟩, ⟨32, by norm_num⟩, ⟨33, by norm_num⟩, ⟨34, by norm_num⟩],
  ![⟨6, by norm_num⟩, ⟨21, by norm_num⟩, ⟨21, by norm_num⟩, ⟨13, by norm_num⟩, ⟨35, by norm_num⟩, ⟨25, by norm_num⟩, ⟨10, by norm_num⟩, ⟨36, by norm_num⟩, ⟨23, by norm_num⟩, ⟨10, by norm_num⟩, ⟨23, by norm_num⟩, ⟨36, by norm_num⟩, ⟨29, by norm_num⟩, ⟨37, by norm_num⟩, ⟨38, by norm_num⟩, ⟨39, by norm_num⟩, ⟨40, by norm_num⟩, ⟨40, by norm_num⟩, ⟨13, by norm_num⟩, ⟨25, by norm_num⟩, ⟨35, by norm_num⟩, ⟨41, by norm_num⟩, ⟨42, by norm_num⟩, ⟨42, by norm_num⟩, ⟨29, by norm_num⟩, ⟨38, by norm_num⟩, ⟨37, by norm_num⟩],
  ![⟨0, by norm_num⟩, ⟨6, by norm_num⟩, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩, ⟨7, by norm_num⟩, ⟨5, by norm_num⟩, ⟨1, by norm_num⟩, ⟨7, by norm_num⟩, ⟨4, by norm_num⟩, ⟨11, by norm_num⟩, ⟨13, by norm_num⟩, ⟨12, by norm_num⟩, ⟨12, by norm_num⟩, ⟨16, by norm_num⟩, ⟨19, by norm_num⟩, ⟨13, by norm_num⟩, ⟨17, by norm_num⟩, ⟨16, by norm_num⟩, ⟨8, by norm_num⟩, ⟨10, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨18, by norm_num⟩, ⟨15, by norm_num⟩, ⟨9, by norm_num⟩, ⟨15, by norm_num⟩, ⟨14, by norm_num⟩],
  ![⟨6, by norm_num⟩, ⟨21, by norm_num⟩, ⟨21, by norm_num⟩, ⟨10, by norm_num⟩, ⟨23, by norm_num⟩, ⟨36, by norm_num⟩, ⟨13, by norm_num⟩, ⟨25, by norm_num⟩, ⟨35, by norm_num⟩, ⟨13, by norm_num⟩, ⟨35, by norm_num⟩, ⟨25, by norm_num⟩, ⟨29, by norm_num⟩, ⟨37, by norm_num⟩, ⟨38, by norm_num⟩, ⟨41, by norm_num⟩, ⟨42, by norm_num⟩, ⟨42, by norm_num⟩, ⟨10, by norm_num⟩, ⟨36, by norm_num⟩, ⟨23, by norm_num⟩, ⟨39, by norm_num⟩, ⟨40, by norm_num⟩, ⟨40, by norm_num⟩, ⟨29, by norm_num⟩, ⟨38, by norm_num⟩, ⟨37, by norm_num⟩],
  ![⟨3, by norm_num⟩, ⟨21, by norm_num⟩, ⟨20, by norm_num⟩, ⟨12, by norm_num⟩, ⟨25, by norm_num⟩, ⟨24, by norm_num⟩, ⟨9, by norm_num⟩, ⟨23, by norm_num⟩, ⟨22, by norm_num⟩, ⟨12, by norm_num⟩, ⟨25, by norm_num⟩, ⟨24, by norm_num⟩, ⟨32, by norm_num⟩, ⟨34, by norm_num⟩, ⟨33, by norm_num⟩, ⟨29, by norm_num⟩, ⟨31, by norm_num⟩, ⟨30, by norm_num⟩, ⟨9, by norm_num⟩, ⟨23, by norm_num⟩, ⟨22, by norm_num⟩, ⟨29, by norm_num⟩, ⟨31, by norm_num⟩, ⟨30, by norm_num⟩, ⟨26, by norm_num⟩, ⟨28, by norm_num⟩, ⟨27, by norm_num⟩],
  ![⟨0, by norm_num⟩, ⟨8, by norm_num⟩, ⟨11, by norm_num⟩, ⟨3, by norm_num⟩, ⟨9, by norm_num⟩, ⟨12, by norm_num⟩, ⟨6, by norm_num⟩, ⟨10, by norm_num⟩, ⟨13, by norm_num⟩, ⟨3, by norm_num⟩, ⟨9, by norm_num⟩, ⟨12, by norm_num⟩, ⟨20, by norm_num⟩, ⟨22, by norm_num⟩, ⟨24, by norm_num⟩, ⟨21, by norm_num⟩, ⟨23, by norm_num⟩, ⟨25, by norm_num⟩, ⟨6, by norm_num⟩, ⟨10, by norm_num⟩, ⟨13, by norm_num⟩, ⟨21, by norm_num⟩, ⟨23, by norm_num⟩, ⟨25, by norm_num⟩, ⟨21, by norm_num⟩, ⟨36, by norm_num⟩, ⟨35, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨9, by norm_num⟩, ⟨13, by norm_num⟩, ⟨9, by norm_num⟩, ⟨26, by norm_num⟩, ⟨29, by norm_num⟩, ⟨13, by norm_num⟩, ⟨29, by norm_num⟩, ⟨41, by norm_num⟩, ⟨4, by norm_num⟩, ⟨14, by norm_num⟩, ⟨16, by norm_num⟩, ⟨22, by norm_num⟩, ⟨27, by norm_num⟩, ⟨30, by norm_num⟩, ⟨35, by norm_num⟩, ⟨37, by norm_num⟩, ⟨42, by norm_num⟩, ⟨7, by norm_num⟩, ⟨15, by norm_num⟩, ⟨17, by norm_num⟩, ⟨23, by norm_num⟩, ⟨28, by norm_num⟩, ⟨31, by norm_num⟩, ⟨25, by norm_num⟩, ⟨38, by norm_num⟩, ⟨42, by norm_num⟩],
  ![⟨2, by norm_num⟩, ⟨10, by norm_num⟩, ⟨12, by norm_num⟩, ⟨12, by norm_num⟩, ⟨29, by norm_num⟩, ⟨32, by norm_num⟩, ⟨10, by norm_num⟩, ⟨39, by norm_num⟩, ⟨29, by norm_num⟩, ⟨5, by norm_num⟩, ⟨15, by norm_num⟩, ⟨19, by norm_num⟩, ⟨24, by norm_num⟩, ⟨30, by norm_num⟩, ⟨33, by norm_num⟩, ⟨36, by norm_num⟩, ⟨40, by norm_num⟩, ⟨38, by norm_num⟩, ⟨7, by norm_num⟩, ⟨18, by norm_num⟩, ⟨16, by norm_num⟩, ⟨25, by norm_num⟩, ⟨31, by norm_num⟩, ⟨34, by norm_num⟩, ⟨23, by norm_num⟩, ⟨40, by norm_num⟩, ⟨37, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨9, by norm_num⟩, ⟨13, by norm_num⟩, ⟨4, by norm_num⟩, ⟨14, by norm_num⟩, ⟨16, by norm_num⟩, ⟨7, by norm_num⟩, ⟨15, by norm_num⟩, ⟨17, by norm_num⟩, ⟨9, by norm_num⟩, ⟨26, by norm_num⟩, ⟨29, by norm_num⟩, ⟨22, by norm_num⟩, ⟨27, by norm_num⟩, ⟨30, by norm_num⟩, ⟨23, by norm_num⟩, ⟨28, by norm_num⟩, ⟨31, by norm_num⟩, ⟨13, by norm_num⟩, ⟨29, by norm_num⟩, ⟨41, by norm_num⟩, ⟨35, by norm_num⟩, ⟨37, by norm_num⟩, ⟨42, by norm_num⟩, ⟨25, by norm_num⟩, ⟨38, by norm_num⟩, ⟨42, by norm_num⟩],
  ![⟨4, by norm_num⟩, ⟨22, by norm_num⟩, ⟨35, by norm_num⟩, ⟨14, by norm_num⟩, ⟨27, by norm_num⟩, ⟨37, by norm_num⟩, ⟨16, by norm_num⟩, ⟨30, by norm_num⟩, ⟨42, by norm_num⟩, ⟨14, by norm_num⟩, ⟨27, by norm_num⟩, ⟨37, by norm_num⟩, ⟨27, by norm_num⟩, ⟨43, by norm_num⟩, ⟨44, by norm_num⟩, ⟨37, by norm_num⟩, ⟨44, by norm_num⟩, ⟨45, by norm_num⟩, ⟨16, by norm_num⟩, ⟨30, by norm_num⟩, ⟨42, by norm_num⟩, ⟨37, by norm_num⟩, ⟨44, by norm_num⟩, ⟨45, by norm_num⟩, ⟨34, by norm_num⟩, ⟨46, by norm_num⟩, ⟨47, by norm_num⟩],
  ![⟨7, by norm_num⟩, ⟨23, by norm_num⟩, ⟨25, by norm_num⟩, ⟨16, by norm_num⟩, ⟨37, by norm_num⟩, ⟨34, by norm_num⟩, ⟨18, by norm_num⟩, ⟨40, by norm_num⟩, ⟨31, by norm_num⟩, ⟨15, by norm_num⟩, ⟨28, by norm_num⟩, ⟨38, by norm_num⟩, ⟨30, by norm_num⟩, ⟨44, by norm_num⟩, ⟨46, by norm_num⟩, ⟨40, by norm_num⟩, ⟨48, by norm_num⟩, ⟨49, by norm_num⟩, ⟨17, by norm_num⟩, ⟨31, by norm_num⟩, ⟨42, by norm_num⟩, ⟨42, by norm_num⟩, ⟨45, by norm_num⟩, ⟨47, by norm_num⟩, ⟨31, by norm_num⟩, ⟨49, by norm_num⟩, ⟨45, by norm_num⟩],
  ![⟨2, by norm_num⟩, ⟨10, by norm_num⟩, ⟨12, by norm_num⟩, ⟨5, by norm_num⟩, ⟨15, by norm_num⟩, ⟨19, by norm_num⟩, ⟨7, by norm_num⟩, ⟨18, by norm_num⟩, ⟨16, by norm_num⟩, ⟨12, by norm_num⟩, ⟨29, by norm_num⟩, ⟨32, by norm_num⟩, ⟨24, by norm_num⟩, ⟨30, by norm_num⟩, ⟨33, by norm_num⟩, ⟨25, by norm_num⟩, ⟨31, by norm_num⟩, ⟨34, by norm_num⟩, ⟨10, by norm_num⟩, ⟨39, by norm_num⟩, ⟨29, by norm_num⟩, ⟨36, by norm_num⟩, ⟨40, by norm_num⟩, ⟨38, by norm_num⟩, ⟨23, by norm_num⟩, ⟨40, by norm_num⟩, ⟨37, by norm_num⟩],
  ![⟨7, by norm_num⟩, ⟨23, by norm_num⟩, ⟨25, by norm_num⟩, ⟨15, by norm_num⟩, ⟨28, by norm_num⟩, ⟨38, by norm_num⟩, ⟨17, by norm_num⟩, ⟨31, by norm_num⟩, ⟨42, by norm_num⟩, ⟨16, by norm_num⟩, ⟨37, by norm_num⟩, ⟨34, by norm_num⟩, ⟨30, by norm_num⟩, ⟨44, by norm_num⟩, ⟨46, by norm_num⟩, ⟨42, by norm_num⟩, ⟨45, by norm_num⟩, ⟨47, by norm_num⟩, ⟨18, by norm_num⟩, ⟨40, by norm_num⟩, ⟨31, by norm_num⟩, ⟨40, by norm_num⟩, ⟨48, by norm_num⟩, ⟨49, by norm_num⟩, ⟨31, by norm_num⟩, ⟨49, by norm_num⟩, ⟨45, by norm_num⟩],
  ![⟨5, by norm_num⟩, ⟨36, by norm_num⟩, ⟨24, by norm_num⟩, ⟨19, by norm_num⟩, ⟨38, by norm_num⟩, ⟨33, by norm_num⟩, ⟨15, by norm_num⟩, ⟨40, by norm_num⟩, ⟨30, by norm_num⟩, ⟨19, by norm_num⟩, ⟨38, by norm_num⟩, ⟨33, by norm_num⟩, ⟨33, by norm_num⟩, ⟨46, by norm_num⟩, ⟨50, by norm_num⟩, ⟨38, by norm_num⟩, ⟨49, by norm_num⟩, ⟨46, by norm_num⟩, ⟨15, by norm_num⟩, ⟨40, by norm_num⟩, ⟨30, by norm_num⟩, ⟨38, by norm_num⟩, ⟨49, by norm_num⟩, ⟨46, by norm_num⟩, ⟨28, by norm_num⟩, ⟨48, by norm_num⟩, ⟨44, by norm_num⟩],
  ![⟨0, by norm_num⟩, ⟨11, by norm_num⟩, ⟨8, by norm_num⟩, ⟨6, by norm_num⟩, ⟨13, by norm_num⟩, ⟨10, by norm_num⟩, ⟨3, by norm_num⟩, ⟨12, by norm_num⟩, ⟨9, by norm_num⟩, ⟨6, by norm_num⟩, ⟨13, by norm_num⟩, ⟨10, by norm_num⟩, ⟨21, by norm_num⟩, ⟨35, by norm_num⟩, ⟨36, by norm_num⟩, ⟨21, by norm_num⟩, ⟨25, by norm_num⟩, ⟨23, by norm_num⟩, ⟨3, by norm_num⟩, ⟨12, by norm_num⟩, ⟨9, by norm_num⟩, ⟨21, by norm_num⟩, ⟨25, by norm_num⟩, ⟨23, by norm_num⟩, ⟨20, by norm_num⟩, ⟨24, by norm_num⟩, ⟨22, by norm_num⟩],
  ![⟨2, by norm_num⟩, ⟨12, by norm_num⟩, ⟨10, by norm_num⟩, ⟨10, by norm_num⟩, ⟨29, by norm_num⟩, ⟨39, by norm_num⟩, ⟨12, by norm_num⟩, ⟨32, by norm_num⟩, ⟨29, by norm_num⟩, ⟨7, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨23, by norm_num⟩, ⟨37, by norm_num⟩, ⟨40, by norm_num⟩, ⟨25, by norm_num⟩, ⟨34, by norm_num⟩, ⟨31, by norm_num⟩, ⟨5, by norm_num⟩, ⟨19, by norm_num⟩, ⟨15, by norm_num⟩, ⟨36, by norm_num⟩, ⟨38, by norm_num⟩, ⟨40, by norm_num⟩, ⟨24, by norm_num⟩, ⟨33, by norm_num⟩, ⟨30, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨13, by norm_num⟩, ⟨9, by norm_num⟩, ⟨13, by norm_num⟩, ⟨41, by norm_num⟩, ⟨29, by norm_num⟩, ⟨9, by norm_num⟩, ⟨29, by norm_num⟩, ⟨26, by norm_num⟩, ⟨7, by norm_num⟩, ⟨17, by norm_num⟩, ⟨15, by norm_num⟩, ⟨25, by norm_num⟩, ⟨42, by norm_num⟩, ⟨38, by norm_num⟩, ⟨23, by norm_num⟩, ⟨31, by norm_num⟩, ⟨28, by norm_num⟩, ⟨4, by norm_num⟩, ⟨16, by norm_num⟩, ⟨14, by norm_num⟩, ⟨35, by norm_num⟩, ⟨42, by norm_num⟩, ⟨37, by norm_num⟩, ⟨22, by norm_num⟩, ⟨30, by norm_num⟩, ⟨27, by norm_num⟩],
  ![⟨2, by norm_num⟩, ⟨12, by norm_num⟩, ⟨10, by norm_num⟩, ⟨7, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨5, by norm_num⟩, ⟨19, by norm_num⟩, ⟨15, by norm_num⟩, ⟨10, by norm_num⟩, ⟨29, by norm_num⟩, ⟨39, by norm_num⟩, ⟨23, by norm_num⟩, ⟨37, by norm_num⟩, ⟨40, by norm_num⟩, ⟨36, by norm_num⟩, ⟨38, by norm_num⟩, ⟨40, by norm_num⟩, ⟨12, by norm_num⟩, ⟨32, by norm_num⟩, ⟨29, by norm_num⟩, ⟨25, by norm_num⟩, ⟨34, by norm_num⟩, ⟨31, by norm_num⟩, ⟨24, by norm_num⟩, ⟨33, by norm_num⟩, ⟨30, by norm_num⟩],
  ![⟨5, by norm_num⟩, ⟨24, by norm_num⟩, ⟨36, by norm_num⟩, ⟨15, by norm_num⟩, ⟨30, by norm_num⟩, ⟨40, by norm_num⟩, ⟨19, by norm_num⟩, ⟨33, by norm_num⟩, ⟨38, by norm_num⟩, ⟨15, by norm_num⟩, ⟨30, by norm_num⟩, ⟨40, by norm_num⟩, ⟨28, by norm_num⟩, ⟨44, by norm_num⟩, ⟨48, by norm_num⟩, ⟨38, by norm_num⟩, ⟨46, by norm_num⟩, ⟨49, by norm_num⟩, ⟨19, by norm_num⟩, ⟨33, by norm_num⟩, ⟨38, by norm_num⟩, ⟨38, by norm_num⟩, ⟨46, by norm_num⟩, ⟨49, by norm_num⟩, ⟨33, by norm_num⟩, ⟨50, by norm_num⟩, ⟨46, by norm_num⟩],
  ![⟨7, by norm_num⟩, ⟨25, by norm_num⟩, ⟨23, by norm_num⟩, ⟨17, by norm_num⟩, ⟨42, by norm_num⟩, ⟨31, by norm_num⟩, ⟨15, by norm_num⟩, ⟨38, by norm_num⟩, ⟨28, by norm_num⟩, ⟨18, by norm_num⟩, ⟨31, by norm_num⟩, ⟨40, by norm_num⟩, ⟨31, by norm_num⟩, ⟨45, by norm_num⟩, ⟨49, by norm_num⟩, ⟨40, by norm_num⟩, ⟨49, by norm_num⟩, ⟨48, by norm_num⟩, ⟨16, by norm_num⟩, ⟨34, by norm_num⟩, ⟨37, by norm_num⟩, ⟨42, by norm_num⟩, ⟨47, by norm_num⟩, ⟨45, by norm_num⟩, ⟨30, by norm_num⟩, ⟨46, by norm_num⟩, ⟨44, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨13, by norm_num⟩, ⟨9, by norm_num⟩, ⟨7, by norm_num⟩, ⟨17, by norm_num⟩, ⟨15, by norm_num⟩, ⟨4, by norm_num⟩, ⟨16, by norm_num⟩, ⟨14, by norm_num⟩, ⟨13, by norm_num⟩, ⟨41, by norm_num⟩, ⟨29, by norm_num⟩, ⟨25, by norm_num⟩, ⟨42, by norm_num⟩, ⟨38, by norm_num⟩, ⟨35, by norm_num⟩, ⟨42, by norm_num⟩, ⟨37, by norm_num⟩, ⟨9, by norm_num⟩, ⟨29, by norm_num⟩, ⟨26, by norm_num⟩, ⟨23, by norm_num⟩, ⟨31, by norm_num⟩, ⟨28, by norm_num⟩, ⟨22, by norm_num⟩, ⟨30, by norm_num⟩, ⟨27, by norm_num⟩],
  ![⟨7, by norm_num⟩, ⟨25, by norm_num⟩, ⟨23, by norm_num⟩, ⟨18, by norm_num⟩, ⟨31, by norm_num⟩, ⟨40, by norm_num⟩, ⟨16, by norm_num⟩, ⟨34, by norm_num⟩, ⟨37, by norm_num⟩, ⟨17, by norm_num⟩, ⟨42, by norm_num⟩, ⟨31, by norm_num⟩, ⟨31, by norm_num⟩, ⟨45, by norm_num⟩, ⟨49, by norm_num⟩, ⟨42, by norm_num⟩, ⟨47, by norm_num⟩, ⟨45, by norm_num⟩, ⟨15, by norm_num⟩, ⟨38, by norm_num⟩, ⟨28, by norm_num⟩, ⟨40, by norm_num⟩, ⟨49, by norm_num⟩, ⟨48, by norm_num⟩, ⟨30, by norm_num⟩, ⟨46, by norm_num⟩, ⟨44, by norm_num⟩],
  ![⟨4, by norm_num⟩, ⟨35, by norm_num⟩, ⟨22, by norm_num⟩, ⟨16, by norm_num⟩, ⟨42, by norm_num⟩, ⟨30, by norm_num⟩, ⟨14, by norm_num⟩, ⟨37, by norm_num⟩, ⟨27, by norm_num⟩, ⟨16, by norm_num⟩, ⟨42, by norm_num⟩, ⟨30, by norm_num⟩, ⟨34, by norm_num⟩, ⟨47, by norm_num⟩, ⟨46, by norm_num⟩, ⟨37, by norm_num⟩, ⟨45, by norm_num⟩, ⟨44, by norm_num⟩, ⟨14, by norm_num⟩, ⟨37, by norm_num⟩, ⟨27, by norm_num⟩, ⟨37, by norm_num⟩, ⟨45, by norm_num⟩, ⟨44, by norm_num⟩, ⟨27, by norm_num⟩, ⟨44, by norm_num⟩, ⟨43, by norm_num⟩]]

/-- The representative assigned to flat index `i`. -/
def assignRep (i : Fin 729) : Fin 51 :=
  assignRepTable (blockOf i) (slotOf i)

/-- The nonzero scale assigned to each coefficient vector, as a 27-by-27
table. -/
def assignScaleTable : Fin 27 → Fin 27 → ZMod 3 :=
  ![![1, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2],
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2],
  ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2],
  ![1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2],
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  ![1, 1, 2, 2, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 2],
  ![2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  ![2, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2],
  ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2],
  ![1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2],
  ![1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 2, 2],
  ![1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2],
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1],
  ![1, 1, 2, 1, 1, 2, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2],
  ![1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 2, 2, 2, 2],
  ![1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2],
  ![2, 2, 2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2],
  ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  ![2, 1, 2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2],
  ![2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  ![2, 1, 2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  ![1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2, 2],
  ![2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2],
  ![2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  ![2, 1, 2, 1, 1, 2, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]

/-- The nonzero scale assigned to flat index `i`. -/
def assignScale (i : Fin 729) : ZMod 3 :=
  assignScaleTable (blockOf i) (slotOf i)

/-- The `G_3` group element assigned to each coefficient vector, as a 27-by-27
table. -/
def assignGTable : Fin 27 → Fin 27 → Fin 12 :=
  ![![⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨5, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨5, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, ⟨2, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩],
  ![⟨4, by norm_num⟩, ⟨2, by norm_num⟩, ⟨9, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨9, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩],
  ![⟨4, by norm_num⟩, ⟨9, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨9, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩],
  ![⟨3, by norm_num⟩, ⟨5, by norm_num⟩, ⟨10, by norm_num⟩, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, ⟨10, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩, ⟨5, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨4, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩],
  ![⟨3, by norm_num⟩, ⟨10, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨3, by norm_num⟩, ⟨10, by norm_num⟩, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩, ⟨5, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨7, by norm_num⟩, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨3, by norm_num⟩, ⟨10, by norm_num⟩, ⟨10, by norm_num⟩, ⟨3, by norm_num⟩, ⟨10, by norm_num⟩, ⟨10, by norm_num⟩, ⟨4, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩, ⟨1, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩, ⟨5, by norm_num⟩, ⟨10, by norm_num⟩, ⟨10, by norm_num⟩, ⟨4, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩, ⟨2, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩, ⟨1, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨11, by norm_num⟩, ⟨11, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨9, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨9, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨9, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨9, by norm_num⟩],
  ![⟨11, by norm_num⟩, ⟨11, by norm_num⟩, ⟨11, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨8, by norm_num⟩, ⟨4, by norm_num⟩, ⟨11, by norm_num⟩, ⟨9, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨9, by norm_num⟩, ⟨11, by norm_num⟩, ⟨9, by norm_num⟩, ⟨11, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩],
  ![⟨6, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨3, by norm_num⟩, ⟨8, by norm_num⟩, ⟨10, by norm_num⟩, ⟨3, by norm_num⟩, ⟨10, by norm_num⟩, ⟨10, by norm_num⟩, ⟨6, by norm_num⟩, ⟨4, by norm_num⟩, ⟨10, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨10, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨10, by norm_num⟩, ⟨6, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨5, by norm_num⟩, ⟨10, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, ⟨8, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨8, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨11, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨11, by norm_num⟩, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩, ⟨7, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨11, by norm_num⟩, ⟨8, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, ⟨8, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨11, by norm_num⟩, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩],
  ![⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨3, by norm_num⟩, ⟨8, by norm_num⟩, ⟨10, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨6, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨4, by norm_num⟩, ⟨11, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨10, by norm_num⟩, ⟨6, by norm_num⟩, ⟨10, by norm_num⟩, ⟨10, by norm_num⟩],
  ![⟨6, by norm_num⟩, ⟨8, by norm_num⟩, ⟨11, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨8, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨11, by norm_num⟩, ⟨6, by norm_num⟩, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, ⟨1, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨1, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨6, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, ⟨11, by norm_num⟩, ⟨11, by norm_num⟩, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, ⟨3, by norm_num⟩, ⟨1, by norm_num⟩, ⟨8, by norm_num⟩, ⟨1, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨9, by norm_num⟩, ⟨8, by norm_num⟩, ⟨3, by norm_num⟩, ⟨10, by norm_num⟩, ⟨10, by norm_num⟩, ⟨3, by norm_num⟩, ⟨10, by norm_num⟩, ⟨10, by norm_num⟩, ⟨4, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩, ⟨1, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩, ⟨2, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩, ⟨4, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩, ⟨5, by norm_num⟩, ⟨10, by norm_num⟩, ⟨10, by norm_num⟩, ⟨1, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩],
  ![⟨11, by norm_num⟩, ⟨11, by norm_num⟩, ⟨11, by norm_num⟩, ⟨1, by norm_num⟩, ⟨8, by norm_num⟩, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨11, by norm_num⟩, ⟨11, by norm_num⟩, ⟨9, by norm_num⟩, ⟨1, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, ⟨9, by norm_num⟩, ⟨11, by norm_num⟩, ⟨1, by norm_num⟩, ⟨9, by norm_num⟩, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨11, by norm_num⟩, ⟨11, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨1, by norm_num⟩, ⟨9, by norm_num⟩, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩, ⟨1, by norm_num⟩, ⟨9, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨9, by norm_num⟩, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, ⟨9, by norm_num⟩, ⟨9, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨9, by norm_num⟩, ⟨2, by norm_num⟩],
  ![⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨3, by norm_num⟩, ⟨10, by norm_num⟩, ⟨8, by norm_num⟩, ⟨6, by norm_num⟩, ⟨11, by norm_num⟩, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, ⟨10, by norm_num⟩, ⟨10, by norm_num⟩, ⟨5, by norm_num⟩, ⟨10, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨1, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, ⟨11, by norm_num⟩, ⟨11, by norm_num⟩, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, ⟨8, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, ⟨4, by norm_num⟩, ⟨3, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩],
  ![⟨6, by norm_num⟩, ⟨11, by norm_num⟩, ⟨8, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨8, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨11, by norm_num⟩, ⟨4, by norm_num⟩, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, ⟨5, by norm_num⟩, ⟨3, by norm_num⟩],
  ![⟨6, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨3, by norm_num⟩, ⟨10, by norm_num⟩, ⟨10, by norm_num⟩, ⟨3, by norm_num⟩, ⟨10, by norm_num⟩, ⟨8, by norm_num⟩, ⟨6, by norm_num⟩, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, ⟨10, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨10, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨10, by norm_num⟩, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, ⟨10, by norm_num⟩, ⟨5, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨8, by norm_num⟩, ⟨11, by norm_num⟩, ⟨1, by norm_num⟩, ⟨8, by norm_num⟩, ⟨3, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, ⟨11, by norm_num⟩, ⟨4, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩],
  ![⟨1, by norm_num⟩, ⟨8, by norm_num⟩, ⟨8, by norm_num⟩, ⟨3, by norm_num⟩, ⟨8, by norm_num⟩, ⟨3, by norm_num⟩, ⟨1, by norm_num⟩, ⟨8, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨11, by norm_num⟩, ⟨4, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, ⟨11, by norm_num⟩, ⟨4, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨5, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩]]

/-- The group element assigned to flat index `i`. -/
def assignG (i : Fin 729) : Fin 12 :=
  assignGTable (blockOf i) (slotOf i)

/-- Kernel check that every assigned scale is nonzero, split into 27 blocks. -/
def scaleCheck : Bool :=
  allFin 27 fun b => allFin 27 fun c => decide (assignScaleTable b c ≠ 0)

/-- One block of the scale check reduces to `true` in the kernel. -/
lemma scaleBlockCheck (b : Fin 27) :
    allFin 27 (fun c => decide (assignScaleTable b c ≠ 0)) = true := by
  fin_cases b <;> rfl

lemma scaleCheck_true : scaleCheck = true :=
  allFin_of_forall scaleBlockCheck

/-- The assigned scaling factor is nonzero. -/
lemma scale_ne (i : Fin 729) : assignScale i ≠ 0 := by
  -- Read the block and slot entries of the checked table at `i`.
  have hb := allFin_spec scaleCheck_true (blockOf i)
  have hc := allFin_spec hb (slotOf i)
  exact of_decide_eq_true hc

/-- The unit associated with an assigned scale. -/
def unitFor (i : Fin 729) : (ZMod 3)ˣ := Units.mk0 (assignScale i) (scale_ne i)

/-- The group element associated with an assigned index. -/
def groupFor (i : Fin 729) : G3Paper := g3OfIndex (assignG i)

/-- Scaled computable action without packaging the scale as a unit. -/
def actScale (c : ZMod 3) (g : Fin 12) (v : P3c (ZMod 3)) : P3c (ZMod 3) :=
  c • actG3Comp (g3OfIndex g) v

/-- Nonzero coefficient vectors are exactly the non-dummy entries; split into
27 blocks for kernel reduction. -/
def nonzeroCheck : Bool :=
  allFin 27 fun b => allFin 27 fun c =>
    let i := flatIndex b c
    if i = 0 then true else decide (vectorsTable b c ≠ 0)

/-- One block of the nonzero-vector check reduces to `true` in the kernel. -/
lemma nonzeroBlockCheck (b : Fin 27) :
    allFin 27 (fun c =>
      let i := flatIndex b c
      if i = 0 then true else decide (vectorsTable b c ≠ 0)) = true := by
  fin_cases b <;> rfl

/-- The kernel check that all assigned scalings are nonzero. -/
lemma nonzeroCheck_true : nonzeroCheck = true :=
  allFin_of_forall nonzeroBlockCheck

/-- Every nonzero index represents a nonzero coefficient vector. -/
lemma vector_ne_zero (i : Fin 729) (hi : i ≠ 0) : vectors i ≠ 0 := by
  -- Read the checked entry at `i` and remove the dummy zero-vector branch.
  have hb := allFin_spec nonzeroCheck_true (blockOf i)
  have hc := allFin_spec hb (slotOf i)
  rw [flatIndex_blockOf_slotOf] at hc
  dsimp only at hc
  rw [if_neg hi] at hc
  exact of_decide_eq_true hc

/-- Kernel check of every nonzero orbit assignment, split into 27 blocks.
The check is noncomputable only because it refers to the noncomputable
representative table `reps`; it is evaluated in the kernel. -/
noncomputable def orbitCheck : Bool :=
  allFin 27 fun b => allFin 27 fun c =>
    let i := flatIndex b c
    if i = 0 then true else
      decide (actScale (assignScaleTable b c) (assignGTable b c)
        (reps (assignRepTable b c)) = vectorsTable b c)

/-- Block 0 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_0 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨0, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨0, by norm_num⟩ c)
          (assignGTable ⟨0, by norm_num⟩ c)
          (reps (assignRepTable ⟨0, by norm_num⟩ c)) =
          vectorsTable ⟨0, by norm_num⟩ c)) = true := by rfl

/-- Block 1 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_1 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨1, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨1, by norm_num⟩ c)
          (assignGTable ⟨1, by norm_num⟩ c)
          (reps (assignRepTable ⟨1, by norm_num⟩ c)) =
          vectorsTable ⟨1, by norm_num⟩ c)) = true := by rfl

/-- Block 2 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_2 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨2, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨2, by norm_num⟩ c)
          (assignGTable ⟨2, by norm_num⟩ c)
          (reps (assignRepTable ⟨2, by norm_num⟩ c)) =
          vectorsTable ⟨2, by norm_num⟩ c)) = true := by rfl

/-- Block 3 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_3 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨3, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨3, by norm_num⟩ c)
          (assignGTable ⟨3, by norm_num⟩ c)
          (reps (assignRepTable ⟨3, by norm_num⟩ c)) =
          vectorsTable ⟨3, by norm_num⟩ c)) = true := by rfl

/-- Block 4 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_4 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨4, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨4, by norm_num⟩ c)
          (assignGTable ⟨4, by norm_num⟩ c)
          (reps (assignRepTable ⟨4, by norm_num⟩ c)) =
          vectorsTable ⟨4, by norm_num⟩ c)) = true := by rfl

/-- Block 5 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_5 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨5, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨5, by norm_num⟩ c)
          (assignGTable ⟨5, by norm_num⟩ c)
          (reps (assignRepTable ⟨5, by norm_num⟩ c)) =
          vectorsTable ⟨5, by norm_num⟩ c)) = true := by rfl

/-- Block 6 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_6 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨6, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨6, by norm_num⟩ c)
          (assignGTable ⟨6, by norm_num⟩ c)
          (reps (assignRepTable ⟨6, by norm_num⟩ c)) =
          vectorsTable ⟨6, by norm_num⟩ c)) = true := by rfl

/-- Block 7 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_7 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨7, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨7, by norm_num⟩ c)
          (assignGTable ⟨7, by norm_num⟩ c)
          (reps (assignRepTable ⟨7, by norm_num⟩ c)) =
          vectorsTable ⟨7, by norm_num⟩ c)) = true := by rfl

/-- Block 8 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_8 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨8, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨8, by norm_num⟩ c)
          (assignGTable ⟨8, by norm_num⟩ c)
          (reps (assignRepTable ⟨8, by norm_num⟩ c)) =
          vectorsTable ⟨8, by norm_num⟩ c)) = true := by rfl

/-- Block 9 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_9 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨9, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨9, by norm_num⟩ c)
          (assignGTable ⟨9, by norm_num⟩ c)
          (reps (assignRepTable ⟨9, by norm_num⟩ c)) =
          vectorsTable ⟨9, by norm_num⟩ c)) = true := by rfl

/-- Block 10 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_10 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨10, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨10, by norm_num⟩ c)
          (assignGTable ⟨10, by norm_num⟩ c)
          (reps (assignRepTable ⟨10, by norm_num⟩ c)) =
          vectorsTable ⟨10, by norm_num⟩ c)) = true := by rfl

/-- Block 11 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_11 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨11, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨11, by norm_num⟩ c)
          (assignGTable ⟨11, by norm_num⟩ c)
          (reps (assignRepTable ⟨11, by norm_num⟩ c)) =
          vectorsTable ⟨11, by norm_num⟩ c)) = true := by rfl

/-- Block 12 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_12 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨12, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨12, by norm_num⟩ c)
          (assignGTable ⟨12, by norm_num⟩ c)
          (reps (assignRepTable ⟨12, by norm_num⟩ c)) =
          vectorsTable ⟨12, by norm_num⟩ c)) = true := by rfl

/-- Block 13 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_13 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨13, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨13, by norm_num⟩ c)
          (assignGTable ⟨13, by norm_num⟩ c)
          (reps (assignRepTable ⟨13, by norm_num⟩ c)) =
          vectorsTable ⟨13, by norm_num⟩ c)) = true := by rfl

/-- Block 14 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_14 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨14, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨14, by norm_num⟩ c)
          (assignGTable ⟨14, by norm_num⟩ c)
          (reps (assignRepTable ⟨14, by norm_num⟩ c)) =
          vectorsTable ⟨14, by norm_num⟩ c)) = true := by rfl

/-- Block 15 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_15 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨15, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨15, by norm_num⟩ c)
          (assignGTable ⟨15, by norm_num⟩ c)
          (reps (assignRepTable ⟨15, by norm_num⟩ c)) =
          vectorsTable ⟨15, by norm_num⟩ c)) = true := by rfl

/-- Block 16 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_16 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨16, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨16, by norm_num⟩ c)
          (assignGTable ⟨16, by norm_num⟩ c)
          (reps (assignRepTable ⟨16, by norm_num⟩ c)) =
          vectorsTable ⟨16, by norm_num⟩ c)) = true := by rfl

/-- Block 17 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_17 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨17, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨17, by norm_num⟩ c)
          (assignGTable ⟨17, by norm_num⟩ c)
          (reps (assignRepTable ⟨17, by norm_num⟩ c)) =
          vectorsTable ⟨17, by norm_num⟩ c)) = true := by rfl

/-- Block 18 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_18 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨18, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨18, by norm_num⟩ c)
          (assignGTable ⟨18, by norm_num⟩ c)
          (reps (assignRepTable ⟨18, by norm_num⟩ c)) =
          vectorsTable ⟨18, by norm_num⟩ c)) = true := by rfl

/-- Block 19 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_19 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨19, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨19, by norm_num⟩ c)
          (assignGTable ⟨19, by norm_num⟩ c)
          (reps (assignRepTable ⟨19, by norm_num⟩ c)) =
          vectorsTable ⟨19, by norm_num⟩ c)) = true := by rfl

/-- Block 20 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_20 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨20, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨20, by norm_num⟩ c)
          (assignGTable ⟨20, by norm_num⟩ c)
          (reps (assignRepTable ⟨20, by norm_num⟩ c)) =
          vectorsTable ⟨20, by norm_num⟩ c)) = true := by rfl

/-- Block 21 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_21 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨21, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨21, by norm_num⟩ c)
          (assignGTable ⟨21, by norm_num⟩ c)
          (reps (assignRepTable ⟨21, by norm_num⟩ c)) =
          vectorsTable ⟨21, by norm_num⟩ c)) = true := by rfl

/-- Block 22 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_22 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨22, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨22, by norm_num⟩ c)
          (assignGTable ⟨22, by norm_num⟩ c)
          (reps (assignRepTable ⟨22, by norm_num⟩ c)) =
          vectorsTable ⟨22, by norm_num⟩ c)) = true := by rfl

/-- Block 23 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_23 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨23, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨23, by norm_num⟩ c)
          (assignGTable ⟨23, by norm_num⟩ c)
          (reps (assignRepTable ⟨23, by norm_num⟩ c)) =
          vectorsTable ⟨23, by norm_num⟩ c)) = true := by rfl

/-- Block 24 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_24 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨24, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨24, by norm_num⟩ c)
          (assignGTable ⟨24, by norm_num⟩ c)
          (reps (assignRepTable ⟨24, by norm_num⟩ c)) =
          vectorsTable ⟨24, by norm_num⟩ c)) = true := by rfl

/-- Block 25 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_25 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨25, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨25, by norm_num⟩ c)
          (assignGTable ⟨25, by norm_num⟩ c)
          (reps (assignRepTable ⟨25, by norm_num⟩ c)) =
          vectorsTable ⟨25, by norm_num⟩ c)) = true := by rfl

/-- Block 26 of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck_26 :
    allFin 27 (fun c =>
      let i := flatIndex ⟨26, by norm_num⟩ c
      if i = 0 then true else
        decide (actScale (assignScaleTable ⟨26, by norm_num⟩ c)
          (assignGTable ⟨26, by norm_num⟩ c)
          (reps (assignRepTable ⟨26, by norm_num⟩ c)) =
          vectorsTable ⟨26, by norm_num⟩ c)) = true := by rfl

/-- One block of the orbit-assignment check reduces to `true` in the kernel. -/
lemma orbitBlockCheck (b : Fin 27) :
    allFin 27 (fun c =>
      let i := flatIndex b c
      if i = 0 then true else
        decide (actScale (assignScaleTable b c) (assignGTable b c)
          (reps (assignRepTable b c)) = vectorsTable b c)) = true := by
  fin_cases b
  · exact orbitBlockCheck_0
  · exact orbitBlockCheck_1
  · exact orbitBlockCheck_2
  · exact orbitBlockCheck_3
  · exact orbitBlockCheck_4
  · exact orbitBlockCheck_5
  · exact orbitBlockCheck_6
  · exact orbitBlockCheck_7
  · exact orbitBlockCheck_8
  · exact orbitBlockCheck_9
  · exact orbitBlockCheck_10
  · exact orbitBlockCheck_11
  · exact orbitBlockCheck_12
  · exact orbitBlockCheck_13
  · exact orbitBlockCheck_14
  · exact orbitBlockCheck_15
  · exact orbitBlockCheck_16
  · exact orbitBlockCheck_17
  · exact orbitBlockCheck_18
  · exact orbitBlockCheck_19
  · exact orbitBlockCheck_20
  · exact orbitBlockCheck_21
  · exact orbitBlockCheck_22
  · exact orbitBlockCheck_23
  · exact orbitBlockCheck_24
  · exact orbitBlockCheck_25
  · exact orbitBlockCheck_26

/-- The kernel check that every vector lies in its assigned orbit. -/
lemma orbitCheck_true : orbitCheck = true :=
  allFin_of_forall orbitBlockCheck

/-- The computable scaled action underlying one orbit assignment. -/
lemma orbit_eq (i : Fin 729) (hi : vectors i ≠ 0) :
    actScale (assignScale i) (assignG i) (reps (assignRep i)) = vectors i := by
  -- The zero index carries the zero vector, so a nonzero vector has `i ≠ 0`.
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0] at hi
    exact hi vectors_zero
  -- Read the checked orbit entry at `i` and remove the zero-index branch.
  have hb := allFin_spec orbitCheck_true (blockOf i)
  have hc := allFin_spec hb (slotOf i)
  rw [flatIndex_blockOf_slotOf] at hc
  dsimp only at hc
  rw [if_neg hi0] at hc
  exact of_decide_eq_true hc

/-- Each nonzero vector is in the G3 orbit of its assigned representative. -/
lemma orbitRelation (i : Fin 729) (hi : vectors i ≠ 0) :
    SameG3OrbitPaper (vectors i) (reps (assignRep i)) := by
  have hcomp := orbit_eq i hi
  have hfullComp : actFullComp (unitFor i, groupFor i) (reps (assignRep i)) = vectors i := by
    change ((unitFor i : ZMod 3) • actG3Comp (groupFor i) (reps (assignRep i))) = vectors i
    exact hcomp
  have hfull : actFull (unitFor i, groupFor i) (reps (assignRep i)) = vectors i := by
    simpa only [actFull, actFullComp, actG3Comp_eq] using hfullComp
  rw [← hfull]
  exact eqvGen_actFull (unitFor i, groupFor i) (reps (assignRep i))

/-- Positivity transports from the representative to every nonzero vector. -/
lemma positive_nonzero (i : Fin 729) (hi : i ≠ 0) : IsFZPD3 (vectors i) := by
  apply (Zpd.FzpdM2.G3Invariance.isFZPD3_of_sameG3Orbit
    (orbitRelation i (vector_ne_zero i hi))).mpr
  exact repPositive (assignRep i)

#print axioms Zpd.FzpdM2.Char3Cert.reps
#print axioms Zpd.FzpdM2.Char3Cert.repPositive
#print axioms Zpd.FzpdM2.Char3Cert.orbitCheck_true
#print axioms Zpd.FzpdM2.Char3Cert.orbitRelation
#print axioms Zpd.FzpdM2.Char3Cert.positive_nonzero

end Zpd.FzpdM2.Char3Cert
