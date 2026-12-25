import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Data.Nat.Bitwise
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

lrat_proof zeroW_unsat (include_str "z_W_1.cnf") (include_str "z_W_1.cnf.lrat")

namespace S1ZeroData

/-! ### CNF generator (matches `z_W_1.cnf`) -/

-- coreBases, coreElls as in GenZero.lean
def coreBases : List (List Nat) := [
  [1, 16, 256, 4096, 65536],
  [8192, 65536, 131072, 18, 288, 4608],
  [3, 48, 768, 12288, 196608],
  [65536, 1040, 16640, 266240, 4161],
  [1024, 8192, 16384, 131072, 262144, 36, 576],
  [6, 96, 1536, 24576, 393216],
  [327680, 37, 592, 9472, 151552],
  [65536, 129, 2064, 33024, 528384],
  [9, 144, 2304, 36864, 589824],
  [8192, 131072, 589824, 146, 2336, 37376],
  [128, 1024, 2048, 16384, 32768, 262144, 524288, 72],
  [1024, 16384, 262144, 32772, 524352],
  [12, 192, 3072, 49152, 786432],
  [128, 2048, 32768, 524288, 327688],
  [40960, 655360, 16544, 264704, 263178]
]

def coreElls : List Nat :=
  [1, 2, 1, 1, 4, 2, 1, 1, 1, 2, 8, 4, 4, 8, 2]

def litVars (mask : Nat) : List Int :=
  (List.range 40).filterMap (fun j =>
    if mask.testBit j then some (Int.ofNat (j + 1)) else none)

def xor4 (a b z : Int) : List (List Int) :=
  [[-a, -b, -z], [a, b, -z], [a, -b, z], [-a, b, z]]

def encodeChain (sel : Int) (rhs : Bool) (cur : Int) :
    List Int → Nat → List (List Int) × Nat
  | [], v => ([if rhs then [-sel, cur] else [-sel, -cur]], v)
  | l :: ls, v =>
      let z : Int := Int.ofNat (v + 1)
      let rest := encodeChain sel rhs z ls (v + 1)
      (xor4 cur l z ++ rest.1, rest.2)

def encodeEq (sel : Int) (mask : Nat) (rhs : Bool) (v : Nat) :
    List (List Int) × Nat :=
  match litVars mask with
  | [] => (if rhs then [[-sel]] else [], v)
  | [x] => ((if rhs then [[-sel, x]] else [[-sel, -x]]), v)
  | x :: xs => encodeChain sel rhs x xs v

def parityMask (a b : Nat) : Bool :=
  (List.range 20).foldl (fun (acc : Bool) (j : Nat) =>
    acc != (a.testBit j && b.testBit j)) false

def optMask (kind : Nat) (b : Nat) : Nat :=
  if kind = 0 then b else if kind = 1 then (b <<< 20) else (b ||| (b <<< 20))

def optRhs (kind : Nat) (ell : Nat) (b : Nat) : Bool :=
  if kind = 2 then parityMask ell b else false

def encodeOpt (sel : Int) : List Nat → Nat → Nat → Nat → List (List Int) × Nat
  | [], _, _, v => ([], v)
  | b :: bs, kind, ell, v =>
      let r := encodeEq sel (optMask kind b) (optRhs kind ell b) v
      let rest := encodeOpt sel bs kind ell r.2
      (r.1 ++ rest.1, rest.2)

def encodePlane (v : Nat) (B : List Nat) (ell : Nat) :
    List (List Int) × Nat :=
  let s0 : Int := Int.ofNat (v + 1)
  let s1 : Int := Int.ofNat (v + 2)
  let s2 : Int := Int.ofNat (v + 3)
  let v0 := v + 3
  let o0 := encodeOpt s0 B 0 ell v0
  let o1 := encodeOpt s1 B 1 ell o0.2
  let o2 := encodeOpt s2 B 2 ell o1.2
  ([[s0, s1, s2]] ++ o0.1 ++ o1.1 ++ o2.1, o2.2)

def genClausesAux : List (List Nat) → List Nat → Nat → List (List Int) × Nat
  | [], [], v => ([], v)
  | B :: Bs, e :: es, v =>
      let p := encodePlane v B e
      let rest := genClausesAux Bs es p.2
      (p.1 ++ rest.1, rest.2)
  | _, _, v => ([], v)

def uClause : List Int := (List.range 20).map (fun i => Int.ofNat (i + 1))
def vClause : List Int := (List.range 20).map (fun i => Int.ofNat (i + 21))
def dClause : List Int := (List.range 20).map (fun i => Int.ofNat (i + 41))
def xorClauses : List (List Int) :=
  (List.range 20).flatMap (fun i =>
    let a : Int := Int.ofNat (i + 1)
    let b : Int := Int.ofNat (i + 21)
    let z : Int := Int.ofNat (i + 41)
    xor4 a b z)
def prefixClauses : List (List Int) := [uClause, vClause] ++ xorClauses ++ [dClause]

def genClauses : List (List Int) :=
  prefixClauses ++ (genClausesAux coreBases coreElls 60).1

def genVars : Nat := (genClausesAux coreBases coreElls 60).2

/-! ### Boolean evaluation of clauses -/

def litTrue (vals : List Bool) (x : Int) : Bool :=
  if x > 0 then vals.getD (x.toNat - 1) false
  else !(vals.getD ((-x).toNat - 1) false)

def clauseOK (vals : List Bool) (c : List Int) : Bool :=
  c.any (litTrue vals)

def clausesOK (vals : List Bool) (cs : List (List Int)) : Bool :=
  cs.all (clauseOK vals)

/-! ### Assignment values matching the generator -/

def baseVals (u v : Nat) : List Bool :=
  (((List.range 20).map (fun i => u.testBit i)) ++
    ((List.range 20).map (fun i => v.testBit i))) ++
    ((List.range 20).map (fun i => u.testBit i != v.testBit i))

def chainVals (vals : List Bool) (curVal : Bool) : List Int → List Bool
  | [] => []
  | l :: ls =>
      let z := curVal != litTrue vals l
      z :: chainVals vals z ls

def eqVals (vals : List Bool) (mask : Nat) : List Bool :=
  match litVars mask with
  | [] => []
  | [x] => []
  | x :: xs => chainVals vals (litTrue vals x) xs

def optVals (vals : List Bool) : List Nat → Nat → List Bool
  | [], _ => vals
  | b :: bs, kind =>
      optVals (vals ++ eqVals vals (optMask kind b)) bs kind

def planeVals (vals : List Bool) (k : Nat) (B : List Nat) : List Bool :=
  let vals1 := vals ++ [k == 0, k == 1, k == 2]
  let vals2 := optVals vals1 B 0
  let vals3 := optVals vals2 B 1
  optVals vals3 B 2

def buildValsAux : List (List Nat) → List Nat → List Bool → List Bool
  | B :: Bs, k :: ks, vals =>
      let vals' := planeVals vals k B
      buildValsAux Bs ks vals'
  | _, _, vals => vals

def buildVals (u v : Nat) (choices : List Nat) : List Bool :=
  buildValsAux coreBases choices (baseVals u v)

/-! ### Basic list/assignment lemmas -/

theorem getD_append_left {α : Type} [Inhabited α] {l l' : List α} {i : Nat} {d : α}
    (h : i < l.length) : (l ++ l').getD i d = l.getD i d := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons a as ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [List.cons_append, List.getD]
          exact ih (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using h)

theorem litTrue_append_of_bound {vals extra : List Bool} {x : Int}
    (h : (if x > 0 then x.toNat - 1 else (-x).toNat - 1) < vals.length) :
    litTrue (vals ++ extra) x = litTrue vals x := by
  unfold litTrue
  by_cases hx : x > 0
  · simp only [if_pos hx] at h ⊢
    rw [getD_append_left h]
  · simp only [if_neg hx] at h ⊢
    rw [getD_append_left h]

theorem clauseOK_append_of_bounds {vals extra : List Bool} {c : List Int}
    (h : ∀ x ∈ c, (if x > 0 then x.toNat - 1 else (-x).toNat - 1) < vals.length) :
    clauseOK (vals ++ extra) c = clauseOK vals c := by
  unfold clauseOK
  induction c with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.any_cons]
      rw [litTrue_append_of_bound (h x (by simp only [List.mem_cons, true_or]))]
      rw [ih (fun y hy => h y (by simp only [List.mem_cons]; exact Or.inr hy))]

theorem litVars_bound {mask : Nat} {x : Int} (hx : x ∈ litVars mask) :
    x > 0 ∧ x.toNat - 1 < 40 := by
  unfold litVars at hx
  rw [List.mem_filterMap] at hx
  rcases hx with ⟨j, hj, hxj⟩
  have hj' : j < 40 := List.mem_range.mp hj
  by_cases hbit : mask.testBit j = true
  · simp only [hbit, if_true, Option.some.injEq] at hxj
    subst hxj
    constructor
    · exact Int.natCast_pos.mpr (Nat.succ_pos j)
    · have hto : (Int.ofNat (j + 1)).toNat = j + 1 := rfl
      rw [hto]
      have hsub : j + 1 - 1 = j := Nat.succ_sub_one j
      rw [hsub]
      exact hj'
  · simp only [hbit, Bool.false_eq_true, if_false] at hxj
    contradiction


theorem getD_append_mid {α : Type} [Inhabited α] (l₁ l₂ : List α) (d : α) :
    ∀ {i : Nat}, l₁.length ≤ i → i < l₁.length + l₂.length →
      (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  induction l₁ with
  | nil => intro i _ _; simp only [List.nil_append, List.length_nil, Nat.sub_zero]
  | cons a as ih =>
      intro i h₁ h₂
      cases i with
      | zero => exact absurd h₁ (Nat.not_le.mpr (Nat.succ_pos as.length))
      | succ i =>
          simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
          have h₁' : as.length ≤ i := Nat.le_of_succ_le_succ h₁
          have h₂'' : i + 1 < (as.length + l₂.length) + 1 := by
            have hh := h₂
            simp only [List.length_cons] at hh
            rw [Nat.add_right_comm as.length 1 l₂.length] at hh
            exact hh
          have h₂' : i < as.length + l₂.length := Nat.lt_of_succ_lt_succ h₂''
          have hsub : i + 1 - (as.length + 1) = i - as.length := Nat.succ_sub_succ i as.length
          rw [hsub]
          exact ih h₁' h₂'

theorem getD_map_range {α : Type} [Inhabited α] (f : Nat → α) (d : α) :
    ∀ (n i : Nat), i < n → ((List.range n).map f).getD i d = f i := by
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
      intro i hi
      rw [List.range_succ, List.map_append, List.map_singleton]
      by_cases h : i < n
      · rw [getD_append_left (l := (List.range n).map f)
          (by simp only [List.length_map, List.length_range]; exact h)]
        exact ih i h
      · have hieq : i = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.le_of_not_lt h)
        rw [hieq]
        rw [getD_append_mid ((List.range n).map f) [f n] d
          (by simp only [List.length_map, List.length_range]; exact Nat.le_refl n)
          (by simp only [List.length_map, List.length_range, List.length_singleton]; exact Nat.lt_succ_self n)]
        simp only [List.length_map, List.length_range, Nat.sub_self, List.getD_cons_zero]

theorem baseVals_length (u v : Nat) : (baseVals u v).length = 60 := by
  simp only [baseVals, List.length_append, List.length_map, List.length_range]


theorem baseVals_getD_lt20 (u v : Nat) {i : Nat} (hi : i < 20) :
    (baseVals u v).getD i false = u.testBit i := by
  unfold baseVals
  have hlenU : ((List.range 20).map (fun i => u.testBit i)).length = 20 := by
    simp only [List.length_map, List.length_range]
  have hlenV : ((List.range 20).map (fun i => v.testBit i)).length = 20 := by
    simp only [List.length_map, List.length_range]
  rw [getD_append_left (l := ((List.range 20).map (fun i => u.testBit i)) ++
      ((List.range 20).map (fun i => v.testBit i)))
    (by simp only [List.length_append, hlenU, hlenV]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right 20 20))]
  rw [getD_append_left (l := (List.range 20).map (fun i => u.testBit i))
    (by simpa only [hlenU] using hi)]
  exact getD_map_range _ false 20 i hi

theorem baseVals_getD_lt40 (u v : Nat) {i : Nat} (hi20 : 20 ≤ i) (hi40 : i < 40) :
    (baseVals u v).getD i false = v.testBit (i - 20) := by
  unfold baseVals
  have hlenU : ((List.range 20).map (fun i => u.testBit i)).length = 20 := by
    simp only [List.length_map, List.length_range]
  have hlenV : ((List.range 20).map (fun i => v.testBit i)).length = 20 := by
    simp only [List.length_map, List.length_range]
  rw [getD_append_left (l := ((List.range 20).map (fun i => u.testBit i)) ++
      ((List.range 20).map (fun i => v.testBit i)))
    (by simp only [List.length_append, hlenU, hlenV]; exact hi40)]
  rw [getD_append_mid ((List.range 20).map (fun i => u.testBit i))
    ((List.range 20).map (fun i => v.testBit i)) false
    (by simpa only [hlenU] using hi20)
    (by simpa only [hlenU, hlenV] using hi40)]
  rw [hlenU]
  exact getD_map_range _ false 20 (i - 20) (by
    have := hi40
    exact Nat.sub_lt_left_of_lt_add hi20 (by simpa only [Nat.add_comm] using hi40))

theorem litTrue_base_pos (u v : Nat) {j : Nat} (hj : j < 40) :
    litTrue (baseVals u v) (Int.ofNat (j + 1)) =
      if j < 20 then u.testBit j else v.testBit (j - 20) := by
  unfold litTrue
  have hxpos : (0 : Int) < Int.ofNat (j + 1) := Int.natCast_pos.mpr (Nat.succ_pos j)
  rw [if_pos hxpos]
  have hidx : (Int.ofNat (j + 1)).toNat - 1 = j := by
    change (j + 1) - 1 = j
    exact Nat.succ_sub_one j
  rw [hidx]
  by_cases h20 : j < 20
  · rw [if_pos h20]
    exact baseVals_getD_lt20 u v h20
  · rw [if_neg h20]
    exact baseVals_getD_lt40 u v (Nat.le_of_not_lt h20) hj


def xorFold (vals : List Bool) (xs : List Int) : Bool :=
  xs.foldl (fun acc x => acc != litTrue vals x) false

theorem foldl_litVars (vals : List Bool) (g : Nat → Bool)
    (rs : List Nat) (mask : Nat) (acc : Bool)
    (hg : ∀ j, j ∈ rs → litTrue vals (Int.ofNat (j + 1)) = g j) :
    (rs.filterMap (fun j =>
        if mask.testBit j then some (Int.ofNat (j + 1)) else none)).foldl
        (fun a x => a != litTrue vals x) acc
      = rs.foldl (fun a j => a != (mask.testBit j && g j)) acc := by
  induction rs generalizing acc with
  | nil => rfl
  | cons j js ih =>
      have hgj : litTrue vals (Int.ofNat (j + 1)) = g j := hg j (by simp only [List.mem_cons, true_or])
      have htail : ∀ k, k ∈ js → litTrue vals (Int.ofNat (k + 1)) = g k :=
        fun k hk => hg k (by simp only [List.mem_cons]; exact Or.inr hk)
      by_cases hbit : mask.testBit j = true
      · simp only [List.filterMap_cons, hbit, if_true, List.foldl_cons, hgj, Bool.true_and]
        exact ih (acc != g j) htail
      · have hbf : mask.testBit j = false := Bool.eq_false_iff.mpr hbit
        simp only [List.filterMap_cons, hbf, Bool.false_eq_true, if_false, List.foldl_cons,
          Bool.false_and, Bool.bne_false]
        exact ih acc htail

theorem xorFold_litVars (vals : List Bool) (mask : Nat) (g : Nat → Bool)
    (hg : ∀ j, j < 40 → litTrue vals (Int.ofNat (j + 1)) = g j) :
    xorFold vals (litVars mask) =
      (List.range 40).foldl (fun acc j => acc != (mask.testBit j && g j)) false := by
  unfold xorFold litVars
  exact foldl_litVars vals g (List.range 40) mask false
    (fun j hj => hg j (List.mem_range.mp hj))



theorem getD_append_right_zero {α : Type} [Inhabited α] {l : List α} {a : α} {rest : List α}
    (d : α) : (l ++ (a :: rest)).getD l.length d = a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
      exact ih

theorem litTrue_append_self_index (vals : List Bool) (a : Bool) (rest : List Bool) :
    litTrue (vals ++ (a :: rest)) (Int.ofNat (vals.length + 1)) = a := by
  unfold litTrue
  have hxpos : (0 : Int) < Int.ofNat (vals.length + 1) :=
    Int.natCast_pos.mpr (Nat.succ_pos vals.length)
  rw [if_pos hxpos]
  have hidx : (Int.ofNat (vals.length + 1)).toNat - 1 = vals.length := by
    change (vals.length + 1) - 1 = vals.length
    exact Nat.succ_sub_one vals.length
  rw [hidx]
  exact getD_append_right_zero false

theorem litTrue_neg_pos (vals : List Bool) {x : Int} (hx : 0 < x) :
    litTrue vals (-x) = !(litTrue vals x) := by
  unfold litTrue
  rw [if_pos hx]
  have hneg : ¬ (0 < -x) := by
    rw [Int.neg_pos]
    exact Int.not_lt.mpr (Int.le_of_lt hx)
  rw [if_neg hneg]
  rw [Int.neg_neg]

theorem xor4_clauseOK (vals : List Bool) (a b z : Int)
    (ha : 0 < a) (hb : 0 < b) (hzpos : 0 < z)
    (hz : litTrue vals z = (litTrue vals a != litTrue vals b)) :
    (xor4 a b z).all (clauseOK vals) = true := by
  have hna : litTrue vals (-a) = !(litTrue vals a) := litTrue_neg_pos vals ha
  have hnb : litTrue vals (-b) = !(litTrue vals b) := litTrue_neg_pos vals hb
  have hnz : litTrue vals (-z) = !(litTrue vals z) := litTrue_neg_pos vals hzpos
  cases hA : litTrue vals a <;> cases hB : litTrue vals b <;>
    simp only [xor4, clauseOK, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
      Bool.and_true, Bool.or_false, hA, hB, hz, hna, hnb, hnz,
      Bool.not_false, Bool.not_true, Bool.bne_false, Bool.bne_true,
      Bool.false_or, Bool.true_or, Bool.or_true, Bool.or_false,
      Bool.and_true, Bool.and_false, Bool.false_and]


def PosBound (vals : List Bool) (x : Int) : Prop :=
  0 < x ∧ x.toNat - 1 < vals.length

theorem litTrue_append_of_posBound {vals extra : List Bool} {x : Int}
    (h : PosBound vals x) : litTrue (vals ++ extra) x = litTrue vals x := by
  unfold litTrue
  have hx := h.1
  rw [if_pos hx, if_pos hx]
  rw [getD_append_left h.2]

theorem PosBound_mono_append {vals extra : List Bool} {x : Int}
    (h : PosBound vals x) : PosBound (vals ++ extra) x := by
  refine ⟨h.1, ?_⟩
  rw [List.length_append]
  exact Nat.lt_of_lt_of_le h.2 (Nat.le_add_right vals.length extra.length)

theorem PosBound_ofNat_new (vals : List Bool) (a : Bool) (rest : List Bool) :
    PosBound (vals ++ (a :: rest)) (Int.ofNat (vals.length + 1)) := by
  constructor
  · exact Int.natCast_pos.mpr (Nat.succ_pos vals.length)
  · have hto : (Int.ofNat (vals.length + 1)).toNat = vals.length + 1 := rfl
    rw [hto]
    have hsub : vals.length + 1 - 1 = vals.length := Nat.succ_sub_one vals.length
    rw [hsub]
    rw [List.length_append, List.length_cons]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos rest.length)

theorem xorFold_congr (vals vals' : List Bool) {xs : List Int}
    (h : ∀ x, x ∈ xs → litTrue vals x = litTrue vals' x) (acc : Bool) :
    xs.foldl (fun a x => a != litTrue vals x) acc =
      xs.foldl (fun a x => a != litTrue vals' x) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x (by simp only [List.mem_cons, true_or])
      rw [List.foldl_cons, List.foldl_cons, hx]
      exact ih (fun y hy => h y (by simp only [List.mem_cons]; exact Or.inr hy)) _

def xorAll (vals : List Bool) (cur : Int) (ls : List Int) : Bool :=
  ls.foldl (fun acc x => acc != litTrue vals x) (litTrue vals cur)

theorem xorAll_congr {vals vals' : List Bool} {cur : Int} {ls : List Int}
    (hcur : litTrue vals cur = litTrue vals' cur)
    (h : ∀ x, x ∈ ls → litTrue vals x = litTrue vals' x) :
    xorAll vals cur ls = xorAll vals' cur ls := by
  unfold xorAll
  rw [hcur]
  exact xorFold_congr vals vals' h (litTrue vals' cur)

theorem chainVals_length (vals : List Bool) (curVal : Bool) :
    ∀ ls : List Int, (chainVals vals curVal ls).length = ls.length
  | [] => rfl
  | l :: ls => by
      simp only [chainVals, List.length_cons]
      rw [chainVals_length vals _ ls]

theorem encodeChain_snd (sel : Int) (rhs : Bool) (cur : Int) :
    ∀ (ls : List Int) (v : Nat), (encodeChain sel rhs cur ls v).2 = v + ls.length
  | [], v => rfl
  | l :: ls, v => by
      simp only [encodeChain, List.length_cons]
      have ih := encodeChain_snd sel rhs (Int.ofNat (v + 1)) ls (v + 1)
      change (encodeChain sel rhs (Int.ofNat (v + 1)) ls (v + 1)).2 = v + (ls.length + 1)
      rw [ih, Nat.add_assoc v 1 ls.length, Nat.add_comm 1 ls.length]


theorem chainVals_congr {vals vals' : List Bool} (curVal : Bool) :
    ∀ ls : List Int, (∀ x, x ∈ ls → litTrue vals x = litTrue vals' x) →
      chainVals vals curVal ls = chainVals vals' curVal ls
  | [], _ => rfl
  | l :: ls, h => by
      have hl := h l (by simp only [List.mem_cons, true_or])
      simp only [chainVals, hl]
      have htail : ∀ x, x ∈ ls → litTrue vals x = litTrue vals' x :=
        fun x hx => h x (by simp only [List.mem_cons]; exact Or.inr hx)
      rw [chainVals_congr _ ls htail]

theorem clauseOK_pair_pos (vals : List Bool) {sel cur : Int} (hsel : 0 < sel) :
    clauseOK vals [-sel, cur] = (!(litTrue vals sel) || litTrue vals cur) := by
  unfold clauseOK
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [litTrue_neg_pos vals hsel]

theorem clauseOK_pair_neg (vals : List Bool) {sel cur : Int}
    (hsel : 0 < sel) (hcur : 0 < cur) :
    clauseOK vals [-sel, -cur] = (!(litTrue vals sel) || !(litTrue vals cur)) := by
  unfold clauseOK
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [litTrue_neg_pos vals hsel, litTrue_neg_pos vals hcur]


def LitBound (vals : List Bool) (x : Int) : Prop :=
  (if x > 0 then x.toNat - 1 else (-x).toNat - 1) < vals.length

theorem PosBound_litBound {vals : List Bool} {x : Int} (h : PosBound vals x) : LitBound vals x := by
  unfold LitBound
  rw [if_pos h.1]
  exact h.2

theorem litTrue_append_of_litBound {vals extra : List Bool} {x : Int}
    (h : LitBound vals x) : litTrue (vals ++ extra) x = litTrue vals x :=
  litTrue_append_of_bound h

theorem clauseOK_append_of_litBounds {vals extra : List Bool} {c : List Int}
    (h : ∀ x, x ∈ c → LitBound vals x) :
    clauseOK (vals ++ extra) c = clauseOK vals c := by
  unfold clauseOK
  induction c with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.any_cons]
      rw [litTrue_append_of_litBound (h x (by simp only [List.mem_cons, true_or]))]
      rw [ih (fun y hy => h y (by simp only [List.mem_cons]; exact Or.inr hy))]

theorem all_clauseOK_append_of_litBounds {vals extra : List Bool} {cs : List (List Int)}
    (h : ∀ c, c ∈ cs → ∀ x, x ∈ c → LitBound vals x) :
    cs.all (clauseOK (vals ++ extra)) = cs.all (clauseOK vals) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.all_cons]
      rw [clauseOK_append_of_litBounds (vals := vals) (extra := extra)
        (h c (by simp only [List.mem_cons, true_or]))]
      have hcs := ih (fun c' hc' => h c' (by simp only [List.mem_cons]; exact Or.inr hc'))
      rw [hcs]


theorem LitBound_neg_of_pos {vals : List Bool} {x : Int} (hx : 0 < x) (h : LitBound vals x) :
    LitBound vals (-x) := by
  unfold LitBound at h ⊢
  rw [if_pos hx] at h
  have hn : ¬ (0 < -x) := by
    rw [Int.neg_pos]
    exact Int.not_lt.mpr (Int.le_of_lt hx)
  rw [if_neg hn, Int.neg_neg]
  exact h

theorem xor4_litBounds {vals : List Bool} {a b z : Int}
    (ha : PosBound vals a) (hb : PosBound vals b) (hz : PosBound vals z) :
    ∀ c, c ∈ xor4 a b z → ∀ x, x ∈ c → LitBound vals x := by
  intro c hc x hx
  simp only [xor4, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  all_goals
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
  all_goals first
    | exact PosBound_litBound ha
    | exact PosBound_litBound hb
    | exact PosBound_litBound hz
    | exact LitBound_neg_of_pos ha.1 (PosBound_litBound ha)
    | exact LitBound_neg_of_pos hb.1 (PosBound_litBound hb)
    | exact LitBound_neg_of_pos hz.1 (PosBound_litBound hz)

theorem encodeChain_clausesOK (sel : Int) (rhs : Bool) :
    ∀ (ls : List Int) (cur : Int) (v : Nat) (vals : List Bool),
      v = vals.length →
      PosBound vals cur →
      PosBound vals sel →
      (∀ x, x ∈ ls → PosBound vals x) →
      (litTrue vals sel = false ∨ xorAll vals cur ls = rhs) →
      (encodeChain sel rhs cur ls v).1.all
        (clauseOK (vals ++ chainVals vals (litTrue vals cur) ls)) = true := by
  intro ls
  induction ls with
  | nil =>
      intro cur v vals hlen hcur hsel _ hfinal
      subst v
      cases rhs with
      | false =>
          simp only [encodeChain, chainVals, List.append_nil, Bool.false_eq_true, if_false]
          rw [List.all_cons, List.all_nil, Bool.and_true]
          rw [clauseOK_pair_neg vals hsel.1 hcur.1]
          by_cases hs : litTrue vals sel = true
          · have hcurf : litTrue vals cur = false := by
              rcases hfinal with hf | hf
              · rw [hs] at hf; contradiction
              · exact hf
            rw [hs, hcurf]; rfl
          · have hsf : litTrue vals sel = false := Bool.eq_false_iff.mpr hs
            rw [hsf]; rfl
      | true =>
          simp only [encodeChain, chainVals, List.append_nil, if_true]
          rw [List.all_cons, List.all_nil, Bool.and_true]
          rw [clauseOK_pair_pos vals hsel.1]
          by_cases hs : litTrue vals sel = true
          · have hcurt : litTrue vals cur = true := by
              rcases hfinal with hf | hf
              · rw [hs] at hf; contradiction
              · exact hf
            rw [hs, hcurt]; rfl
          · have hsf : litTrue vals sel = false := Bool.eq_false_iff.mpr hs
            rw [hsf]; rfl
  | cons l ls ih =>
      intro cur v vals hlen hcur hsel hlits hfinal
      have hlpos : 0 < l := (hlits l (by simp only [List.mem_cons, true_or])).1
      have hzpos : 0 < Int.ofNat (v + 1) := Int.natCast_pos.mpr (Nat.succ_pos v)
      let zval : Bool := litTrue vals cur != litTrue vals l
      let valsA : List Bool := vals ++ [zval]
      have hlenA : v + 1 = valsA.length := by
        simp only [valsA, List.length_append, List.length_singleton, hlen]
      have htailBound : ∀ x, x ∈ ls → PosBound valsA x := by
        intro x hx
        exact PosBound_mono_append (hlits x (by simp only [List.mem_cons]; exact Or.inr hx))
      have htailLitA : ∀ x, x ∈ ls → litTrue valsA x = litTrue vals x := by
        intro x hx
        exact litTrue_append_of_posBound (hlits x (by simp only [List.mem_cons]; exact Or.inr hx))
      have hchainA : chainVals valsA zval ls = chainVals vals zval ls := by
        apply chainVals_congr
        intro x hx
        exact htailLitA x hx
      have hvalsEq : vals ++ chainVals vals (litTrue vals cur) (l :: ls) =
          valsA ++ chainVals valsA zval ls := by
        have hhead : chainVals vals (litTrue vals cur) (l :: ls) =
            zval :: chainVals vals zval ls := by rfl
        rw [hhead, hchainA]
        simp only [valsA, List.append_assoc, List.singleton_append]
      have hzvalTrue : litTrue valsA (Int.ofNat (v + 1)) = zval := by
        have hzint : Int.ofNat (v + 1) = Int.ofNat (vals.length + 1) := by rw [hlen]
        rw [hzint]
        have hvaleq : valsA = vals ++ (zval :: []) := by
          simp only [valsA, List.append_assoc, List.singleton_append]
        rw [hvaleq]
        exact litTrue_append_self_index vals zval []
      have hcurA : litTrue valsA cur = litTrue vals cur := by
        change litTrue (vals ++ [zval]) cur = litTrue vals cur
        exact litTrue_append_of_posBound (extra := [zval]) hcur
      have hlA : litTrue valsA l = litTrue vals l := by
        change litTrue (vals ++ [zval]) l = litTrue vals l
        exact litTrue_append_of_posBound (extra := [zval])
          (hlits l (by simp only [List.mem_cons, true_or]))
      have hxor : litTrue valsA (Int.ofNat (v + 1)) =
          (litTrue valsA cur != litTrue valsA l) := by
        rw [hzvalTrue, hcurA, hlA]
      have hxorOK := xor4_clauseOK valsA cur l (Int.ofNat (v + 1)) hcur.1 hlpos hzpos hxor
      have hselA : litTrue valsA sel = litTrue vals sel := by
        change litTrue (vals ++ [zval]) sel = litTrue vals sel
        exact litTrue_append_of_posBound (extra := [zval]) hsel
      have hxorAllStep : xorAll valsA (Int.ofNat (v + 1)) ls = xorAll vals cur (l :: ls) := by
        unfold xorAll
        rw [hzvalTrue]
        simp only [List.foldl_cons]
        exact xorFold_congr valsA vals (fun x hx => htailLitA x hx) zval
      have hfinalA : litTrue valsA sel = false ∨ xorAll valsA (Int.ofNat (v + 1)) ls = rhs := by
        rw [hselA, hxorAllStep]
        exact hfinal
      have hzBoundA : PosBound valsA (Int.ofNat (v + 1)) := by
        rw [hlen]
        exact PosBound_ofNat_new vals zval []
      have hrest := ih (Int.ofNat (v + 1)) (v + 1) valsA hlenA hzBoundA
        (PosBound_mono_append (extra := [zval]) hsel) htailBound hfinalA
      have hrest' : (encodeChain sel rhs (Int.ofNat (v + 1)) ls (v + 1)).1.all
          (clauseOK (valsA ++ chainVals valsA zval ls)) = true := by
        simpa only [hzvalTrue] using hrest
      simp only [encodeChain]
      rw [List.all_append, Bool.and_eq_true]
      rw [hvalsEq]
      constructor
      · have hstrip := all_clauseOK_append_of_litBounds (vals := valsA)
          (extra := chainVals valsA zval ls)
          (cs := xor4 cur l (Int.ofNat (v + 1)))
          (xor4_litBounds
            (PosBound_mono_append (extra := [zval]) hcur)
            (PosBound_mono_append (extra := [zval]) (hlits l (by simp only [List.mem_cons, true_or])))
            hzBoundA)
        rw [hstrip]
        exact hxorOK
      · exact hrest'


theorem litVars_posBound {vals : List Bool} (hlen : 40 ≤ vals.length) {mask : Nat} {x : Int}
    (hx : x ∈ litVars mask) : PosBound vals x := by
  refine ⟨(litVars_bound hx).1, ?_⟩
  exact Nat.lt_of_lt_of_le (litVars_bound hx).2 hlen

theorem xorAll_eq_xorFold_cons (vals : List Bool) (x : Int) (xs : List Int) :
    xorAll vals x xs = xorFold vals (x :: xs) := by
  unfold xorAll xorFold
  simp only [List.foldl_cons]
  cases litTrue vals x <;> rfl

theorem eqVals_congr {vals vals' : List Bool} (mask : Nat)
    (h : ∀ x, x ∈ litVars mask → litTrue vals x = litTrue vals' x) :
    eqVals vals mask = eqVals vals' mask := by
  unfold eqVals
  cases hlv : litVars mask with
  | nil => rfl
  | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          simp only
          have hx := h x (by rw [hlv]; simp only [List.mem_cons, true_or])
          rw [hx]
          apply chainVals_congr
          intro z hz
          have hzmem : z ∈ litVars mask := by
            rw [hlv]
            exact List.mem_cons_of_mem x hz
          exact h z hzmem

theorem encodeEq_snd (sel : Int) (mask : Nat) (rhs : Bool) :
    ∀ (v : Nat) (vals : List Bool),
      (encodeEq sel mask rhs v).2 = v + (eqVals vals mask).length := by
  intro v vals
  unfold encodeEq eqVals
  cases hlv : litVars mask with
  | nil => rfl
  | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          simp only
          rw [encodeChain_snd]
          rw [chainVals_length]

theorem encodeEq_clausesOK (sel : Int) (mask : Nat) (rhs : Bool) (v : Nat) (vals : List Bool)
    (hlen : v = vals.length) (hlen40 : 40 ≤ vals.length)
    (hsel : PosBound vals sel)
    (hfinal : litTrue vals sel = false ∨ xorFold vals (litVars mask) = rhs) :
    (encodeEq sel mask rhs v).1.all (clauseOK (vals ++ eqVals vals mask)) = true := by
  unfold encodeEq eqVals
  cases hlv : litVars mask with
  | nil =>
      have hfb : xorFold vals (litVars mask) = false := by
        rw [hlv]; rfl
      rw [hfb] at hfinal
      cases rhs with
      | false =>
          simp only [Bool.false_eq_true, if_false, List.all_nil]
      | true =>
          have hs : litTrue vals sel = false := by
            rcases hfinal with h | h
            · exact h
            · contradiction
          have hneg : litTrue vals (-sel) = true := by
            rw [litTrue_neg_pos vals hsel.1, hs]; rfl
          unfold clauseOK
          simp only [if_true, List.append_nil, List.all_cons, List.all_nil, Bool.and_true,
            List.any_cons, List.any_nil, Bool.or_false, hneg, Bool.true_or]
  | cons x xs =>
      cases xs with
      | nil =>
          simp only [List.append_nil]
          -- encodeEq returns single clause
          have hfinal' : litTrue vals sel = false ∨ litTrue vals x = rhs := by
            rcases hfinal with h | h
            · exact Or.inl h
            · right
              -- xorFold [x] = litTrue vals x
              have hx : xorFold vals [x] = litTrue vals x := by
                unfold xorFold; simp only [List.foldl_cons]; exact Bool.false_bne (litTrue vals x)
              rw [hlv] at h; rw [← hx]; exact h
          have hxpos : 0 < x := (litVars_bound (by rw [hlv]; simp only [List.mem_cons, true_or])).1
          cases rhs with
          | false =>
              simp only [Bool.false_eq_true, if_false]
              rw [List.all_cons, List.all_nil, Bool.and_true]
              rw [clauseOK_pair_neg vals hsel.1 hxpos]
              by_cases hs : litTrue vals sel = true
              · have hxf : litTrue vals x = false := by
                  rcases hfinal' with hf | hf
                  · rw [hs] at hf; contradiction
                  · exact hf
                rw [hs, hxf]; rfl
              · have hsf : litTrue vals sel = false := Bool.eq_false_iff.mpr hs
                rw [hsf]; rfl
          | true =>
              simp only [if_true]
              rw [List.all_cons, List.all_nil, Bool.and_true]
              rw [clauseOK_pair_pos vals hsel.1]
              by_cases hs : litTrue vals sel = true
              · have hxt : litTrue vals x = true := by
                  rcases hfinal' with hf | hf
                  · rw [hs] at hf; contradiction
                  · exact hf
                rw [hs, hxt]; rfl
              · have hsf : litTrue vals sel = false := Bool.eq_false_iff.mpr hs
                rw [hsf]; rfl
      | cons y ys =>
          simp only
          have hxys : litVars mask = x :: y :: ys := hlv
          have hlits : ∀ z, z ∈ y :: ys → PosBound vals z := by
            intro z hz
            have hzmem : z ∈ litVars mask := by
              rw [hlv]
              exact List.mem_cons_of_mem x hz
            exact litVars_posBound hlen40 hzmem
          have hxbound : PosBound vals x :=
            litVars_posBound hlen40 (by rw [hlv]; simp only [List.mem_cons, true_or])
          have hfinalC : litTrue vals sel = false ∨ xorAll vals x (y :: ys) = rhs := by
            rw [xorAll_eq_xorFold_cons]
            rcases hfinal with h | h
            · exact Or.inl h
            · right; rw [← hlv]; exact h
          have hres := encodeChain_clausesOK sel rhs (y :: ys) x v vals hlen hxbound hsel
            hlits hfinalC
          exact hres



theorem xorFold_append_agree {vals vals1 : List Bool} (hlen40 : 40 ≤ vals.length)
    (hvals : ∀ x, PosBound vals x → litTrue vals1 x = litTrue vals x) (mask : Nat) :
    xorFold vals1 (litVars mask) = xorFold vals (litVars mask) := by
  unfold xorFold
  exact xorFold_congr vals1 vals
    (fun x hx => hvals x (litVars_posBound hlen40 hx)) false

theorem eqVals_append_eq (vals extra : List Bool) (hlen40 : 40 ≤ vals.length) (mask : Nat) :
    eqVals (vals ++ extra) mask = eqVals vals mask := by
  apply eqVals_congr
  intro x hx
  exact litTrue_append_of_posBound (litVars_posBound hlen40 hx)

theorem optVals_congr_fold (vals vals' : List Bool) (kind : Nat) (start : List Bool) :
    ∀ B : List Nat,
      (∀ b, b ∈ B → eqVals vals (optMask kind b) = eqVals vals' (optMask kind b)) →
      B.foldl (fun (acc : List Bool) (b : Nat) => acc ++ eqVals vals (optMask kind b)) start =
      B.foldl (fun (acc : List Bool) (b : Nat) => acc ++ eqVals vals' (optMask kind b)) start
  | [], _ => rfl
  | b :: bs, h => by
      simp only [List.foldl_cons]
      rw [h b (by simp only [List.mem_cons, true_or])]
      exact optVals_congr_fold vals vals' kind _ bs
        (fun b' hb' => h b' (by simp only [List.mem_cons]; exact Or.inr hb'))


theorem LitBound_mono_append {vals extra : List Bool} {x : Int} (h : LitBound vals x) :
    LitBound (vals ++ extra) x := by
  unfold LitBound at h ⊢
  rw [List.length_append]
  exact Nat.lt_of_lt_of_le h (Nat.le_add_right vals.length extra.length)

theorem encodeChain_clause_bounds (sel : Int) (rhs : Bool) :
    ∀ (ls : List Int) (cur : Int) (v : Nat) (vals : List Bool),
      v = vals.length →
      PosBound vals cur → PosBound vals sel →
      (∀ x, x ∈ ls → PosBound vals x) →
      ∀ c, c ∈ (encodeChain sel rhs cur ls v).1 →
        ∀ x, x ∈ c → LitBound (vals ++ chainVals vals (litTrue vals cur) ls) x := by
  intro ls
  induction ls with
  | nil =>
      intro cur v vals hlen hcur hsel _ c hc x hx
      subst v
      simp only [encodeChain, chainVals, List.append_nil] at hc
      have hselB : LitBound vals sel := PosBound_litBound hsel
      have hcurB : LitBound vals cur := PosBound_litBound hcur
      have hselNeg : LitBound vals (-sel) := LitBound_neg_of_pos hsel.1 hselB
      have hcurNeg : LitBound vals (-cur) := LitBound_neg_of_pos hcur.1 hcurB
      cases rhs <;> simp only [Bool.false_eq_true, if_false, if_true, List.mem_singleton] at hc
      · subst hc
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · simpa only [chainVals, List.append_nil] using hselNeg
        · simpa only [chainVals, List.append_nil] using hcurNeg
      · subst hc
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · simpa only [chainVals, List.append_nil] using hselNeg
        · simpa only [chainVals, List.append_nil] using hcurB
  | cons l ls ih =>
      intro cur v vals hlen hcur hsel hlits c hc x hx
      have hlpos : 0 < l := (hlits l (by simp only [List.mem_cons, true_or])).1
      have hzpos : 0 < Int.ofNat (v + 1) := Int.natCast_pos.mpr (Nat.succ_pos v)
      let zval : Bool := litTrue vals cur != litTrue vals l
      let restAux : List Bool := chainVals vals zval ls
      let valsA : List Bool := vals ++ [zval]
      have hchain : chainVals vals (litTrue vals cur) (l :: ls) = zval :: restAux := rfl
      have hlenA : v + 1 = valsA.length := by
        simp only [valsA, List.length_append, List.length_singleton, hlen]
      have hzvalTrue : litTrue valsA (Int.ofNat (v + 1)) = zval := by
        have hzint : Int.ofNat (v + 1) = Int.ofNat (vals.length + 1) := by rw [hlen]
        rw [hzint]
        have hvaleq : valsA = vals ++ (zval :: []) := by
          simp only [valsA, List.append_assoc, List.singleton_append]
        rw [hvaleq]
        exact litTrue_append_self_index vals zval []
      have hzBoundA : PosBound valsA (Int.ofNat (v + 1)) := by
        rw [hlen]
        exact PosBound_ofNat_new vals zval []
      have hselA : PosBound valsA sel := by
        change PosBound (vals ++ [zval]) sel
        exact PosBound_mono_append (extra := [zval]) hsel
      have hcurA : PosBound valsA cur := by
        change PosBound (vals ++ [zval]) cur
        exact PosBound_mono_append (extra := [zval]) hcur
      have hlA : PosBound valsA l := by
        change PosBound (vals ++ [zval]) l
        exact PosBound_mono_append (extra := [zval]) (hlits l (by simp only [List.mem_cons, true_or]))
      have htailA : ∀ y, y ∈ ls → PosBound valsA y := by
        intro y hy
        exact PosBound_mono_append (extra := [zval]) (hlits y (by simp only [List.mem_cons]; exact Or.inr hy))
      -- split hc: xor4 clauses or rest clauses
      have hfinalEq : vals ++ (zval :: restAux) = valsA ++ restAux := by
        simp only [valsA, List.append_assoc, List.singleton_append]
      rw [hchain, hfinalEq]
      simp only [encodeChain] at hc
      rw [List.mem_append] at hc
      rcases hc with hc1 | hc2
      · have hx4 : LitBound valsA x :=
          xor4_litBounds hcurA hlA hzBoundA c hc1 x hx
        exact LitBound_mono_append (extra := restAux) hx4
      · have hrestBounds := ih (Int.ofNat (v + 1)) (v + 1) valsA hlenA hzBoundA hselA htailA c hc2 x hx
        have hfin2 : valsA ++ chainVals valsA (litTrue valsA (Int.ofNat (v + 1))) ls =
            valsA ++ restAux := by
          rw [hzvalTrue]
          congr 1
          apply chainVals_congr
          intro y hy
          exact litTrue_append_of_posBound (hlits y (by simp only [List.mem_cons]; exact Or.inr hy))
        rw [hfin2] at hrestBounds
        exact hrestBounds


theorem encodeEq_clause_bounds (sel : Int) (mask : Nat) (rhs : Bool) (v : Nat) (vals : List Bool)
    (hlen : v = vals.length) (hlen40 : 40 ≤ vals.length)
    (hsel : PosBound vals sel) :
    ∀ c, c ∈ (encodeEq sel mask rhs v).1 → ∀ x, x ∈ c →
      LitBound (vals ++ eqVals vals mask) x := by
  intro c hc x hx
  unfold encodeEq at hc
  unfold eqVals
  generalize hlv : litVars mask = L at hc ⊢
  cases L with
  | nil =>
      have hselB : LitBound vals sel := PosBound_litBound hsel
      have hselNeg : LitBound vals (-sel) := LitBound_neg_of_pos hsel.1 hselB
      cases rhs with
      | false => simp only [Bool.false_eq_true, if_false] at hc; contradiction
      | true =>
          simp only [if_true, List.mem_singleton] at hc
          subst hc
          simp only [List.mem_cons, List.mem_nil_iff, or_false, List.append_nil] at hx
          rcases hx with rfl
          simpa only [List.append_nil] using hselNeg
  | cons x0 xs =>
      cases xs with
      | nil =>
          have hx0pos : 0 < x0 := (litVars_bound (by rw [hlv]; simp only [List.mem_cons, true_or])).1
          have hx0B : LitBound vals x0 := PosBound_litBound
            (litVars_posBound hlen40 (by rw [hlv]; simp only [List.mem_cons, true_or]))
          have hselB : LitBound vals sel := PosBound_litBound hsel
          have hselNeg : LitBound vals (-sel) := LitBound_neg_of_pos hsel.1 hselB
          have hx0Neg : LitBound vals (-x0) := LitBound_neg_of_pos hx0pos hx0B
          cases rhs <;> simp only [Bool.false_eq_true, if_false, if_true, List.mem_singleton] at hc
          · subst hc
            simp only [List.mem_cons, List.mem_nil_iff, or_false, List.append_nil] at hx ⊢
            rcases hx with rfl | rfl
            · exact hselNeg
            · exact hx0Neg
          · subst hc
            simp only [List.mem_cons, List.mem_nil_iff, or_false, List.append_nil] at hx ⊢
            rcases hx with rfl | rfl
            · exact hselNeg
            · exact hx0B
      | cons y ys =>
          have hlits : ∀ z, z ∈ y :: ys → PosBound vals z := by
            intro z hz
            have hzmem : z ∈ litVars mask := by
              rw [hlv]
              exact List.mem_cons_of_mem x0 hz
            exact litVars_posBound hlen40 hzmem
          have hx0bound : PosBound vals x0 :=
            litVars_posBound hlen40 (by rw [hlv]; simp only [List.mem_cons, true_or])
          exact encodeChain_clause_bounds sel rhs (y :: ys) x0 v vals hlen hx0bound hsel hlits c hc x hx

theorem optVals_eq_append (vals : List Bool) (B : List Nat) (kind : Nat) :
    ∃ extra : List Bool, optVals vals B kind = vals ++ extra := by
  induction B generalizing vals with
  | nil => exact ⟨[], by simp only [optVals, List.append_nil]⟩
  | cons b bs ih =>
      rcases ih (vals ++ eqVals vals (optMask kind b)) with ⟨extra, hextra⟩
      exact ⟨eqVals vals (optMask kind b) ++ extra, by
        simp only [optVals, hextra, List.append_assoc]⟩


theorem litTrue_append_getD (vals extra : List Bool) {j : Nat} (hj : j < extra.length) :
    litTrue (vals ++ extra) (Int.ofNat (vals.length + j + 1)) = extra.getD j false := by
  unfold litTrue
  have hxpos : (0 : Int) < Int.ofNat (vals.length + j + 1) :=
    Int.natCast_pos.mpr (Nat.succ_pos (vals.length + j))
  rw [if_pos hxpos]
  have hto : (Int.ofNat (vals.length + j + 1)).toNat - 1 = vals.length + j := by
    change (vals.length + j + 1) - 1 = vals.length + j
    exact Nat.succ_sub_one (vals.length + j)
  rw [hto]
  rw [getD_append_mid vals extra false (Nat.le_add_right vals.length j)
    (Nat.add_lt_add_left hj vals.length)]
  have hsub : vals.length + j - vals.length = j := Nat.add_sub_cancel_left vals.length j
  rw [hsub]

theorem PosBound_ofNat_offset (vals extra : List Bool) {j : Nat} (hj : j < extra.length) :
    PosBound (vals ++ extra) (Int.ofNat (vals.length + j + 1)) := by
  refine ⟨Int.natCast_pos.mpr (Nat.succ_pos (vals.length + j)), ?_⟩
  have hto : (Int.ofNat (vals.length + j + 1)).toNat - 1 = vals.length + j := by
    change (vals.length + j + 1) - 1 = vals.length + j
    exact Nat.succ_sub_one (vals.length + j)
  rw [hto, List.length_append]
  exact Nat.add_lt_add_left hj vals.length

theorem selector_clauseOK (vals : List Bool) (k : Nat) (hk : k < 3) :
    clauseOK (vals ++ [k == 0, k == 1, k == 2])
      [Int.ofNat (vals.length + 1), Int.ofNat (vals.length + 2), Int.ofNat (vals.length + 3)] = true := by
  unfold clauseOK
  have hlen : ([k == 0, k == 1, k == 2] : List Bool).length = 3 := rfl
  have h0 : litTrue (vals ++ [k == 0, k == 1, k == 2]) (Int.ofNat (vals.length + 1)) = (k == 0) := by
    have := litTrue_append_getD vals [k == 0, k == 1, k == 2] (j := 0) (show 0 < ([k == 0, k == 1, k == 2] : List Bool).length from Nat.zero_lt_succ 2)
    simpa only [Nat.add_zero, List.getD_cons_zero] using this
  have h1 : litTrue (vals ++ [k == 0, k == 1, k == 2]) (Int.ofNat (vals.length + 2)) = (k == 1) := by
    have := litTrue_append_getD vals [k == 0, k == 1, k == 2] (j := 1) (show 1 < ([k == 0, k == 1, k == 2] : List Bool).length from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_succ 2))
    simpa only [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm, List.getD_cons_succ, List.getD_cons_zero] using this
  have h2 : litTrue (vals ++ [k == 0, k == 1, k == 2]) (Int.ofNat (vals.length + 3)) = (k == 2) := by
    have := litTrue_append_getD vals [k == 0, k == 1, k == 2] (j := 2) (show 2 < ([k == 0, k == 1, k == 2] : List Bool).length from Nat.lt_succ_self 2)
    simpa only [Nat.add_assoc, Nat.add_comm 2, Nat.add_left_comm, List.getD_cons_succ, List.getD_cons_zero] using this
  simp only [List.any_cons, List.any_nil, Bool.or_false, h0, h1, h2]
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 3 n))

theorem PosBound_optVals {vals : List Bool} {x : Int} (h : PosBound vals x)
    (B : List Nat) (kind : Nat) : PosBound (optVals vals B kind) x := by
  rcases optVals_eq_append vals B kind with ⟨extra, hextra⟩
  rw [hextra]
  exact PosBound_mono_append h

theorem xorFold_optVals {vals : List Bool} (hlen40 : 40 ≤ vals.length)
    (B : List Nat) (kind mask : Nat) :
    xorFold (optVals vals B kind) (litVars mask) = xorFold vals (litVars mask) := by
  rcases optVals_eq_append vals B kind with ⟨extra, hextra⟩
  rw [hextra]
  apply xorFold_append_agree hlen40
  intro x hx
  exact litTrue_append_of_posBound hx

theorem encodeOpt_snd_add (sel : Int) (B : List Nat) (kind : Nat) (ell : Nat) :
    ∀ (v : Nat) (vals : List Bool),
      v = vals.length → (encodeOpt sel B kind ell v).2 = (optVals vals B kind).length := by
  induction B with
  | nil =>
      intro v vals hlen
      simp only [encodeOpt, optVals]
      exact hlen
  | cons b bs ih =>
      intro v vals hlen
      simp only [encodeOpt, optVals]
      have heq := encodeEq_snd sel (optMask kind b) (optRhs kind ell b) v vals
      have hlen1 : (encodeEq sel (optMask kind b) (optRhs kind ell b) v).2 =
          (vals ++ eqVals vals (optMask kind b)).length := by
        rw [heq, hlen, List.length_append]
      exact ih _ _ hlen1

theorem encodeOpt_clausesOK (sel : Int) (B : List Nat) (kind : Nat) (ell : Nat) :
    ∀ (v : Nat) (vals : List Bool),
      v = vals.length → 40 ≤ vals.length → PosBound vals sel →
      (∀ b, b ∈ B → litTrue vals sel = false ∨
        xorFold vals (litVars (optMask kind b)) = optRhs kind ell b) →
      (encodeOpt sel B kind ell v).1.all (clauseOK (optVals vals B kind)) = true := by
  induction B with
  | nil =>
      intro v vals hlen hlen40 hsel hfinal
      simp only [encodeOpt, optVals, List.all_nil]
  | cons b bs ih =>
      intro v vals hlen hlen40 hsel hfinal
      let mask := optMask kind b
      let rhs := optRhs kind ell b
      let vals1 := vals ++ eqVals vals mask
      have hfirst : litTrue vals sel = false ∨ xorFold vals (litVars mask) = rhs :=
        hfinal b (by simp only [List.mem_cons, true_or])
      have hc1 := encodeEq_clausesOK sel mask rhs v vals hlen hlen40 hsel hfirst
      have heq := encodeEq_snd sel mask rhs v vals
      have hlen1 : (encodeEq sel mask rhs v).2 = vals1.length := by
        rw [heq, hlen]
        simp only [vals1, List.length_append]
      have hlen40_1 : 40 ≤ vals1.length := by
        simp only [vals1, List.length_append]
        exact Nat.le_trans hlen40 (Nat.le_add_right vals.length (eqVals vals mask).length)
      have hsel1 : PosBound vals1 sel := by
        change PosBound (vals ++ eqVals vals mask) sel
        exact PosBound_mono_append (extra := eqVals vals mask) hsel
      have hfinal1 : ∀ b', b' ∈ bs → litTrue vals1 sel = false ∨
          xorFold vals1 (litVars (optMask kind b')) = optRhs kind ell b' := by
        intro b' hb'
        have hb'old := hfinal b' (by simp only [List.mem_cons]; exact Or.inr hb')
        have hselEq : litTrue vals1 sel = litTrue vals sel := by
          change litTrue (vals ++ eqVals vals mask) sel = litTrue vals sel
          exact litTrue_append_of_posBound (extra := eqVals vals mask) hsel
        have hxorEq : xorFold vals1 (litVars (optMask kind b')) =
            xorFold vals (litVars (optMask kind b')) := by
          apply xorFold_append_agree hlen40
          intro x hx
          exact litTrue_append_of_posBound (extra := eqVals vals mask) hx
        rw [hselEq, hxorEq]
        exact hb'old
      have hrest := ih (encodeEq sel mask rhs v).2 vals1 hlen1 hlen40_1 hsel1 hfinal1
      -- unfold encodeOpt cons
      simp only [encodeOpt, optVals]
      -- goal should be ((encodeEq...).1 ++ (encodeOpt ...).1).all ...
      -- use change to expose rest
      change ((encodeEq sel mask rhs v).1 ++
          (encodeOpt sel bs kind ell (encodeEq sel mask rhs v).2).1).all
          (clauseOK (optVals vals1 bs kind)) = true
      rw [List.all_append, Bool.and_eq_true]
      constructor
      · rcases optVals_eq_append vals1 bs kind with ⟨extra, hextra⟩
        rw [hextra]
        rw [all_clauseOK_append_of_litBounds (vals := vals1) (extra := extra)
          (cs := (encodeEq sel mask rhs v).1)
          (encodeEq_clause_bounds sel mask rhs v vals hlen hlen40 hsel)]
        exact hc1
      · exact hrest

theorem length_le_optVals (vals : List Bool) (B : List Nat) (kind : Nat) :
    vals.length ≤ (optVals vals B kind).length := by
  rcases optVals_eq_append vals B kind with ⟨extra, hextra⟩
  rw [hextra, List.length_append]
  exact Nat.le_add_right vals.length extra.length

theorem LitBound_optVals {vals : List Bool} {x : Int} (h : LitBound vals x)
    (B : List Nat) (kind : Nat) : LitBound (optVals vals B kind) x := by
  rcases optVals_eq_append vals B kind with ⟨extra, hextra⟩
  rw [hextra]
  exact LitBound_mono_append h

theorem litTrue_optVals {vals : List Bool} {x : Int} (h : PosBound vals x)
    (B : List Nat) (kind : Nat) :
    litTrue (optVals vals B kind) x = litTrue vals x := by
  rcases optVals_eq_append vals B kind with ⟨extra, hextra⟩
  rw [hextra]
  exact litTrue_append_of_posBound h

theorem encodeOpt_clause_bounds (sel : Int) (B : List Nat) (kind : Nat) (ell : Nat) :
    ∀ (v : Nat) (vals : List Bool),
      v = vals.length → 40 ≤ vals.length → PosBound vals sel →
      ∀ c, c ∈ (encodeOpt sel B kind ell v).1 → ∀ x, x ∈ c →
        LitBound (optVals vals B kind) x := by
  induction B with
  | nil =>
      intro v vals hlen hlen40 hsel c hc
      simp only [encodeOpt] at hc
      contradiction
  | cons b bs ih =>
      intro v vals hlen hlen40 hsel c hc x hx
      let mask := optMask kind b
      let rhs := optRhs kind ell b
      let vals1 := vals ++ eqVals vals mask
      have hb := encodeEq_clause_bounds sel mask rhs v vals hlen hlen40 hsel
      have hlen1 : (encodeEq sel mask rhs v).2 = vals1.length := by
        rw [encodeEq_snd sel mask rhs v vals, hlen]
        simp only [vals1, List.length_append]
      have hlen40_1 : 40 ≤ vals1.length := by
        simp only [vals1, List.length_append]
        exact Nat.le_trans hlen40 (Nat.le_add_right vals.length (eqVals vals mask).length)
      have hsel1 : PosBound vals1 sel := by
        change PosBound (vals ++ eqVals vals mask) sel
        exact PosBound_mono_append (extra := eqVals vals mask) hsel
      simp only [encodeOpt] at hc
      rw [List.mem_append] at hc
      rcases hc with hc1 | hc2
      · have hb1 : LitBound vals1 x := hb c hc1 x hx
        rcases optVals_eq_append vals1 bs kind with ⟨extra, hextra⟩
        have htarget : optVals vals (b :: bs) kind = vals1 ++ extra := by
          change optVals vals1 bs kind = vals1 ++ extra
          exact hextra
        rw [htarget]
        exact LitBound_mono_append hb1
      · exact ih (encodeEq sel mask rhs v).2 vals1 hlen1 hlen40_1 hsel1 c hc2 x hx


theorem all_clauseOK_mono_optVals {vals : List Bool} {cs : List (List Int)}
    (hlen40 : 40 ≤ vals.length) (B : List Nat) (kind : Nat)
    (hbounds : ∀ c, c ∈ cs → ∀ x, x ∈ c → LitBound vals x)
    (hOK : cs.all (clauseOK vals) = true) :
    cs.all (clauseOK (optVals vals B kind)) = true := by
  rcases optVals_eq_append vals B kind with ⟨extra, hextra⟩
  rw [hextra]
  rw [all_clauseOK_append_of_litBounds (vals := vals) (extra := extra) (cs := cs) hbounds]
  exact hOK

theorem encodePlane_clausesOK (v : Nat) (B : List Nat) (ell : Nat) (k : Nat) (vals : List Bool)
    (hlen : v = vals.length) (hlen40 : 40 ≤ vals.length) (hk : k < 3)
    (h0 : k = 0 → ∀ b, b ∈ B →
      xorFold (vals ++ [k == 0, k == 1, k == 2]) (litVars (optMask 0 b)) = optRhs 0 ell b)
    (h1 : k = 1 → ∀ b, b ∈ B →
      xorFold (vals ++ [k == 0, k == 1, k == 2]) (litVars (optMask 1 b)) = optRhs 1 ell b)
    (h2 : k = 2 → ∀ b, b ∈ B →
      xorFold (vals ++ [k == 0, k == 1, k == 2]) (litVars (optMask 2 b)) = optRhs 2 ell b) :
    (encodePlane v B ell).1.all (clauseOK (planeVals vals k B)) = true := by
  subst v
  let vals1 : List Bool := vals ++ [k == 0, k == 1, k == 2]
  let s0 : Int := Int.ofNat (vals.length + 1)
  let s1 : Int := Int.ofNat (vals.length + 2)
  let s2 : Int := Int.ofNat (vals.length + 3)
  have hlen1 : vals.length + 3 = vals1.length := by
    simp only [vals1, List.length_append, List.length_cons, List.length_nil]
  have hlen40_1 : 40 ≤ vals1.length := by
    rw [← hlen1]
    exact Nat.le_trans hlen40 (Nat.le_add_right vals.length 3)
  have hs0Bound : PosBound vals1 s0 := by
    have h := PosBound_ofNat_offset vals [k == 0, k == 1, k == 2] (j := 0)
      (show 0 < ([k == 0, k == 1, k == 2] : List Bool).length from Nat.zero_lt_succ 2)
    simpa only [vals1, s0, Nat.add_zero] using h
  have hs1Bound : PosBound vals1 s1 := by
    have h := PosBound_ofNat_offset vals [k == 0, k == 1, k == 2] (j := 1)
      (show 1 < ([k == 0, k == 1, k == 2] : List Bool).length from
        Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_succ 2))
    have h' : vals.length + 2 = vals.length + 1 + 1 := rfl
    -- convert
    simpa only [vals1, s1, Nat.add_assoc, Nat.add_comm 1] using h
  have hs2Bound : PosBound vals1 s2 := by
    have h := PosBound_ofNat_offset vals [k == 0, k == 1, k == 2] (j := 2)
      (show 2 < ([k == 0, k == 1, k == 2] : List Bool).length from Nat.lt_succ_self 2)
    simpa only [vals1, s2, Nat.add_assoc] using h
  have hs0Val : litTrue vals1 s0 = (k == 0) := by
    have h := litTrue_append_getD vals [k == 0, k == 1, k == 2] (j := 0)
      (show 0 < ([k == 0, k == 1, k == 2] : List Bool).length from Nat.zero_lt_succ 2)
    simpa only [vals1, s0, Nat.add_zero, List.getD_cons_zero] using h
  have hs1Val : litTrue vals1 s1 = (k == 1) := by
    have h := litTrue_append_getD vals [k == 0, k == 1, k == 2] (j := 1)
      (show 1 < ([k == 0, k == 1, k == 2] : List Bool).length from
        Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_succ 2))
    simpa only [vals1, s1, Nat.add_assoc, Nat.add_comm 1, List.getD_cons_succ, List.getD_cons_zero] using h
  have hs2Val : litTrue vals1 s2 = (k == 2) := by
    have h := litTrue_append_getD vals [k == 0, k == 1, k == 2] (j := 2)
      (show 2 < ([k == 0, k == 1, k == 2] : List Bool).length from Nat.lt_succ_self 2)
    simpa only [vals1, s2, Nat.add_assoc, List.getD_cons_succ, List.getD_cons_zero] using h
  have hselOK : clauseOK vals1 [s0, s1, s2] = true := by
    have h := selector_clauseOK vals k hk
    simpa only [vals1, s0, s1, s2] using h
  -- option 0
  have hfinal0 : ∀ b, b ∈ B → litTrue vals1 s0 = false ∨
      xorFold vals1 (litVars (optMask 0 b)) = optRhs 0 ell b := by
    intro b hb
    by_cases hk0 : k = 0
    · right; exact h0 hk0 b hb
    · left
      have hbeq : (k == 0) = false := by
        cases h : (k == 0) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp h) hk0
      rw [hs0Val, hbeq]
  have hopt0 := encodeOpt_clausesOK s0 B 0 ell (vals.length + 3) vals1 hlen1 hlen40_1
    hs0Bound hfinal0
  let vals2 : List Bool := optVals vals1 B 0
  have hlen2 : (encodeOpt s0 B 0 ell (vals.length + 3)).2 = vals2.length := by
    rw [encodeOpt_snd_add s0 B 0 ell (vals.length + 3) vals1 hlen1]
  have hlen40_2 : 40 ≤ vals2.length := by
    exact Nat.le_trans hlen40_1 (length_le_optVals vals1 B 0)
  have hs1Bound2 : PosBound vals2 s1 := PosBound_optVals hs1Bound B 0
  have hs1Val2 : litTrue vals2 s1 = (k == 1) := by
    rw [litTrue_optVals hs1Bound B 0, hs1Val]
  -- option 1
  have hfinal1 : ∀ b, b ∈ B → litTrue vals2 s1 = false ∨
      xorFold vals2 (litVars (optMask 1 b)) = optRhs 1 ell b := by
    intro b hb
    by_cases hk1 : k = 1
    · right
      rw [xorFold_optVals hlen40_1 B 0 (optMask 1 b)]
      exact h1 hk1 b hb
    · left
      have hbeq : (k == 1) = false := by
        cases h : (k == 1) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp h) hk1
      rw [hs1Val2, hbeq]
  have hopt1 := encodeOpt_clausesOK s1 B 1 ell (encodeOpt s0 B 0 ell (vals.length + 3)).2
    vals2 hlen2 hlen40_2 hs1Bound2 hfinal1
  let vals3 : List Bool := optVals vals2 B 1
  have hlen3 : (encodeOpt s1 B 1 ell (encodeOpt s0 B 0 ell (vals.length + 3)).2).2 =
      vals3.length := by
    rw [encodeOpt_snd_add s1 B 1 ell _ vals2 hlen2]
  have hlen40_3 : 40 ≤ vals3.length := Nat.le_trans hlen40_2 (length_le_optVals vals2 B 1)
  have hs2Bound3 : PosBound vals3 s2 := PosBound_optVals (PosBound_optVals hs2Bound B 0) B 1
  have hs2Val3 : litTrue vals3 s2 = (k == 2) := by
    rw [litTrue_optVals (PosBound_optVals hs2Bound B 0) B 1]
    rw [litTrue_optVals hs2Bound B 0, hs2Val]
  -- option 2
  have hfinal2 : ∀ b, b ∈ B → litTrue vals3 s2 = false ∨
      xorFold vals3 (litVars (optMask 2 b)) = optRhs 2 ell b := by
    intro b hb
    by_cases hk2 : k = 2
    · right
      rw [xorFold_optVals hlen40_2 B 1 (optMask 2 b)]
      rw [xorFold_optVals hlen40_1 B 0 (optMask 2 b)]
      exact h2 hk2 b hb
    · left
      have hbeq : (k == 2) = false := by
        cases h : (k == 2) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp h) hk2
      rw [hs2Val3, hbeq]
  have hopt2 := encodeOpt_clausesOK s2 B 2 ell
    (encodeOpt s1 B 1 ell (encodeOpt s0 B 0 ell (vals.length + 3)).2).2
    vals3 hlen3 hlen40_3 hs2Bound3 hfinal2
  -- bounds of each block
  have hsBounds : ∀ c, c ∈ ([ [s0, s1, s2] ] : List (List Int)) →
      ∀ x, x ∈ c → LitBound vals1 x := by
    intro c hc x hx
    simp only [List.mem_singleton] at hc
    subst hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact PosBound_litBound hs0Bound
    · exact PosBound_litBound hs1Bound
    · exact PosBound_litBound hs2Bound
  have hselOKList : ([[s0, s1, s2]] : List (List Int)).all (clauseOK vals1) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact hselOK
  have hselOK2 := all_clauseOK_mono_optVals hlen40_1 B 0 hsBounds hselOKList
  have hselOK3 := all_clauseOK_mono_optVals hlen40_2 B 1 (fun c hc x hx =>
      LitBound_optVals (hsBounds c hc x hx) B 0) hselOK2
  have hselOK4 := all_clauseOK_mono_optVals hlen40_3 B 2 (fun c hc x hx =>
      LitBound_optVals (LitBound_optVals (hsBounds c hc x hx) B 0) B 1) hselOK3
  -- lift opt0, opt1, opt2
  have ho0bounds : ∀ c, c ∈ (encodeOpt s0 B 0 ell (vals.length + 3)).1 →
      ∀ x, x ∈ c → LitBound vals2 x := by
    intro c hc x hx
    have h := encodeOpt_clause_bounds s0 B 0 ell (vals.length + 3) vals1 hlen1 hlen40_1 hs0Bound c hc x hx
    -- h : LitBound (optVals vals1 B 0) x = vals2
    exact h
  have ho0OK2 := all_clauseOK_mono_optVals hlen40_2 B 1 ho0bounds hopt0
  have ho0OK3 := all_clauseOK_mono_optVals hlen40_3 B 2
    (fun c hc x hx => LitBound_optVals (ho0bounds c hc x hx) B 1) ho0OK2
  -- Wait hopt0 under clauseOK (optVals vals1 B 0)=vals2; need lift directly to vals3 and vals4; we applied extra optVals vals2 B1 then B2? Actually ho0OK2 clauseOK vals3 (optVals vals2 B1) yes optVals vals2 B 1 = vals3; then ho0OK3 = clauseOK vals4. good.
  have ho1bounds : ∀ c, c ∈ (encodeOpt s1 B 1 ell (encodeOpt s0 B 0 ell (vals.length + 3)).2).1 →
      ∀ x, x ∈ c → LitBound vals3 x := by
    intro c hc x hx
    exact encodeOpt_clause_bounds s1 B 1 ell _ vals2 hlen2 hlen40_2 hs1Bound2 c hc x hx
  have ho1OK3 := all_clauseOK_mono_optVals hlen40_3 B 2 ho1bounds hopt1
  -- final assemble
  -- goal is encodePlane clauses all clauseOK (planeVals vals k B)
  have hplane : planeVals vals k B = optVals vals3 B 2 := rfl
  rw [hplane]
  simp only [encodePlane]
  change ([[s0, s1, s2]] ++
      (encodeOpt s0 B 0 ell (vals.length + 3)).1 ++
      (encodeOpt s1 B 1 ell (encodeOpt s0 B 0 ell (vals.length + 3)).2).1 ++
      (encodeOpt s2 B 2 ell (encodeOpt s1 B 1 ell
        (encodeOpt s0 B 0 ell (vals.length + 3)).2).2).1).all
      (clauseOK (optVals vals3 B 2)) = true
  rw [List.all_append, List.all_append, List.all_append]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨hselOK4, ho0OK3⟩, ho1OK3⟩, hopt2⟩

theorem baseVals_len40 (u v : Nat) : 40 ≤ (baseVals u v).length := by
  rw [baseVals_length]
  exact Nat.le_add_right 40 20

theorem planeVals_eq_append (vals : List Bool) (k : Nat) (B : List Nat) :
    ∃ extra : List Bool, planeVals vals k B = vals ++ extra := by
  simp only [planeVals]
  rcases optVals_eq_append (vals ++ [k == 0, k == 1, k == 2]) B 0 with ⟨e0, h0⟩
  rcases optVals_eq_append (optVals (vals ++ [k == 0, k == 1, k == 2]) B 0) B 1 with ⟨e1, h1⟩
  rcases optVals_eq_append (optVals (optVals (vals ++ [k == 0, k == 1, k == 2]) B 0) B 1) B 2 with ⟨e2, h2⟩
  refine ⟨[k == 0, k == 1, k == 2] ++ e0 ++ e1 ++ e2, ?_⟩
  rw [h2, h1, h0]
  simp only [List.append_assoc]

theorem buildValsAux_eq_append (bases : List (List Nat)) (choices : List Nat) (vals : List Bool) :
    ∃ extra : List Bool, buildValsAux bases choices vals = vals ++ extra := by
  induction bases generalizing choices vals with
  | nil => exact ⟨[], by simp only [buildValsAux, List.append_nil]⟩
  | cons B bases ih =>
      cases choices with
      | nil => exact ⟨[], by simp only [buildValsAux, List.append_nil]⟩
      | cons k ks =>
          rcases ih ks (planeVals vals k B) with ⟨extra, hextra⟩
          rcases planeVals_eq_append vals k B with ⟨e0, he0⟩
          refine ⟨e0 ++ extra, ?_⟩
          simp only [buildValsAux]
          rw [hextra, he0, List.append_assoc]

theorem xorFold_ext_eq_base (u v : Nat) {vals : List Bool}
    (hvals : ∃ extra, vals = baseVals u v ++ extra) (mask : Nat) :
    xorFold vals (litVars mask) = xorFold (baseVals u v) (litVars mask) := by
  rcases hvals with ⟨extra, rfl⟩
  apply xorFold_append_agree (baseVals_len40 u v)
  intro x hx
  exact litTrue_append_of_posBound hx

theorem encodePlane_clause_bounds (v : Nat) (B : List Nat) (ell : Nat) (k : Nat)
    (vals : List Bool) (hlen : v = vals.length) (hlen40 : 40 ≤ vals.length) :
    ∀ c, c ∈ (encodePlane v B ell).1 → ∀ x, x ∈ c →
      LitBound (planeVals vals k B) x := by
  intro c hc x hx
  let vals1 : List Bool := vals ++ [k == 0, k == 1, k == 2]
  let s0 : Int := Int.ofNat (v + 1)
  let s1 : Int := Int.ofNat (v + 2)
  let s2 : Int := Int.ofNat (v + 3)
  have hlen1 : v + 3 = vals1.length := by
    simp only [vals1, List.length_append, List.length_cons, List.length_nil, hlen]
  -- bounds for selectors in vals1 using offset lemma with vals.length = v
  have hsel0 : PosBound vals1 s0 := by
    have h := PosBound_ofNat_offset vals [k == 0, k == 1, k == 2] (j := 0)
      (show 0 < ([k == 0, k == 1, k == 2] : List Bool).length from Nat.zero_lt_succ 2)
    have hs : s0 = Int.ofNat (vals.length + 0 + 1) := by simp only [s0, hlen, Nat.add_zero]
    rw [hs]; simpa only [vals1] using h
  have hsel1 : PosBound vals1 s1 := by
    have h := PosBound_ofNat_offset vals [k == 0, k == 1, k == 2] (j := 1)
      (show 1 < ([k == 0, k == 1, k == 2] : List Bool).length from
        Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_succ 2))
    have hs : s1 = Int.ofNat (vals.length + 1 + 1) := by
      simp only [s1, hlen]
    rw [hs]; simpa only [vals1] using h
  have hsel2 : PosBound vals1 s2 := by
    have h := PosBound_ofNat_offset vals [k == 0, k == 1, k == 2] (j := 2)
      (show 2 < ([k == 0, k == 1, k == 2] : List Bool).length from Nat.lt_succ_self 2)
    have hs : s2 = Int.ofNat (vals.length + 2 + 1) := by
      simp only [s2, hlen]
    rw [hs]; simpa only [vals1] using h
  have hlen40_1 : 40 ≤ vals1.length := by
    rw [← hlen1]; exact Nat.le_trans hlen40 (by rw [hlen]; exact Nat.le_add_right vals.length 3)
  simp only [encodePlane] at hc
  rw [List.mem_append, List.mem_append, List.mem_append] at hc
  rcases hc with (((hc | hc) | hc) | hc)
  · -- selector clause
    simp only [List.mem_singleton] at hc
    subst hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hb : LitBound vals1 s0 := PosBound_litBound hsel0
      rw [planeVals]; exact LitBound_optVals (LitBound_optVals (LitBound_optVals hb B 0) B 1) B 2
    · have hb : LitBound vals1 s1 := PosBound_litBound hsel1
      rw [planeVals]; exact LitBound_optVals (LitBound_optVals (LitBound_optVals hb B 0) B 1) B 2
    · have hb : LitBound vals1 s2 := PosBound_litBound hsel2
      rw [planeVals]; exact LitBound_optVals (LitBound_optVals (LitBound_optVals hb B 0) B 1) B 2
  · -- option 0
    have hb := encodeOpt_clause_bounds s0 B 0 ell (v + 3) vals1 hlen1 hlen40_1 hsel0 c hc x hx
    change LitBound (optVals vals1 B 0) x at hb
    rw [planeVals]
    exact LitBound_optVals (LitBound_optVals hb B 1) B 2
  · -- option 1
    let vals2 : List Bool := optVals vals1 B 0
    have hlen2 : (encodeOpt s0 B 0 ell (v + 3)).2 = vals2.length := by
      rw [encodeOpt_snd_add s0 B 0 ell (v + 3) vals1 hlen1]
    have hlen40_2 : 40 ≤ vals2.length := Nat.le_trans hlen40_1 (length_le_optVals vals1 B 0)
    have hsel0_2 : PosBound vals2 s0 := PosBound_optVals hsel0 B 0
    have hsel1_2 : PosBound vals2 s1 := PosBound_optVals hsel1 B 0
    have hb := encodeOpt_clause_bounds s1 B 1 ell
      (encodeOpt s0 B 0 ell (v + 3)).2 vals2 hlen2 hlen40_2 hsel1_2 c hc x hx
    change LitBound (optVals vals2 B 1) x at hb
    rw [planeVals]
    exact LitBound_optVals hb B 2
  · -- option 2
    let vals2 : List Bool := optVals vals1 B 0
    have hlen2 : (encodeOpt s0 B 0 ell (v + 3)).2 = vals2.length := by
      rw [encodeOpt_snd_add s0 B 0 ell (v + 3) vals1 hlen1]
    have hlen40_2 : 40 ≤ vals2.length := Nat.le_trans hlen40_1 (length_le_optVals vals1 B 0)
    let vals3 : List Bool := optVals vals2 B 1
    have hlen3 : (encodeOpt s1 B 1 ell (encodeOpt s0 B 0 ell (v + 3)).2).2 = vals3.length := by
      rw [encodeOpt_snd_add s1 B 1 ell _ vals2 hlen2]
    have hlen40_3 : 40 ≤ vals3.length := Nat.le_trans hlen40_2 (length_le_optVals vals2 B 1)
    have hsel2_3 : PosBound vals3 s2 := PosBound_optVals (PosBound_optVals hsel2 B 0) B 1
    have hb := encodeOpt_clause_bounds s2 B 2 ell
      (encodeOpt s1 B 1 ell (encodeOpt s0 B 0 ell (v + 3)).2).2 vals3 hlen3 hlen40_3
      hsel2_3 c hc x hx
    rw [planeVals]
    exact hb


def zip3 {α β γ : Type} : List α → List β → List γ → List (α × β × γ)
  | a :: as, b :: bs, c :: cs => (a, b, c) :: zip3 as bs cs
  | _, _, _ => []

def ChoiceValid (u v : Nat) (B : List Nat) (ell k : Nat) : Prop :=
  (k = 0 ∧ ∀ b, b ∈ B → xorFold (baseVals u v) (litVars (optMask 0 b)) = optRhs 0 ell b) ∨
  (k = 1 ∧ ∀ b, b ∈ B → xorFold (baseVals u v) (litVars (optMask 1 b)) = optRhs 1 ell b) ∨
  (k = 2 ∧ ∀ b, b ∈ B → xorFold (baseVals u v) (litVars (optMask 2 b)) = optRhs 2 ell b)


theorem all_clauseOK_mono_append {vals extra : List Bool} {cs : List (List Int)}
    (hbounds : ∀ c, c ∈ cs → ∀ x, x ∈ c → LitBound vals x)
    (hOK : cs.all (clauseOK vals) = true) :
    cs.all (clauseOK (vals ++ extra)) = true := by
  rw [all_clauseOK_append_of_litBounds (vals := vals) (extra := extra) (cs := cs) hbounds]
  exact hOK


theorem encodePlane_snd_add (v : Nat) (B : List Nat) (ell : Nat) (k : Nat) (vals : List Bool)
    (hlen : v = vals.length) :
    (encodePlane v B ell).2 = (planeVals vals k B).length := by
  let vals1 : List Bool := vals ++ [k == 0, k == 1, k == 2]
  let s0 : Int := Int.ofNat (v + 1)
  let s1 : Int := Int.ofNat (v + 2)
  let s2 : Int := Int.ofNat (v + 3)
  let o0 := encodeOpt s0 B 0 ell (v + 3)
  let o1 := encodeOpt s1 B 1 ell o0.2
  let o2 := encodeOpt s2 B 2 ell o1.2
  have hlenV1 : v + 3 = vals1.length := by
    simp only [vals1, List.length_append, List.length_cons, List.length_nil, hlen]
  have h0 : o0.2 = (optVals vals1 B 0).length :=
    encodeOpt_snd_add s0 B 0 ell (v + 3) vals1 hlenV1
  have h1 : o1.2 = (optVals (optVals vals1 B 0) B 1).length :=
    encodeOpt_snd_add s1 B 1 ell o0.2 (optVals vals1 B 0) h0
  have h2 : o2.2 = (optVals (optVals (optVals vals1 B 0) B 1) B 2).length :=
    encodeOpt_snd_add s2 B 2 ell o1.2 (optVals (optVals vals1 B 0) B 1) h1
  change o2.2 = (planeVals vals k B).length
  rw [show planeVals vals k B = optVals (optVals (optVals vals1 B 0) B 1) B 2 from rfl]
  exact h2

theorem choiceValid_imp_plane (u v : Nat) (B : List Nat) (ell k : Nat) (vals : List Bool)
    (hvals : ∃ extra, vals = baseVals u v ++ extra)
    (hv : ChoiceValid u v B ell k) :
    (k = 0 → ∀ b, b ∈ B →
      xorFold (vals ++ [k == 0, k == 1, k == 2]) (litVars (optMask 0 b)) = optRhs 0 ell b) ∧
    (k = 1 → ∀ b, b ∈ B →
      xorFold (vals ++ [k == 0, k == 1, k == 2]) (litVars (optMask 1 b)) = optRhs 1 ell b) ∧
    (k = 2 → ∀ b, b ∈ B →
      xorFold (vals ++ [k == 0, k == 1, k == 2]) (litVars (optMask 2 b)) = optRhs 2 ell b) := by
  have h_ext : ∀ mask,
      xorFold (vals ++ [k == 0, k == 1, k == 2]) (litVars mask) =
      xorFold (baseVals u v) (litVars mask) := by
    intro mask
    rcases hvals with ⟨extra, hextra⟩
    have hvals2 : vals ++ [k == 0, k == 1, k == 2] =
        baseVals u v ++ (extra ++ [k == 0, k == 1, k == 2]) := by
      rw [hextra, List.append_assoc]
    rw [hvals2]
    apply xorFold_ext_eq_base u v ⟨extra ++ [k == 0, k == 1, k == 2], rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hk0 b hb
    rcases hv with ⟨_, h⟩ | ⟨hk1, _⟩ | ⟨hk2, _⟩
    · rw [h_ext]; exact h b hb
    · subst k; contradiction
    · subst k; contradiction
  · intro hk1 b hb
    rcases hv with ⟨hk0, _⟩ | ⟨_, h⟩ | ⟨hk2, _⟩
    · subst k; contradiction
    · rw [h_ext]; exact h b hb
    · subst k; contradiction
  · intro hk2 b hb
    rcases hv with ⟨hk0, _⟩ | ⟨hk1, _⟩ | ⟨_, h⟩
    · subst k; contradiction
    · subst k; contradiction
    · rw [h_ext]; exact h b hb


theorem choiceValid_lt3 {u v : Nat} {B : List Nat} {ell k : Nat}
    (h : ChoiceValid u v B ell k) : k < 3 := by
  rcases h with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ <;> subst k
  · exact Nat.succ_pos 2
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_succ 2)
  · exact Nat.lt_succ_self 2

theorem buildValsAux_clausesOK (u v : Nat) :
    ∀ (bases : List (List Nat)) (ells : List Nat) (choices : List Nat)
      (v0 : Nat) (vals : List Bool),
      bases.length = ells.length →
      bases.length = choices.length →
      v0 = vals.length →
      40 ≤ vals.length →
      (∃ extra, vals = baseVals u v ++ extra) →
      (∀ B ell k, (B, ell, k) ∈ zip3 bases ells choices → ChoiceValid u v B ell k) →
      (genClausesAux bases ells v0).1.all
        (clauseOK (buildValsAux bases choices vals)) = true := by
  intro bases
  induction bases with
  | nil =>
      intro ells choices v0 vals hlen1 hlen2 hlen0 hlen40 hvals hv
      cases ells with
      | nil =>
          simp only [genClausesAux, buildValsAux, List.all_nil]
      | cons e es =>
          simp only [List.length_nil, List.length_cons] at hlen1
          exact absurd hlen1.symm (Nat.succ_ne_zero es.length)
  | cons B bases ih =>
      intro ells choices v0 vals hlen1 hlen2 hlen0 hlen40 hvals hv
      cases ells with
      | nil =>
          simp only [List.length_cons, List.length_nil] at hlen1
          exact absurd hlen1 (Nat.succ_ne_zero bases.length)
      | cons e es =>
          cases choices with
          | nil =>
              simp only [List.length_cons, List.length_nil] at hlen2
              exact absurd hlen2 (Nat.succ_ne_zero bases.length)
          | cons k ks =>
              simp only [List.length_cons] at hlen1 hlen2
              have hlen1' : bases.length = es.length := Nat.succ.inj hlen1
              have hlen2' : bases.length = ks.length := Nat.succ.inj hlen2
              have hvHead : ChoiceValid u v B e k := by
                apply hv B e k
                simp only [zip3, List.mem_cons, true_or]
              have hvTail : ∀ B' ell' k', (B', ell', k') ∈ zip3 bases es ks →
                  ChoiceValid u v B' ell' k' := by
                intro B' ell' k' hmem
                apply hv B' ell' k'
                simp only [zip3, List.mem_cons]
                exact Or.inr hmem
              have hklt : k < 3 := choiceValid_lt3 hvHead
              have hcond := choiceValid_imp_plane u v B e k vals hvals hvHead
              have hplane := encodePlane_clausesOK v0 B e k vals hlen0 hlen40 hklt
                hcond.1 hcond.2.1 hcond.2.2
              let p := encodePlane v0 B e
              let currVals := planeVals vals k B
              have hlenCurr : p.2 = currVals.length :=
                encodePlane_snd_add v0 B e k vals hlen0
              have hlen40Curr : 40 ≤ currVals.length := by
                rcases planeVals_eq_append vals k B with ⟨e0, he0⟩
                have hcurr : currVals = vals ++ e0 := he0
                rw [hcurr, List.length_append]
                exact Nat.le_trans hlen40 (Nat.le_add_right vals.length e0.length)
              have hvalsCurr : ∃ extra, currVals = baseVals u v ++ extra := by
                rcases hvals with ⟨ex, hex⟩
                rcases planeVals_eq_append vals k B with ⟨e0, he0⟩
                refine ⟨ex ++ e0, ?_⟩
                rw [show currVals = vals ++ e0 from he0, hex, List.append_assoc]
              have htail := ih es ks p.2 currVals hlen1' hlen2' hlenCurr hlen40Curr
                hvalsCurr hvTail
              -- goal
              change (genClausesAux (B :: bases) (e :: es) v0).1.all
                (clauseOK (buildValsAux (B :: bases) (k :: ks) vals)) = true
              simp only [genClausesAux, buildValsAux]
              -- goal now (p.1 ++ rest.1).all clauseOK (buildValsAux bases ks currVals)
              change ((encodePlane v0 B e).1 ++
                  (genClausesAux bases es (encodePlane v0 B e).2).1).all
                  (clauseOK (buildValsAux bases ks (planeVals vals k B))) = true
              rw [List.all_append, Bool.and_eq_true]
              constructor
              · rcases buildValsAux_eq_append bases ks (planeVals vals k B) with ⟨extraF, hextraF⟩
                rw [hextraF]
                apply all_clauseOK_mono_append (vals := planeVals vals k B) (extra := extraF)
                · intro c hc x hx
                  exact encodePlane_clause_bounds v0 B e k vals hlen0 hlen40 c hc x hx
                · exact hplane
              · exact htail

theorem baseVals_getD_lt60 (u v : Nat) {i : Nat} (hi40 : 40 ≤ i) (hi60 : i < 60) :
    (baseVals u v).getD i false = (u.testBit (i - 40) != v.testBit (i - 40)) := by
  unfold baseVals
  have hlenU : ((List.range 20).map (fun i => u.testBit i)).length = 20 := by
    simp only [List.length_map, List.length_range]
  have hlenV : ((List.range 20).map (fun i => v.testBit i)).length = 20 := by
    simp only [List.length_map, List.length_range]
  have hlenUV : (((List.range 20).map (fun i => u.testBit i)) ++
      ((List.range 20).map (fun i => v.testBit i))).length = 40 := by
    simp only [List.length_append, hlenU, hlenV]
  rw [getD_append_mid (((List.range 20).map (fun i => u.testBit i)) ++
      ((List.range 20).map (fun i => v.testBit i)))
      ((List.range 20).map (fun i => u.testBit i != v.testBit i)) false
      (by simpa only [hlenUV] using hi40)
      (by simp only [hlenUV, List.length_map, List.length_range]; exact hi60)]
  rw [hlenUV]
  exact getD_map_range _ false 20 (i - 40)
    (Nat.sub_lt_left_of_lt_add hi40 (by simpa only [Nat.add_comm] using hi60))

theorem litTrue_base_pos60 (u v : Nat) {j : Nat} (hj : j < 60) :
    litTrue (baseVals u v) (Int.ofNat (j + 1)) =
      if j < 20 then u.testBit j
      else if j < 40 then v.testBit (j - 20)
      else (u.testBit (j - 40) != v.testBit (j - 40)) := by
  unfold litTrue
  have hxpos : (0 : Int) < Int.ofNat (j + 1) := Int.natCast_pos.mpr (Nat.succ_pos j)
  rw [if_pos hxpos]
  have hidx : (Int.ofNat (j + 1)).toNat - 1 = j := by
    change (j + 1) - 1 = j
    exact Nat.succ_sub_one j
  rw [hidx]
  by_cases h20 : j < 20
  · rw [if_pos h20]
    exact baseVals_getD_lt20 u v h20
  · rw [if_neg h20]
    by_cases h40 : j < 40
    · rw [if_pos h40]
      exact baseVals_getD_lt40 u v (Nat.le_of_not_lt h20) h40
    · rw [if_neg h40]
      exact baseVals_getD_lt60 u v (Nat.le_of_not_lt h40) hj

theorem litTrue_neg_ofNat (vals : List Bool) {k : Nat} (hk : 0 < k) :
    litTrue vals (-(Int.ofNat k)) = !(litTrue vals (Int.ofNat k)) := by
  apply litTrue_neg_pos vals
  exact Int.natCast_pos.mpr hk

theorem any_testBit_range_of_ne_zero_lt {u : Nat} (hu0 : u ≠ 0) (hlt : u < 2 ^ 20) :
    (List.range 20).any (fun j => u.testBit j) = true := by
  by_contra h
  have hnot : ¬ ((List.range 20).any (fun j => u.testBit j) = true) := h
  have hfalse : ∀ j, j < 20 → u.testBit j = false := by
    intro j hj
    cases hb : u.testBit j with
    | false => rfl
    | true =>
        have : (List.range 20).any (fun j => u.testBit j) = true :=
          List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, hb⟩
        exact absurd this hnot
  have hall : ∀ i, u.testBit i = false := by
    intro i
    by_cases hi : i < 20
    · exact hfalse i hi
    · have hle : 20 ≤ i := Nat.le_of_not_lt hi
      have hpow : 2 ^ 20 ≤ 2 ^ i := Nat.pow_le_pow_right (by exact Nat.zero_lt_succ 1) hle
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hpow)
  exact hu0 (Nat.zero_of_testBit_eq_false hall)

theorem clauseOK_U (u v : Nat) (hu0 : u ≠ 0) (hlt : u < 2 ^ 20) :
    clauseOK (baseVals u v) uClause = true := by
  unfold clauseOK uClause
  rw [List.any_eq_true]
  rcases List.any_eq_true.mp (any_testBit_range_of_ne_zero_lt hu0 hlt) with ⟨j, hj, hbit⟩
  refine ⟨Int.ofNat (j + 1), ?_, ?_⟩
  · rw [List.mem_map]
    exact ⟨j, hj, rfl⟩
  · have hj40 : j < 40 := Nat.lt_of_lt_of_le (List.mem_range.mp hj) (Nat.le_add_right 20 20)
    rw [litTrue_base_pos u v hj40]
    rw [if_pos (List.mem_range.mp hj)]
    exact hbit

theorem clauseOK_V (u v : Nat) (hv0 : v ≠ 0) (hlt : v < 2 ^ 20) :
    clauseOK (baseVals u v) vClause = true := by
  unfold clauseOK vClause
  rw [List.any_eq_true]
  rcases List.any_eq_true.mp (any_testBit_range_of_ne_zero_lt hv0 hlt) with ⟨j, hj, hbit⟩
  refine ⟨Int.ofNat (j + 21), ?_, ?_⟩
  · rw [List.mem_map]
    exact ⟨j, hj, rfl⟩
  · have hjlt : j < 20 := List.mem_range.mp hj
    have h40 : j + 20 < 40 := by
      have := Nat.add_lt_add_right hjlt 20
      simpa only [Nat.add_comm] using this
    rw [litTrue_base_pos u v h40]
    rw [if_neg (by
      have hle : 20 ≤ j + 20 := Nat.le_add_left 20 j
      exact Nat.not_lt.mpr hle)]
    have hsub : j + 20 - 20 = j := Nat.add_sub_cancel j 20
    rw [hsub]
    exact hbit


theorem LitBound_ofNat_pos {vals : List Bool} {k : Nat} (hk : 0 < k)
    (hle : k ≤ vals.length) : LitBound vals (Int.ofNat k) := by
  unfold LitBound
  have hpos : (0 : Int) < Int.ofNat k := Int.natCast_pos.mpr hk
  rw [if_pos hpos]
  have hto : (Int.ofNat k).toNat = k := rfl
  rw [hto]
  exact Nat.lt_of_lt_of_le (Nat.sub_one_lt (Nat.ne_of_gt hk)) hle

theorem LitBound_neg_ofNat_pos {vals : List Bool} {k : Nat} (hk : 0 < k)
    (hle : k ≤ vals.length) : LitBound vals (-(Int.ofNat k)) := by
  apply LitBound_neg_of_pos (x := Int.ofNat k) (Int.natCast_pos.mpr hk)
  exact LitBound_ofNat_pos hk hle

theorem exists_testBit_ne_of_lt {a b : Nat} (ha : a < 2 ^ 20) (hb : b < 2 ^ 20)
    (hne : a ≠ b) : ∃ i, i < 20 ∧ a.testBit i ≠ b.testBit i := by
  by_contra h
  have hall : ∀ i, a.testBit i = b.testBit i := by
    intro i
    by_cases hi : i < 20
    · have hnot : ¬ (a.testBit i ≠ b.testBit i) := by
        intro hd
        exact h ⟨i, hi, hd⟩
      exact Classical.byContradiction (fun hne' => hnot hne')
    · have hle : 20 ≤ i := Nat.le_of_not_lt hi
      have hpow : 2 ^ 20 ≤ 2 ^ i := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hle
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow)]
  exact hne (Nat.eq_of_testBit_eq hall)

theorem le_add_left_of_le {a b c : Nat} (h : a ≤ b) : a ≤ c + b :=
  Nat.le_trans h (Nat.le_add_left b c)

theorem le_add_right_of_le {a b c : Nat} (h : a ≤ b) : a ≤ b + c :=
  Nat.le_trans h (Nat.le_add_right b c)

theorem clauseOK_D (u v : Nat) (hu_lt : u < 2 ^ 20) (hv_lt : v < 2 ^ 20)
    (huv : u ≠ v) :
    clauseOK (baseVals u v) dClause = true := by
  unfold clauseOK dClause
  rw [List.any_eq_true]
  rcases exists_testBit_ne_of_lt hu_lt hv_lt huv with ⟨i, hi, hbit⟩
  refine ⟨Int.ofNat (i + 41), ?_, ?_⟩
  · rw [List.mem_map]
    exact ⟨i, List.mem_range.mpr hi, rfl⟩
  · have hj60 : i + 40 < 60 := by
      have := Nat.add_lt_add_right hi 40
      simpa only [Nat.add_comm] using this
    have h40 : ¬ (i + 40 < 40) := by
      exact Nat.not_lt.mpr (Nat.le_add_left 40 i)
    have h20 : ¬ (i + 40 < 20) := by
      exact Nat.not_lt.mpr (le_add_left_of_le (a := 20) (b := 40) (c := i) (Nat.le_add_right 20 20))
    have hlit : litTrue (baseVals u v) (Int.ofNat (i + 41)) =
        (u.testBit i != v.testBit i) := by
      have h := litTrue_base_pos60 u v (j := i + 40) hj60
      have h1 : Int.ofNat ((i + 40) + 1) = Int.ofNat (i + 41) := rfl
      rw [h1] at h
      have hsub : i + 40 - 40 = i := Nat.add_sub_cancel i 40
      simpa only [h20, h40, if_false, hsub] using h
    rw [hlit]
    cases hu : u.testBit i <;> cases hv : v.testBit i
    · exact absurd (by rw [hu, hv]) hbit
    · rfl
    · rfl
    · exact absurd (by rw [hu, hv]) hbit

theorem xorClauses_OK (u v : Nat) :
    xorClauses.all (clauseOK (baseVals u v)) = true := by
  unfold xorClauses
  rw [List.all_flatMap]
  apply List.all_eq_true.mpr
  intro i hi
  have hi20 : i < 20 := List.mem_range.mp hi
  let a : Int := Int.ofNat (i + 1)
  let b : Int := Int.ofNat (i + 21)
  let z : Int := Int.ofNat (i + 41)
  have hapos : 0 < a := Int.natCast_pos.mpr (Nat.succ_pos i)
  have hbpos : 0 < b := Int.natCast_pos.mpr (by
    have := Nat.succ_pos (i + 20); simpa only [Nat.add_assoc] using this)
  have hzpos : 0 < z := Int.natCast_pos.mpr (by
    have := Nat.succ_pos (i + 40); simpa only [Nat.add_assoc] using this)
  have hlit_a : litTrue (baseVals u v) a = u.testBit i := by
    have h := litTrue_base_pos u v (j := i) (Nat.lt_of_lt_of_le hi20 (Nat.le_add_right 20 20))
    simpa only [a, if_pos hi20] using h
  have hlit_b : litTrue (baseVals u v) b = v.testBit i := by
    have hj40 : i + 20 < 40 := by
      have := Nat.add_lt_add_right hi20 20; simpa only [Nat.add_comm] using this
    have h := litTrue_base_pos u v (j := i + 20) hj40
    have hnot : ¬ (i + 20 < 20) := Nat.not_lt.mpr (Nat.le_add_left 20 i)
    have hb_eq : b = Int.ofNat ((i + 20) + 1) := by simp only [b, Nat.add_assoc]
    rw [hb_eq]
    have hsub : i + 20 - 20 = i := Nat.add_sub_cancel i 20
    simpa only [hnot, if_false, hsub] using h
  have hlit_z : litTrue (baseVals u v) z = (u.testBit i != v.testBit i) := by
    have hj60 : i + 40 < 60 := by
      have := Nat.add_lt_add_right hi20 40; simpa only [Nat.add_comm] using this
    have hnot20 : ¬ (i + 40 < 20) := Nat.not_lt.mpr
      (le_add_left_of_le (a := 20) (b := 40) (c := i) (Nat.le_add_right 20 20))
    have hnot40 : ¬ (i + 40 < 40) := Nat.not_lt.mpr (Nat.le_add_left 40 i)
    have h := litTrue_base_pos60 u v (j := i + 40) hj60
    have hz_eq : z = Int.ofNat ((i + 40) + 1) := rfl
    rw [hz_eq]
    have hsub : i + 40 - 40 = i := Nat.add_sub_cancel i 40
    simpa only [hnot20, hnot40, if_false, hsub] using h
  apply xor4_clauseOK _ a b z hapos hbpos hzpos
  rw [hlit_z, hlit_a, hlit_b]


theorem PosBound_ofNat_pos {vals : List Bool} {k : Nat} (hk : 0 < k)
    (hle : k ≤ vals.length) : PosBound vals (Int.ofNat k) := by
  refine ⟨Int.natCast_pos.mpr hk, ?_⟩
  have hto : (Int.ofNat k).toNat = k := rfl
  rw [hto]
  exact Nat.lt_of_lt_of_le (Nat.sub_one_lt (Nat.ne_of_gt hk)) hle

theorem le60_of_lt20 {i : Nat} (hi : i < 20) : i + 1 ≤ 60 := by
  exact Nat.le_trans (Nat.succ_le_of_lt hi)
    (Nat.le_trans (Nat.le_refl 20) (Nat.le_trans (Nat.le_add_right 20 20) (Nat.le_add_right 40 20)))

theorem le60_of_lt20_add {i k : Nat} (hi : i < 20) (hk1 : 20 ≤ k) (hk2 : k ≤ 40) :
    i + 1 + k ≤ 60 := by
  have h1 : i + 1 ≤ 20 := Nat.succ_le_of_lt hi
  have h2 : i + 1 + k ≤ 20 + 40 := Nat.add_le_add h1 hk2
  exact Nat.le_trans h2 (Nat.le_refl 60)

theorem prefixClauses_bounds (u v : Nat) :
    ∀ c, c ∈ prefixClauses → ∀ x, x ∈ c → LitBound (baseVals u v) x := by
  intro c hc x hx
  have hlen : (baseVals u v).length = 60 := baseVals_length u v
  unfold prefixClauses at hc
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · subst hc
    unfold uClause at hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    apply LitBound_ofNat_pos (k := i + 1)
    · exact Nat.succ_pos i
    · rw [hlen]; exact le60_of_lt20 hi
  · subst hc
    unfold vClause at hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    apply LitBound_ofNat_pos (k := i + 21)
    · exact Nat.succ_pos (i + 20)
    · rw [hlen]
      have h := Nat.add_lt_add_right hi 21
      have hle : i + 21 ≤ 40 := Nat.le_of_lt_succ (by simpa only [Nat.add_assoc] using h)
      exact Nat.le_trans hle (Nat.le_trans (Nat.le_add_right 40 20) (Nat.le_refl 60))
  · unfold xorClauses at hc
    rw [List.mem_flatMap] at hc
    rcases hc with ⟨i, hi, hci⟩
    have hi20 : i < 20 := List.mem_range.mp hi
    let a : Int := Int.ofNat (i + 1)
    let b : Int := Int.ofNat (i + 21)
    let z : Int := Int.ofNat (i + 41)
    have haP : PosBound (baseVals u v) a := by
      apply PosBound_ofNat_pos (k := i + 1) (vals := baseVals u v)
      · exact Nat.succ_pos i
      · rw [hlen]; exact le60_of_lt20 hi20
    have hbP : PosBound (baseVals u v) b := by
      apply PosBound_ofNat_pos (k := i + 21) (vals := baseVals u v)
      · exact Nat.succ_pos (i + 20)
      · rw [hlen]
        have h := Nat.add_lt_add_right hi20 21
        have hle : i + 21 ≤ 40 := Nat.le_of_lt_succ (by simpa only [Nat.add_assoc] using h)
        exact Nat.le_trans hle (Nat.le_trans (Nat.le_add_right 40 20) (Nat.le_refl 60))
    have hzP : PosBound (baseVals u v) z := by
      apply PosBound_ofNat_pos (k := i + 41) (vals := baseVals u v)
      · exact Nat.succ_pos (i + 40)
      · rw [hlen]
        have h := Nat.add_lt_add_right hi20 41
        have hle : i + 41 ≤ 60 := Nat.le_of_lt_succ (by simpa only [Nat.add_assoc] using h)
        exact hle
    exact xor4_litBounds haP hbP hzP c hci x hx
  · subst hc
    unfold dClause at hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    apply LitBound_ofNat_pos (k := i + 41)
    · exact Nat.succ_pos (i + 40)
    · rw [hlen]
      have h := Nat.add_lt_add_right hi 41
      have hle : i + 41 ≤ 60 := Nat.le_of_lt_succ (by simpa only [Nat.add_assoc] using h)
      exact hle

theorem prefixClauses_OK (u v : Nat) (hu_lt : u < 2 ^ 20) (hv_lt : v < 2 ^ 20)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) :
    prefixClauses.all (clauseOK (baseVals u v)) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  unfold prefixClauses at hc
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · subst hc
    exact clauseOK_U u v hu0 hu_lt
  · subst hc
    exact clauseOK_V u v hv0 hv_lt
  · exact List.all_eq_true.mp (xorClauses_OK u v) c hc
  · subst hc
    exact clauseOK_D u v hu_lt hv_lt huv

def cond0B (u v : Nat) (B : List Nat) : Bool :=
  B.all (fun b => !(xorFold (baseVals u v) (litVars (optMask 0 b))))

def cond1B (u v : Nat) (B : List Nat) : Bool :=
  B.all (fun b => !(xorFold (baseVals u v) (litVars (optMask 1 b))))

def cond2B (u v : Nat) (B : List Nat) (ell : Nat) : Bool :=
  B.all (fun b => (xorFold (baseVals u v) (litVars (optMask 2 b))) == optRhs 2 ell b)

def planeCondB (u v : Nat) (B : List Nat) (ell : Nat) : Bool :=
  cond0B u v B || cond1B u v B || cond2B u v B ell

def chooseKindB (u v : Nat) (B : List Nat) (ell : Nat) : Nat :=
  if cond0B u v B = true then 0
  else if cond1B u v B = true then 1
  else 2

theorem chooseKindB_valid (u v : Nat) (B : List Nat) (ell : Nat)
    (h : planeCondB u v B ell = true) :
    ChoiceValid u v B ell (chooseKindB u v B ell) := by
  unfold chooseKindB
  by_cases h0 : cond0B u v B = true
  · rw [if_pos h0]
    left
    refine ⟨rfl, ?_⟩
    intro b hb
    have hb' : (!(xorFold (baseVals u v) (litVars (optMask 0 b)))) = true :=
      List.all_eq_true.mp h0 b hb
    cases hx : xorFold (baseVals u v) (litVars (optMask 0 b)) with
    | false => rfl
    | true =>
        rw [hx] at hb'
        contradiction
  · rw [if_neg h0]
    by_cases h1 : cond1B u v B = true
    · rw [if_pos h1]
      right; left
      refine ⟨rfl, ?_⟩
      intro b hb
      have hb' : (!(xorFold (baseVals u v) (litVars (optMask 1 b)))) = true :=
        List.all_eq_true.mp h1 b hb
      cases hx : xorFold (baseVals u v) (litVars (optMask 1 b)) with
      | false => rfl
      | true =>
          rw [hx] at hb'
          contradiction
    · rw [if_neg h1]
      have h0f : cond0B u v B = false := Bool.eq_false_iff.mpr h0
      have h1f : cond1B u v B = false := Bool.eq_false_iff.mpr h1
      have h2 : cond2B u v B ell = true := by
        unfold planeCondB at h
        rw [h0f, h1f] at h
        simpa only [Bool.false_or] using h
      right; right
      refine ⟨rfl, ?_⟩
      intro b hb
      have hb' : (xorFold (baseVals u v) (litVars (optMask 2 b)) == optRhs 2 ell b) = true :=
        List.all_eq_true.mp h2 b hb
      exact beq_iff_eq.mp hb'

def chooseList (u v : Nat) : List (List Nat) → List Nat → List Nat
  | [], [] => []
  | B :: Bs, e :: es => chooseKindB u v B e :: chooseList u v Bs es
  | _, _ => []

theorem chooseList_valid (u v : Nat) :
    ∀ (bases : List (List Nat)) (ells : List Nat),
      (∀ B ell, (B, ell) ∈ bases.zip ells → planeCondB u v B ell = true) →
      ∀ B ell k, (B, ell, k) ∈ zip3 bases ells (chooseList u v bases ells) →
        ChoiceValid u v B ell k := by
  intro bases
  induction bases with
  | nil =>
      intro ells h B ell k hmem
      cases ells with
      | nil =>
          simp only [chooseList, zip3, List.not_mem_nil] at hmem
      | cons e es =>
          simp only [chooseList, zip3, List.not_mem_nil] at hmem
  | cons B bases ih =>
      intro ells h B' ell' k hmem
      cases ells with
      | nil =>
          simp only [chooseList, zip3, List.not_mem_nil] at hmem
      | cons e es =>
          simp only [chooseList, zip3, List.mem_cons] at hmem
          rcases hmem with hhead | htail
          · have hBe : planeCondB u v B e = true := by
              apply h B e
              simp only [List.zip_cons_cons, List.mem_cons, true_or]
            -- hhead : (B', ell', k) = (B, e, chooseKindB u v B e)
            have h1 : B' = B := congrArg Prod.fst hhead
            have h2 : ell' = e := congrArg (fun p => p.2.1) hhead
            have h3 : k = chooseKindB u v B e := congrArg (fun p => p.2.2) hhead
            subst B'
            subst ell'
            subst k
            exact chooseKindB_valid u v B e hBe
          · apply ih es ?_ B' ell' k htail
            intro B'' ell'' hzip
            apply h B'' ell''
            simp only [List.zip_cons_cons, List.mem_cons]
            exact Or.inr hzip

theorem genClauses_clausesOK (u v : Nat) (hu_lt : u < 2 ^ 20) (hv_lt : v < 2 ^ 20)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v)
    (hcond : ∀ B ell, (B, ell) ∈ coreBases.zip coreElls → planeCondB u v B ell = true) :
    clausesOK (buildVals u v (chooseList u v coreBases coreElls)) genClauses = true := by
  let choices := chooseList u v coreBases coreElls
  have hvalid := chooseList_valid u v coreBases coreElls hcond
  have hlenCE : coreBases.length = coreElls.length := rfl
  have hlenCC : coreBases.length = choices.length := rfl
  have h0len : 60 = (baseVals u v).length := (baseVals_length u v).symm
  have h40 : 40 ≤ (baseVals u v).length := baseVals_len40 u v
  have hvals : ∃ extra, baseVals u v = baseVals u v ++ extra :=
    ⟨[], by simp only [List.append_nil]⟩
  have hrest := buildValsAux_clausesOK u v coreBases coreElls choices 60 (baseVals u v)
    hlenCE hlenCC h0len h40 hvals hvalid
  -- now genClauses = prefixClauses ++ rest
  unfold genClauses clausesOK
  rw [List.all_append, Bool.and_eq_true]
  constructor
  · -- lift prefix OK from baseVals to buildVals
    rcases buildValsAux_eq_append coreBases choices (baseVals u v) with ⟨extra, hextra⟩
    have hfin : buildVals u v choices = baseVals u v ++ extra := by
      change buildValsAux coreBases choices (baseVals u v) = _
      exact hextra
    rw [hfin]
    apply all_clauseOK_mono_append (vals := baseVals u v) (extra := extra)
    · exact prefixClauses_bounds u v
    · exact prefixClauses_OK u v hu_lt hv_lt hu0 hv0 huv
  · exact hrest


theorem litVars_ne_zero {mask : Nat} {x : Int} (hx : x ∈ litVars mask) : x ≠ 0 := by
  have hpos := (litVars_bound hx).1
  intro hzero
  rw [hzero] at hpos
  exact Int.lt_irrefl 0 hpos

theorem ofNat_succ_ne_zero (k : Nat) : Int.ofNat (k + 1) ≠ 0 :=
  Int.natCast_ne_zero.mpr (Nat.succ_ne_zero k)

theorem xor4_lits_ne_zero {a b z : Int} (ha : a ≠ 0) (hb : b ≠ 0) (hz : z ≠ 0) :
    ∀ c, c ∈ xor4 a b z → ∀ x, x ∈ c → x ≠ 0 := by
  intro c hc x hx
  have hna : -a ≠ 0 := Int.neg_ne_zero.mpr ha
  have hnb : -b ≠ 0 := Int.neg_ne_zero.mpr hb
  have hnz : -z ≠ 0 := Int.neg_ne_zero.mpr hz
  simp only [xor4, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  all_goals
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
  all_goals first
    | exact ha | exact hb | exact hz
    | exact hna | exact hnb | exact hnz

theorem encodeChain_lits_ne_zero (sel : Int) (rhs : Bool) :
    ∀ (ls : List Int) (cur : Int) (v : Nat),
      sel ≠ 0 → cur ≠ 0 → (∀ l, l ∈ ls → l ≠ 0) →
      ∀ c, c ∈ (encodeChain sel rhs cur ls v).1 → ∀ x, x ∈ c → x ≠ 0 := by
  intro ls
  induction ls with
  | nil =>
      intro cur v hsel hcur _ c hc x hx
      have hns : -sel ≠ 0 := Int.neg_ne_zero.mpr hsel
      have hnc : -cur ≠ 0 := Int.neg_ne_zero.mpr hcur
      cases rhs <;> simp only [encodeChain, Bool.false_eq_true, if_false, if_true,
        List.mem_singleton] at hc
      · subst hc
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact hns
        · exact hnc
      · subst hc
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact hns
        · exact hcur
  | cons l ls ih =>
      intro cur v hsel hcur hlits c hc x hx
      have hlne : l ≠ 0 := hlits l (by simp only [List.mem_cons, true_or])
      have hz : Int.ofNat (v + 1) ≠ 0 := ofNat_succ_ne_zero v
      have htail : ∀ y, y ∈ ls → y ≠ 0 :=
        fun y hy => hlits y (by simp only [List.mem_cons]; exact Or.inr hy)
      simp only [encodeChain] at hc
      rw [List.mem_append] at hc
      rcases hc with hc1 | hc2
      · exact xor4_lits_ne_zero hcur hlne hz c hc1 x hx
      · exact ih (Int.ofNat (v + 1)) (v + 1) hsel hz htail c hc2 x hx

theorem encodeEq_lits_ne_zero (sel : Int) (mask : Nat) (rhs : Bool) (v : Nat) :
    sel ≠ 0 → ∀ c, c ∈ (encodeEq sel mask rhs v).1 → ∀ x, x ∈ c → x ≠ 0 := by
  intro hsel c hc x hx
  unfold encodeEq at hc
  generalize hlv : litVars mask = L at hc
  cases L with
  | nil =>
      have hns : -sel ≠ 0 := Int.neg_ne_zero.mpr hsel
      cases rhs with
      | false => simp only [Bool.false_eq_true, if_false] at hc; contradiction
      | true =>
          simp only [if_true, List.mem_singleton] at hc
          subst hc
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          subst hx
          exact hns
  | cons x0 xs =>
      cases xs with
      | nil =>
          have hx0 : x0 ≠ 0 := litVars_ne_zero (by rw [hlv]; simp only [List.mem_cons, true_or])
          have hns : -sel ≠ 0 := Int.neg_ne_zero.mpr hsel
          have hnx0 : -x0 ≠ 0 := Int.neg_ne_zero.mpr hx0
          cases rhs <;> simp only [Bool.false_eq_true, if_false, if_true, List.mem_singleton] at hc
          · subst hc
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
            rcases hx with rfl | rfl
            · exact hns
            · exact hnx0
          · subst hc
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
            rcases hx with rfl | rfl
            · exact hns
            · exact hx0
      | cons y ys =>
          have hx0 : x0 ≠ 0 := litVars_ne_zero (by rw [hlv]; simp only [List.mem_cons, true_or])
          have hlits : ∀ z, z ∈ y :: ys → z ≠ 0 := by
            intro z hz
            exact litVars_ne_zero (by rw [hlv]; exact List.mem_cons_of_mem x0 hz)
          exact encodeChain_lits_ne_zero sel rhs (y :: ys) x0 v hsel hx0 hlits c hc x hx

theorem encodeOpt_lits_ne_zero (sel : Int) (B : List Nat) (kind : Nat) (ell : Nat) :
    ∀ (v : Nat), sel ≠ 0 →
      ∀ c, c ∈ (encodeOpt sel B kind ell v).1 → ∀ x, x ∈ c → x ≠ 0 := by
  induction B with
  | nil =>
      intro v hsel c hc
      simp only [encodeOpt] at hc
      contradiction
  | cons b bs ih =>
      intro v hsel c hc x hx
      simp only [encodeOpt] at hc
      rw [List.mem_append] at hc
      rcases hc with hc1 | hc2
      · exact encodeEq_lits_ne_zero sel (optMask kind b) (optRhs kind ell b) v hsel c hc1 x hx
      · exact ih _ hsel c hc2 x hx

theorem encodePlane_lits_ne_zero (v : Nat) (B : List Nat) (ell : Nat) :
    ∀ c, c ∈ (encodePlane v B ell).1 → ∀ x, x ∈ c → x ≠ 0 := by
  intro c hc x hx
  let s0 : Int := Int.ofNat (v + 1)
  let s1 : Int := Int.ofNat (v + 2)
  let s2 : Int := Int.ofNat (v + 3)
  have hs0 : s0 ≠ 0 := ofNat_succ_ne_zero v
  have hs1 : s1 ≠ 0 := by
    have : s1 = Int.ofNat ((v + 1) + 1) := rfl
    rw [this]; exact ofNat_succ_ne_zero (v + 1)
  have hs2 : s2 ≠ 0 := by
    have : s2 = Int.ofNat ((v + 2) + 1) := rfl
    rw [this]; exact ofNat_succ_ne_zero (v + 2)
  simp only [encodePlane] at hc
  rw [List.mem_append, List.mem_append, List.mem_append] at hc
  rcases hc with (((hc | hc) | hc) | hc)
  · simp only [List.mem_singleton] at hc
    subst hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hs0
    · exact hs1
    · exact hs2
  · exact encodeOpt_lits_ne_zero s0 B 0 ell (v + 3) hs0 c hc x hx
  · exact encodeOpt_lits_ne_zero s1 B 1 ell _ hs1 c hc x hx
  · exact encodeOpt_lits_ne_zero s2 B 2 ell _ hs2 c hc x hx

theorem genClausesAux_lits_ne_zero :
    ∀ (bases : List (List Nat)) (ells : List Nat) (v0 : Nat),
      ∀ c, c ∈ (genClausesAux bases ells v0).1 → ∀ x, x ∈ c → x ≠ 0
  | [], [], _, c, hc, x, hx => by simp only [genClausesAux] at hc; contradiction
  | [], _ :: _, _, c, hc, x, hx => by simp only [genClausesAux] at hc; contradiction
  | B :: bases, [], v0, c, hc, x, hx => by simp only [genClausesAux] at hc; contradiction
  | B :: bases, e :: es, v0, c, hc, x, hx => by
      simp only [genClausesAux] at hc
      rw [List.mem_append] at hc
      rcases hc with hc1 | hc2
      · exact encodePlane_lits_ne_zero v0 B e c hc1 x hx
      · exact genClausesAux_lits_ne_zero bases es (encodePlane v0 B e).2 c hc2 x hx

theorem prefixClauses_lits_ne_zero :
    ∀ c, c ∈ prefixClauses → ∀ x, x ∈ c → x ≠ 0 := by
  intro c hc x hx
  unfold prefixClauses at hc
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · subst hc
    unfold uClause at hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact ofNat_succ_ne_zero i
  · subst hc
    unfold vClause at hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have : Int.ofNat (i + 21) = Int.ofNat ((i + 20) + 1) := rfl
    rw [this]; exact ofNat_succ_ne_zero (i + 20)
  · unfold xorClauses at hc
    rw [List.mem_flatMap] at hc
    rcases hc with ⟨i, hi, hci⟩
    have ha : Int.ofNat (i + 1) ≠ 0 := ofNat_succ_ne_zero i
    have hb : Int.ofNat (i + 21) ≠ 0 := by
      have : Int.ofNat (i + 21) = Int.ofNat ((i + 20) + 1) := rfl
      rw [this]; exact ofNat_succ_ne_zero (i + 20)
    have hz : Int.ofNat (i + 41) ≠ 0 := by
      have : Int.ofNat (i + 41) = Int.ofNat ((i + 40) + 1) := rfl
      rw [this]; exact ofNat_succ_ne_zero (i + 40)
    exact xor4_lits_ne_zero ha hb hz c hci x hx
  · subst hc
    unfold dClause at hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have : Int.ofNat (i + 41) = Int.ofNat ((i + 40) + 1) := rfl
    rw [this]; exact ofNat_succ_ne_zero (i + 40)

theorem genClauses_lits_ne_zero :
    ∀ c, c ∈ genClauses → ∀ x, x ∈ c → x ≠ 0 := by
  intro c hc x hx
  unfold genClauses at hc
  rw [List.mem_append] at hc
  rcases hc with hc1 | hc2
  · exact prefixClauses_lits_ne_zero c hc1 x hx
  · exact genClausesAux_lits_ne_zero coreBases coreElls 60 c hc2 x hx


end S1ZeroData


namespace S1ZeroBridge

open Sat

def zlitOfInt (x : Int) : Sat.Literal := Sat.Literal.ofInt x
def zclause (c : List Int) : Sat.Clause := c.map zlitOfInt
def genFmla : Sat.Fmla := S1ZeroData.genClauses.map zclause

theorem ctx_eq_gen : zeroW_unsat.ctx_5 = genFmla := rfl

def vOf (vals : List Bool) : Sat.Valuation :=
  fun i => vals.getD i false = true

theorem vneg_ofInt_pos (vals : List Bool) {k : Nat} (hk : 0 < k) :
    (vOf vals).neg (zlitOfInt (Int.ofNat k)) ↔ (S1ZeroData.litTrue vals (Int.ofNat k) = false) := by
  unfold zlitOfInt Sat.Literal.ofInt
  have hnotneg : ¬ (Int.ofNat k < 0) := Int.not_lt.mpr (Int.natCast_nonneg k)
  rw [if_neg hnotneg]
  change ¬ ((vOf vals) ((Int.ofNat k - 1).toNat)) ↔
    (S1ZeroData.litTrue vals (Int.ofNat k) = false)
  unfold vOf S1ZeroData.litTrue
  have hpos : Int.ofNat k > 0 := Int.natCast_pos.mpr hk
  rw [if_pos hpos]
  have hto : (Int.ofNat k - 1).toNat = k - 1 := by
    cases k with
    | zero => exact absurd hk (Nat.lt_irrefl 0)
    | succ j =>
        change (((j + 1 : Nat) : Int) - 1).toNat = j
        have h1 : (((j + 1 : Nat) : Int) - 1) = (j : Int) := by
          rw [Int.natCast_add, Int.natCast_one]
          exact Int.add_sub_cancel (j : Int) 1
        rw [h1]
        rfl
  have hx : (Int.ofNat k).toNat - 1 = k - 1 := by
    change (k : Nat) - 1 = k - 1; rfl
  rw [hto, hx]
  cases hb : vals.getD (k - 1) false <;>
    simp only [hb, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
      not_true_eq_false, Bool.not_false, Bool.not_true, eq_self_iff_true, iff_true, iff_false]

theorem vneg_ofInt_negSucc (vals : List Bool) (j : Nat) :
    (vOf vals).neg (zlitOfInt (Int.negSucc j)) ↔
      (S1ZeroData.litTrue vals (Int.negSucc j) = false) := by
  have hneg : (Int.negSucc j) < 0 := Int.negSucc_lt_zero j
  unfold zlitOfInt Sat.Literal.ofInt
  rw [if_pos hneg]
  have hsub : (-Int.negSucc j - 1).toNat = j := by
    rw [Int.negSucc_eq]
    change (((j : Nat) + 1 : Int) - 1).toNat = j
    have h1 : (((j : Nat) + 1 : Int) - 1) = (j : Int) := by
      exact Int.add_sub_cancel (j : Int) 1
    rw [h1]
    rfl
  rw [hsub]
  change (vOf vals j) ↔ (S1ZeroData.litTrue vals (Int.negSucc j) = false)
  unfold vOf S1ZeroData.litTrue
  have hnotpos : ¬ ((0 : Int) < Int.negSucc j) := Int.not_lt.mpr (Int.le_of_lt hneg)
  rw [if_neg hnotpos]
  have hnegneg : -Int.negSucc j = (j : Int) + 1 := by
    rw [Int.negSucc_eq, Int.neg_neg]
  have hnegto : (-Int.negSucc j).toNat - 1 = j := by
    rw [hnegneg]
    change ((j + 1 : Nat)) - 1 = j
    exact Nat.succ_sub_one j
  rw [hnegto]
  cases hb : vals.getD j false <;>
    simp only [hb, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
      not_true_eq_false, Bool.not_false, Bool.not_true, eq_self_iff_true, iff_true, iff_false]

theorem vneg_ofInt_iff (vals : List Bool) (x : Int) (hx : x ≠ 0) :
    (vOf vals).neg (zlitOfInt x) ↔ (S1ZeroData.litTrue vals x = false) := by
  cases x with
  | ofNat k =>
      cases k with
      | zero => exact absurd rfl hx
      | succ j => exact vneg_ofInt_pos vals (Nat.succ_pos j)
  | negSucc j => exact vneg_ofInt_negSucc vals j

theorem satisfies_of_clauseOK (vals : List Bool) (c : List Int)
    (hnz : ∀ x, x ∈ c → x ≠ 0) (h : S1ZeroData.clauseOK vals c = true) :
    (vOf vals).satisfies (c.map zlitOfInt) := by
  unfold S1ZeroData.clauseOK at h
  induction c with
  | nil => simp only [List.any_nil, Bool.false_eq_true] at h
  | cons x xs ih =>
      have hxne : x ≠ 0 := hnz x (by simp only [List.mem_cons, true_or])
      have htailnz : ∀ y, y ∈ xs → y ≠ 0 :=
        fun y hy => hnz y (by simp only [List.mem_cons]; exact Or.inr hy)
      rw [List.any_cons] at h
      rw [List.map_cons]
      change (vOf vals).neg (zlitOfInt x) → (vOf vals).satisfies (xs.map zlitOfInt)
      intro hneg
      have hxf : S1ZeroData.litTrue vals x = false := (vneg_ofInt_iff vals x hxne).mp hneg
      have htail : S1ZeroData.clauseOK vals xs = true := by
        rw [hxf] at h
        simp only [Bool.false_or] at h
        exact h
      exact ih htailnz htail

theorem satisfies_fmla_of_clausesOK (vals : List Bool) (cs : List (List Int))
    (hnz : ∀ c, c ∈ cs → ∀ x, x ∈ c → x ≠ 0)
    (h : S1ZeroData.clausesOK vals cs = true) :
    (vOf vals).satisfies_fmla (cs.map zclause) := by
  refine ⟨?_⟩
  intro c hc
  rw [List.mem_map] at hc
  rcases hc with ⟨c0, hc0, rfl⟩
  exact satisfies_of_clauseOK vals c0 (hnz c0 hc0) (List.all_eq_true.mp h c0 hc0)

theorem zeroCore_masks_false
    (u v : Nat) (hu_lt : u < 2 ^ 20) (hv_lt : v < 2 ^ 20)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v)
    (hcond : ∀ B ell, (B, ell) ∈ S1ZeroData.coreBases.zip S1ZeroData.coreElls →
      S1ZeroData.planeCondB u v B ell = true) : False := by
  let vals := S1ZeroData.buildVals u v
    (S1ZeroData.chooseList u v S1ZeroData.coreBases S1ZeroData.coreElls)
  have hOK := S1ZeroData.genClauses_clausesOK u v hu_lt hv_lt hu0 hv0 huv hcond
  have hv : (vOf vals).satisfies_fmla zeroW_unsat.ctx_5 := by
    rw [ctx_eq_gen]
    exact satisfies_fmla_of_clausesOK vals S1ZeroData.genClauses
      S1ZeroData.genClauses_lits_ne_zero hOK
  exact zeroW_unsat.proof_6 (vOf vals) hv

end S1ZeroBridge


namespace S1ZeroBridge

/-- Contrapositive form: any pair of nonzero distinct `20`-bit masks refutes at
least one of the fifteen core-plane conditions. -/
theorem zeroCore_masks_exists_refuting_plane
    (u v : Nat) (hu_lt : u < 2 ^ 20) (hv_lt : v < 2 ^ 20)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) :
    ∃ B ell, (B, ell) ∈ S1ZeroData.coreBases.zip S1ZeroData.coreElls ∧
      S1ZeroData.planeCondB u v B ell = false := by
  by_contra h
  have hnot : ¬ ∃ B ell, (B, ell) ∈ S1ZeroData.coreBases.zip S1ZeroData.coreElls ∧
      S1ZeroData.planeCondB u v B ell = false := h
  apply zeroCore_masks_false u v hu_lt hv_lt hu0 hv0 huv
  intro B ell hmem
  cases hb : S1ZeroData.planeCondB u v B ell with
  | true => rfl
  | false => exact absurd ⟨B, ell, hmem, hb⟩ hnot

end S1ZeroBridge
