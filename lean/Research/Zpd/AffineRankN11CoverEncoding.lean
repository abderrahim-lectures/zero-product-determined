import Research.Zpd.AffineRankN11CoverChunks
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace CoverBridge

def getChunk (chunks : List (List Nat)) (idx : Nat) : Nat :=
  (chunks.getD (idx / 64) []).getD (idx % 64) 0

def litB (v : Nat → Bool) : Int → Bool
  | Int.ofNat 0 => false
  | Int.ofNat (n+1) => v n
  | Int.negSucc n => !(v n)

def satB (v : Nat → Bool) : List Int → Bool
  | [] => false
  | l :: ls => litB v l || satB v ls

def absI (l : Int) : Nat := Int.natAbs l
def ipos (l : Int) : Bool :=
  match l with
  | Int.ofNat (n + 1) => true
  | _ => false
def ineg (l : Int) : Bool :=
  match l with
  | Int.negSucc _ => true
  | _ => false

def isCmpVar (v : Nat) : Bool := Nat.ble 796 v && Nat.ble v 1066
def cmpCodeAt (v : Nat) : Nat := getChunk cmpChunks (v - 796)
def cmpComp (v : Nat) : Nat := cmpCodeAt v / 160
def cmpKind (v : Nat) : Nat := (cmpCodeAt v % 160) / 32
def cmpBit (v : Nat) : Nat := cmpCodeAt v % 32

def isParVar (v : Nat) : Bool := Nat.ble 1067 v && Nat.ble v 4056

def litIs (l : Int) (v : Nat) (pos : Bool) : Bool :=
  absI l == v && ipos l == pos

def litCmpIs (l : Int) (comp kind bit : Nat) (pos : Bool) : Bool :=
  let v := absI l
  isCmpVar v && cmpComp v == comp && cmpKind v == kind && cmpBit v == bit
    && ipos l == pos

def uVar (comp k : Nat) : Nat :=
  if comp == 0 then 1 + k else if comp == 1 then 32 + k else 63 + k
def vVar (comp k : Nat) : Nat :=
  if comp == 0 then 32 + k else if comp == 1 then 63 + k else 95 + 2 * k

def isEqpLit (l : Int) (comp k : Nat) (pos : Bool) : Bool :=
  if k == 30 then litCmpIs l comp 0 0 pos else litCmpIs l comp 3 (k + 1) pos

/-! Clause pattern recognizers for comparison auxiliaries. -/
def cmpPatAt (comp k : Nat) (c : List Int) : Bool :=
  let u := uVar comp k
  let v := vVar comp k
  match c with
  | [a, b, d] =>
      (litCmpIs a comp 1 k false && litIs b u false && litIs d v true) ||
      (litCmpIs a comp 1 k false && litIs b u true && litIs d v false) ||
      (litCmpIs a comp 1 k true && litIs b u true && litIs d v true) ||
      (litCmpIs a comp 1 k true && litIs b u false && litIs d v false) ||
      (litCmpIs a comp 2 k true && isEqpLit b comp k false && litIs d u true
        && false) ||
      (litCmpIs a comp 3 k true && litIs b (0) false && false) ||
      (litCmpIs a comp 3 k true && isEqpLit b comp k false &&
        litCmpIs d comp 1 k false)
  | [a, b] =>
      (litCmpIs a comp 2 k false && isEqpLit b comp k true) ||
      (litCmpIs a comp 2 k false && litIs b u false) ||
      (litCmpIs a comp 2 k false && litIs b v true) ||
      (litCmpIs a comp 2 k false && litCmpIs b comp 4 0 true) ||
      (litCmpIs a comp 3 k false && isEqpLit b comp k true) ||
      (litCmpIs a comp 3 k false && litCmpIs b comp 1 k true)
  | _ => false

def isCmpClauseAux (comp k : Nat) (c : List Int) : Bool :=
  cmpPatAt comp k c ||
  (match c with
   | [a, b, d, e] =>
       litCmpIs a comp 2 k true && isEqpLit b comp k false &&
       litIs d (uVar comp k) true && litIs e (vVar comp k) false
   | _ => false)

def isCmpClause (c : List Int) : Bool :=
  let rec firstCmp (l : List Int) : Option Nat :=
    match l with
    | [] => none
    | x :: xs =>
        let v := absI x
        if isCmpVar v then some (cmpComp v) else firstCmp xs
  match firstCmp c with
  | none => false
  | some comp =>
      if comp ≥ 3 then false
      else match c with
        | [a] =>
            isCmpVar (absI a) && (cmpKind (absI a) == 0 || cmpKind (absI a) == 4)
              && cmpComp (absI a) == comp && ipos a
        | [a, b] =>
            let k := cmpBit (absI a)
            isCmpClauseAux comp k c ||
              ((List.range 31).any (fun kk => isCmpClauseAux comp kk c))
        | [a, b, d] =>
            let k := cmpBit (absI a)
            isCmpClauseAux comp k c ||
              ((List.range 31).any (fun kk => isCmpClauseAux comp kk c))
        | [a, b, d, e] =>
            let k := cmpBit (absI a)
            isCmpClauseAux comp k c ||
              ((List.range 31).any (fun kk => isCmpClauseAux comp kk c))
        | _ =>
            match c with
            | a :: rest =>
                let n := c.length
                n == 32 && litCmpIs a comp 4 0 false &&
                (List.range 31).all (fun idx =>
                  litCmpIs (rest.getD idx 0) comp 2 (30 - idx) true)
            | [] => false

def isSelClause (c : List Int) : Bool :=
  match c with
  | [a, b, d, e] =>
      ipos a && ipos b && ipos d && ipos e &&
      Nat.ble 156 (absI a) && Nat.ble (absI a) 792 &&
      (absI a - 156) % 4 == 0 &&
      absI b == absI a + 1 && absI d == absI a + 2 && absI e == absI a + 3
  | _ => false

def cornerDec (z : Nat) : Option (Nat × Nat) :=
  if Nat.ble 1 z && Nat.ble z 31 then some (0, z - 1)
  else if Nat.ble 32 z && Nat.ble z 62 then some (1, z - 32)
  else if Nat.ble 63 z && Nat.ble z 93 then some (2, z - 63)
  else if Nat.ble 95 z && Nat.ble z 155 && (z - 95) % 2 == 0 then some (3, (z - 95) / 2)
  else none

def lvAt (k : Nat) : List Nat := lvCompact.getD k []

def isKillClause (c : List Int) : Bool :=
  match c with
  | [a, b] =>
      ineg a && ineg b &&
      Nat.ble 156 (absI a) && Nat.ble (absI a) 795 &&
      let s := absI a
      let k := (s - 156) / 4
      let cr := (s - 156) % 4
      let z := absI b
      match cornerDec z with
      | some cd => cd.1 == cr && (lvAt k).any (fun m => m == (1 <<< cd.2))
      | none =>
          isParVar z &&
          let idx := z - 1067
          let code := getChunk parRoleChunks idx
          let k2 := code / 1024
          let c2 := (code % 1024) / 256
          k2 == k && c2 == cr &&
          getChunk parMaskChunks idx == getChunk parFullChunks idx &&
          (lvAt k).any (fun m => m == getChunk parFullChunks idx)
  | _ => false

def isXorClause (c : List Int) : Bool :=
  match c with
  | [a, b, d] =>
      let z := absI d
      let sg := (ineg a && ineg b && ineg d) || (ipos a && ipos b && ineg d) ||
                (ipos a && ineg b && ipos d) || (ineg a && ipos b && ipos d)
      if !sg then false else
      if Nat.ble 94 z && Nat.ble z 155 then
        let dd := z - 94
        let j := dd / 2
        if dd % 2 == 0 then absI a == 1 + j && absI b == 32 + j
        else absI a == 94 + 2 * j && absI b == 63 + j
      else if isParVar z then
        let idx := z - 1067
        absI a == getChunk parIn1Chunks idx && absI b == getChunk parIn2Chunks idx
      else false
  | _ => false

def nzList (start : Nat) : List Int := (List.range 31).map (fun j => Int.ofNat (start + j))
def nzD : List Int := (List.range 31).map (fun j => Int.ofNat (95 + 2 * j))

def isFullClause (c : List Int) : Bool :=
  let n := c.length
  if n == 31 then c == nzList 1 || c == nzList 32 || c == nzList 63 || c == nzD
  else if n == 1 then isCmpClause c
  else if n == 2 then isKillClause c || isCmpClause c
  else if n == 3 then isXorClause c || isCmpClause c
  else if n == 4 then isSelClause c || isCmpClause c
  else if n == 32 then isCmpClause c
  else false

/-! ## Chunked kernel check of clause shapes -/

theorem chunk0_full : compactCNF0.all isFullClause = true := rfl
theorem chunk1_full : compactCNF1.all isFullClause = true := rfl
theorem chunk2_full : compactCNF2.all isFullClause = true := rfl
theorem chunk3_full : compactCNF3.all isFullClause = true := rfl
theorem chunk4_full : compactCNF4.all isFullClause = true := rfl
theorem chunk5_full : compactCNF5.all isFullClause = true := rfl
theorem chunk6_full : compactCNF6.all isFullClause = true := rfl
theorem chunk7_full : compactCNF7.all isFullClause = true := rfl
theorem chunk8_full : compactCNF8.all isFullClause = true := rfl
theorem chunk9_full : compactCNF9.all isFullClause = true := rfl
theorem chunk10_full : compactCNF10.all isFullClause = true := rfl
theorem chunk11_full : compactCNF11.all isFullClause = true := rfl
theorem chunk12_full : compactCNF12.all isFullClause = true := rfl
theorem chunk13_full : compactCNF13.all isFullClause = true := rfl
theorem chunk14_full : compactCNF14.all isFullClause = true := rfl
theorem chunk15_full : compactCNF15.all isFullClause = true := rfl

/-- Kernel check that every clause of the compact encoding has a recognized shape. -/
theorem check_all : compactCNF.all isFullClause = true := by
  unfold compactCNF
  simp only [List.all_append, chunk0_full, chunk1_full, chunk2_full, chunk3_full,
    chunk4_full, chunk5_full, chunk6_full, chunk7_full, chunk8_full, chunk9_full,
    chunk10_full, chunk11_full, chunk12_full, chunk13_full, chunk14_full,
    chunk15_full, Bool.and_true, Bool.true_and]

end CoverBridge
