import Research.Zpd.AffineRankN11MaskTree
import Lean

/-!
# Reified RUP certificate for the compact N11 no-cover CNF

The compact CNF has 7647 clauses and its LRAT refutation has 15053 RUP
steps.  The file `n11_cert_data.txt` in this folder stores, in order, the
literal-code lists of the 22700 clauses and the simplified hint pairs of the
15053 steps.  This module reads that data at elaboration time and adds closed
`Nat` definitions `cl1 ... cl22700`, the balanced lookup tree `maskTree`, the
function `maskAt`, sixteen step-chunk definitions `stepsChunk0 ... stepsChunk15`
with chunk-wise kernel checks and length facts, and finally the theorem
`cert : MaskN11.checkProof maskAt 7647 steps = true`.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open Lean Elab Command

namespace N11CoverCertGen

/-- Parse one whitespace-separated line of decimal natural numbers. -/
def lineNats (line : String) : MetaM (Array Nat) := do
  let mut acc : Array Nat := #[]
  for tok in line.splitOn " " do
    match tok.toNat? with
    | some n => acc := acc.push n
    | none => throwError "bad number token: {tok}"
  pure acc

/-- Build a right-nested list constructor application. -/
def buildList (nil cons : Name) (items : Array Expr) : Expr := Id.run do
  let mut e := mkConst nil
  for i in [:items.size] do
    let j := items.size - 1 - i
    e := mkApp2 (mkConst cons) items[j]! e
  pure e

/-- Add a closed `Nat` definition with a raw natural literal value. -/
def addNatDef (name : Name) (value : Nat) : MetaM Unit := do
  addDecl <| Declaration.defnDecl {
    name := name
    levelParams := []
    type := mkConst ``Nat
    value := mkRawNatLit value
    hints := ReducibilityHints.regular 0
    safety := DefinitionSafety.safe }
  modifyEnv (addNoncomputable · name)

/-- Add a closed definition from a type and value expression. -/
def addDef (name : Name) (ty value : Expr) : MetaM Unit := do
  addDecl <| Declaration.defnDecl {
    name := name
    levelParams := []
    type := ty
    value := value
    hints := ReducibilityHints.regular 0
    safety := DefinitionSafety.safe }
  modifyEnv (addNoncomputable · name)

/-- Add a theorem proved by `Eq.refl` on a closed term of type `α`. -/
def addReflThm (name : Name) (ty : Expr) (α val : Expr) : MetaM Unit :=
  addDecl <| Declaration.thmDecl {
    name := name
    levelParams := []
    type := ty
    value := mkApp2 (mkConst ``Eq.refl [1]) α val }

/-- Add a theorem asserting that a closed Boolean expression is `true`. -/
def addTrueThm (name : Name) (ty : Expr) : MetaM Unit :=
  addReflThm name ty (mkConst ``Bool) (mkConst ``Bool.true)

/-- Build the balanced mask-lookup tree on `[lo, hi)`. -/
partial def buildTree (base : Name) (nClauses : Nat) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then
    let v :=
      if lo ≥ 1 ∧ lo ≤ nClauses then
        mkConst (Name.str base ("cl" ++ toString lo))
      else
        mkRawNatLit 0
    mkApp (mkConst ``MaskN11.MTree.leaf) v
  else
    let mid := (lo + hi) / 2
    mkApp3 (mkConst ``MaskN11.MTree.node) (mkRawNatLit mid)
      (buildTree base nClauses lo mid) (buildTree base nClauses mid hi)

end N11CoverCertGen

open N11CoverCertGen

/-- Elaborate the precomputed clause masks and chunked RUP steps into closed
definitions and chunk-wise kernel-checked theorems. -/
elab "gen_n11_mask_cert " n:ident dataFile:str : command => do
  let base := (← getCurrNamespace) ++ n.raw.getId
  let dir := ((System.FilePath.mk (← getFileName)).parent).getD "."
  let data ← IO.FS.readFile (dir / dataFile.getString)
  Command.liftTermElabM do
    let lines := ((data.splitOn "\n").filter (fun s => !s.isEmpty)).toArray
    let hdr ← lineNats lines[0]!
    let nClauses := hdr[0]!
    let nSteps := hdr[2]!
    let mut lineIdx := 1
    for i in [:nClauses] do
      let toks ← lineNats lines[lineIdx]!
      lineIdx := lineIdx + 1
      let cnt := toks[0]!
      let mut m := 0
      for j in [:cnt] do
        m := m ||| ((1 : Nat) <<< toks[j + 1]!)
      addNatDef (Name.str base ("cl" ++ toString (i + 1))) m
      if i % 4000 == 0 then logInfo m!"clause definition {i + 1}"
    logInfo m!"added {nClauses} clause definitions"
    let treeVal := buildTree base nClauses 0 32768
    addDef (Name.str base "maskTree") (mkConst ``MaskN11.MTree) treeVal
    let natTy := mkConst ``Nat
    let maskAtTy ← mkArrow natTy natTy
    let maskAtVal := mkLambda `x BinderInfo.default natTy
      (mkApp2 (mkConst ``MaskN11.MTree.get)
        (mkConst (Name.str base "maskTree")) (mkBVar 0))
    addDef (Name.str base "maskAt") maskAtTy maskAtVal
    logInfo m!"built mask tree and accessor"
    let dstepTy := mkApp (mkConst ``List [0]) (mkConst ``MaskN11.DStep)
    let chunkSize := 1000
    let mut nChunks := 0
    let mut chunkStart := 7647
    let mut curExprs : Array Expr := #[]
    let mut curCount := 0
    for si in [:nSteps] do
      let toks ← lineNats lines[lineIdx]!
      lineIdx := lineIdx + 1
      let sid := toks[0]!
      let hcount := toks[1]!
      let mut hintExprs : Array Expr := #[]
      for j in [:hcount] do
        let hid := toks[2 + 2 * j]!
        let tag := toks[3 + 2 * j]!
        hintExprs := hintExprs.push
          (mkApp2 (mkConst ``MaskN11.DHint.mk) (mkRawNatLit hid) (mkRawNatLit tag))
      let target := mkConst (Name.str base ("cl" ++ toString sid))
      let hintsList := buildList ``MaskN11.dhintNil ``MaskN11.dhintCons hintExprs
      curExprs := curExprs.push
        (mkApp2 (mkConst ``MaskN11.DStep.mk) target hintsList)
      curCount := curCount + 1
      if curCount == chunkSize || si + 1 == nSteps then
        let ci := nChunks
        let chunkName := Name.str base ("stepsChunk" ++ toString ci)
        let listVal := buildList ``MaskN11.dstepNil ``MaskN11.dstepCons curExprs
        addDef chunkName dstepTy listVal
        let cexpr := mkConst chunkName
        let lenName := Name.str base ("stepsChunk" ++ toString ci ++ "_len")
        let lenApp := mkApp2 (mkConst ``List.length [0])
          (mkConst ``MaskN11.DStep) cexpr
        let lenTy := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat)
          lenApp (mkRawNatLit curCount)
        addReflThm lenName lenTy (mkConst ``Nat) (mkRawNatLit curCount)
        let checkName := Name.str base ("stepsChunk" ++ toString ci ++ "_check")
        let checkApp := mkApp3 (mkConst ``MaskN11.checkSteps)
          (mkConst (Name.str base "maskAt"))
          (mkRawNatLit chunkStart) cexpr
        let checkTy := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
          checkApp (mkConst ``Bool.true)
        addTrueThm checkName checkTy
        logInfo m!"built step chunk {ci} (start {chunkStart}, length {curCount})"
        chunkStart := chunkStart + curCount
        nChunks := nChunks + 1
        curExprs := #[]
        curCount := 0
    if chunkStart != nClauses then
      throwError "step chunk boundary mismatch: {chunkStart} vs {nClauses}"
    let lastChunk := mkConst (Name.str base ("stepsChunk" ++ toString (nChunks - 1)))
    let lastApp := mkApp (mkConst ``MaskN11.lastZero) lastChunk
    let lastTy := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
      lastApp (mkConst ``Bool.true)
    addTrueThm (Name.str base "lastChunk_zero") lastTy
    logInfo m!"done chunked certificate data ({nChunks} chunks)"

namespace N11CoverCert
gen_n11_mask_cert cert "n11_cert_data.txt"
end N11CoverCert

namespace N11CoverCert
namespace cert

noncomputable def stepsRest15 : List MaskN11.DStep := stepsChunk15
noncomputable def stepsRest14 : List MaskN11.DStep := stepsChunk14 ++ stepsRest15
noncomputable def stepsRest13 : List MaskN11.DStep := stepsChunk13 ++ stepsRest14
noncomputable def stepsRest12 : List MaskN11.DStep := stepsChunk12 ++ stepsRest13
noncomputable def stepsRest11 : List MaskN11.DStep := stepsChunk11 ++ stepsRest12
noncomputable def stepsRest10 : List MaskN11.DStep := stepsChunk10 ++ stepsRest11
noncomputable def stepsRest9 : List MaskN11.DStep := stepsChunk9 ++ stepsRest10
noncomputable def stepsRest8 : List MaskN11.DStep := stepsChunk8 ++ stepsRest9
noncomputable def stepsRest7 : List MaskN11.DStep := stepsChunk7 ++ stepsRest8
noncomputable def stepsRest6 : List MaskN11.DStep := stepsChunk6 ++ stepsRest7
noncomputable def stepsRest5 : List MaskN11.DStep := stepsChunk5 ++ stepsRest6
noncomputable def stepsRest4 : List MaskN11.DStep := stepsChunk4 ++ stepsRest5
noncomputable def stepsRest3 : List MaskN11.DStep := stepsChunk3 ++ stepsRest4
noncomputable def stepsRest2 : List MaskN11.DStep := stepsChunk2 ++ stepsRest3
noncomputable def stepsRest1 : List MaskN11.DStep := stepsChunk1 ++ stepsRest2

/-- The complete list of 15053 simplified RUP steps. -/
noncomputable def steps : List MaskN11.DStep := stepsChunk0 ++ stepsRest1

theorem ne_nil_of_length_eq_succ {α : Type} {l : List α} {k : Nat}
    (h : l.length = k + 1) : l ≠ [] := by
  intro hnil
  rw [hnil] at h
  change 0 = k + 1 at h
  exact Nat.succ_ne_zero k h.symm

theorem chunk1_nonempty : stepsChunk1 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk1_len
theorem chunk2_nonempty : stepsChunk2 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk2_len
theorem chunk3_nonempty : stepsChunk3 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk3_len
theorem chunk4_nonempty : stepsChunk4 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk4_len
theorem chunk5_nonempty : stepsChunk5 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk5_len
theorem chunk6_nonempty : stepsChunk6 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk6_len
theorem chunk7_nonempty : stepsChunk7 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk7_len
theorem chunk8_nonempty : stepsChunk8 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk8_len
theorem chunk9_nonempty : stepsChunk9 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk9_len
theorem chunk10_nonempty : stepsChunk10 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk10_len
theorem chunk11_nonempty : stepsChunk11 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk11_len
theorem chunk12_nonempty : stepsChunk12 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk12_len
theorem chunk13_nonempty : stepsChunk13 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk13_len
theorem chunk14_nonempty : stepsChunk14 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 999) stepsChunk14_len
theorem chunk15_nonempty : stepsChunk15 ≠ [] :=
  ne_nil_of_length_eq_succ (k := 52) stepsChunk15_len

theorem rest1_nonempty : stepsRest1 ≠ [] := by
  unfold stepsRest1
  exact List.append_ne_nil_of_left_ne_nil chunk1_nonempty stepsRest2
theorem rest2_nonempty : stepsRest2 ≠ [] := by
  unfold stepsRest2
  exact List.append_ne_nil_of_left_ne_nil chunk2_nonempty stepsRest3
theorem rest3_nonempty : stepsRest3 ≠ [] := by
  unfold stepsRest3
  exact List.append_ne_nil_of_left_ne_nil chunk3_nonempty stepsRest4
theorem rest4_nonempty : stepsRest4 ≠ [] := by
  unfold stepsRest4
  exact List.append_ne_nil_of_left_ne_nil chunk4_nonempty stepsRest5
theorem rest5_nonempty : stepsRest5 ≠ [] := by
  unfold stepsRest5
  exact List.append_ne_nil_of_left_ne_nil chunk5_nonempty stepsRest6
theorem rest6_nonempty : stepsRest6 ≠ [] := by
  unfold stepsRest6
  exact List.append_ne_nil_of_left_ne_nil chunk6_nonempty stepsRest7
theorem rest7_nonempty : stepsRest7 ≠ [] := by
  unfold stepsRest7
  exact List.append_ne_nil_of_left_ne_nil chunk7_nonempty stepsRest8
theorem rest8_nonempty : stepsRest8 ≠ [] := by
  unfold stepsRest8
  exact List.append_ne_nil_of_left_ne_nil chunk8_nonempty stepsRest9
theorem rest9_nonempty : stepsRest9 ≠ [] := by
  unfold stepsRest9
  exact List.append_ne_nil_of_left_ne_nil chunk9_nonempty stepsRest10
theorem rest10_nonempty : stepsRest10 ≠ [] := by
  unfold stepsRest10
  exact List.append_ne_nil_of_left_ne_nil chunk10_nonempty stepsRest11
theorem rest11_nonempty : stepsRest11 ≠ [] := by
  unfold stepsRest11
  exact List.append_ne_nil_of_left_ne_nil chunk11_nonempty stepsRest12
theorem rest12_nonempty : stepsRest12 ≠ [] := by
  unfold stepsRest12
  exact List.append_ne_nil_of_left_ne_nil chunk12_nonempty stepsRest13
theorem rest13_nonempty : stepsRest13 ≠ [] := by
  unfold stepsRest13
  exact List.append_ne_nil_of_left_ne_nil chunk13_nonempty stepsRest14
theorem rest14_nonempty : stepsRest14 ≠ [] := by
  unfold stepsRest14
  exact List.append_ne_nil_of_left_ne_nil chunk14_nonempty stepsRest15
theorem rest15_nonempty : stepsRest15 ≠ [] := by
  unfold stepsRest15
  exact chunk15_nonempty

theorem check_steps_all : MaskN11.checkSteps maskAt 7647 steps = true := by
  unfold steps
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk0_check, ?_⟩
  rw [stepsChunk0_len]
  change MaskN11.checkSteps maskAt 8647 stepsRest1 = true
  unfold stepsRest1
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk1_check, ?_⟩
  rw [stepsChunk1_len]
  change MaskN11.checkSteps maskAt 9647 stepsRest2 = true
  unfold stepsRest2
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk2_check, ?_⟩
  rw [stepsChunk2_len]
  change MaskN11.checkSteps maskAt 10647 stepsRest3 = true
  unfold stepsRest3
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk3_check, ?_⟩
  rw [stepsChunk3_len]
  change MaskN11.checkSteps maskAt 11647 stepsRest4 = true
  unfold stepsRest4
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk4_check, ?_⟩
  rw [stepsChunk4_len]
  change MaskN11.checkSteps maskAt 12647 stepsRest5 = true
  unfold stepsRest5
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk5_check, ?_⟩
  rw [stepsChunk5_len]
  change MaskN11.checkSteps maskAt 13647 stepsRest6 = true
  unfold stepsRest6
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk6_check, ?_⟩
  rw [stepsChunk6_len]
  change MaskN11.checkSteps maskAt 14647 stepsRest7 = true
  unfold stepsRest7
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk7_check, ?_⟩
  rw [stepsChunk7_len]
  change MaskN11.checkSteps maskAt 15647 stepsRest8 = true
  unfold stepsRest8
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk8_check, ?_⟩
  rw [stepsChunk8_len]
  change MaskN11.checkSteps maskAt 16647 stepsRest9 = true
  unfold stepsRest9
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk9_check, ?_⟩
  rw [stepsChunk9_len]
  change MaskN11.checkSteps maskAt 17647 stepsRest10 = true
  unfold stepsRest10
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk10_check, ?_⟩
  rw [stepsChunk10_len]
  change MaskN11.checkSteps maskAt 18647 stepsRest11 = true
  unfold stepsRest11
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk11_check, ?_⟩
  rw [stepsChunk11_len]
  change MaskN11.checkSteps maskAt 19647 stepsRest12 = true
  unfold stepsRest12
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk12_check, ?_⟩
  rw [stepsChunk12_len]
  change MaskN11.checkSteps maskAt 20647 stepsRest13 = true
  unfold stepsRest13
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk13_check, ?_⟩
  rw [stepsChunk13_len]
  change MaskN11.checkSteps maskAt 21647 stepsRest14 = true
  unfold stepsRest14
  rw [MaskN11.checkSteps_append]
  refine ⟨stepsChunk14_check, ?_⟩
  rw [stepsChunk14_len]
  change MaskN11.checkSteps maskAt 22647 stepsRest15 = true
  unfold stepsRest15
  exact stepsChunk15_check

theorem last_zero_all : MaskN11.lastZero steps = true := by
  unfold steps
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest1_nonempty]
  unfold stepsRest1
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest2_nonempty]
  unfold stepsRest2
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest3_nonempty]
  unfold stepsRest3
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest4_nonempty]
  unfold stepsRest4
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest5_nonempty]
  unfold stepsRest5
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest6_nonempty]
  unfold stepsRest6
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest7_nonempty]
  unfold stepsRest7
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest8_nonempty]
  unfold stepsRest8
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest9_nonempty]
  unfold stepsRest9
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest10_nonempty]
  unfold stepsRest10
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest11_nonempty]
  unfold stepsRest11
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest12_nonempty]
  unfold stepsRest12
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest13_nonempty]
  unfold stepsRest13
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest14_nonempty]
  unfold stepsRest14
  rw [MaskN11.lastZero_append_of_nonempty _ _ rest15_nonempty]
  unfold stepsRest15
  exact lastChunk_zero

/-- Kernel-checked RUP certificate for the 15053-step refutation. -/
theorem cert : MaskN11.checkProof maskAt 7647 steps = true := by
  unfold MaskN11.checkProof
  rw [Bool.and_eq_true]
  exact ⟨check_steps_all, last_zero_all⟩

end cert
end N11CoverCert
