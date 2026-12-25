/-!
# Streaming LRAT checker for the A_3 over F_2 certificate

This file defines the streaming LRAT elaborator that reads `a3f2pruned.cnf`
and `a3f2pruned.lrat`, adds one theorem per addition line, and ends with
`A3F2Cert.cert.refute`.
-/

import Mathlib.Tactic.Sat.FromLRAT

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open Lean Elab Command
open Mathlib.Tactic.Sat

/-- Elaborate an LRAT certificate in a streaming fashion: each derived clause is
added to the environment as its own small theorem, and later proof steps refer to
that theorem by constant name.  This keeps the elaborator's live term graph small
and avoids building one giant DAG proof in memory. -/
elab "lrat_cert_stream " n:ident cnfFile:str lratFile:str : command => do
  let base := (← getCurrNamespace) ++ n.raw.getId
  let dir := ((System.FilePath.mk (← getFileName)).parent).getD "."
  let cnf ← IO.FS.readFile (dir / cnfFile.getString)
  let lrat ← IO.FS.readFile (dir / lratFile.getString)
  Command.liftTermElabM do
    let (_, arr) ←
      match Parser.parseDimacs ⟨_, cnf.startPos⟩ with
      | .success _ res => pure res
      | .error _ _ => throwError "failed to parse CNF"
    if arr.isEmpty then throwError "empty CNF"
    let ctx' := buildConj arr 0 arr.size
    let ctxName := base ++ `ctx
    addDecl <| Declaration.defnDecl {
      name := ctxName
      levelParams := []
      type := mkConst ``Sat.Fmla
      value := ctx'
      hints := ReducibilityHints.regular 0
      safety := DefinitionSafety.safe }
    let ctx := mkConst ctxName
    let p := mkApp (mkConst ``Sat.Fmla.subsumes_self) ctx
    let mut db := (buildClauses arr ctx 0 arr.size ctx' p default).2
    let steps ←
      match Parser.parseLRAT ⟨_, lrat.startPos⟩ with
      | .success _ st => pure st
      | .error _ _ => throwError "failed to parse LRAT"
    let mut finished := false
    for step in steps do
      if !finished then
        match step with
        | LRATStep.del ds => db := ds.foldl (·.erase ·) db
        | LRATStep.add i ns pf =>
          let e := buildClause ns
          match buildProofStep db ns pf ctx e with
          | Except.ok proof =>
            if ns.isEmpty then
              addDecl <| Declaration.thmDecl {
                name := base ++ `refute
                levelParams := []
                type := mkApp2 (mkConst ``Sat.Fmla.proof) ctx e
                value := proof }
              finished := true
            else
              let pname := base ++ Name.mkSimple ("s" ++ toString i)
              addDecl <| Declaration.thmDecl {
                name := pname
                levelParams := []
                type := mkApp2 (mkConst ``Sat.Fmla.proof) ctx e
                value := proof }
              db := db.insert i { lits := ns, expr := e, proof := mkConst pname }
          | Except.error msg => throwError msg
    if !finished then throwError "failed to prove empty clause"

namespace A3F2Cert

lrat_cert_stream cert "a3f2pruned.cnf" "a3f2pruned.lrat"

noncomputable def certCtx : Sat.Fmla := cert.ctx

theorem cert_refute (v : Sat.Valuation) (h : v.satisfies_fmla certCtx) : False :=
  cert.refute v h

end A3F2Cert
