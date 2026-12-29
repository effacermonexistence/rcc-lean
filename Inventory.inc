open Lean Elab Command
set_option maxHeartbeats 0
run_cmd do
 let e ← getEnv
 let files : List String := @FILES@
 for (n,c) in e.constants.toList do
  let some idx := e.getModuleIdxFor? n | continue
  let m := (e.header.moduleNames[idx.toNat]!).toString
  if !files.contains m then continue
  let some r ← findDeclarationRanges? n | continue
  let pub := (privateToUserName? n).getD n
  let deps := (c.value? (allowOpaque := true)).map (fun t => t.getUsedConstants) |>.getD #[]
  let ty ← liftTermElabM <| Meta.ppExpr c.type
  let ax ← collectAxioms n
  let row := Json.mkObj [
    ("name",toJson pub.toString),("internal",toJson n.toString),("module",toJson m),
    ("theorem",toJson c.isTheorem),("line",toJson r.selectionRange.pos.line),
    ("deps",toJson (deps.map (·.toString))),("type",toJson ty.pretty),
    ("typeDeps",toJson (c.type.getUsedConstants.map (·.toString))),
    ("typeHash",toJson (toString (hash c.type))),
    ("axioms",toJson (ax.map (·.toString)))]
  IO.println ("DECL " ++ row.compress)
