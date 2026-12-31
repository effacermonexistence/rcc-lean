import AliasLab
open ToyLab Checkable AuditGate

def mask (x : In) :=
  (List.finRange 6).foldl (fun a i => if declared x i then a+2^i.val else a) 0

def main : IO Unit := do
  let mut rows := ""
  for i in [:64] do
    let x := fromCode i
    rows := rows ++ s!"{i},{mask x},{if required rig declared x then 1 else 0},{if exactSet x then 1 else 0}\n"
  IO.FS.writeFile "plan.csv" rows
  let upper := (selected rig declared).map code
  let complete := ((inputs 6).filter exactSet).map code
  IO.println s!"{upper}"
  IO.println s!"{complete}"
  let v := space 5 3 2
  let claim := AuditGate.declared NovelSurface.p NovelSurface.helpers NovelSurface.known
  let full := AuditGate.declared NovelSurface.p NovelSurface.helpers NovelSurface.newLabel
  let clean := AuditGate.gate NovelSurface.base NovelSurface.p NovelSurface.helpers
      NovelSurface.seed NovelSurface.known claim
  let error := AuditGate.gate NovelSurface.base NovelSurface.p NovelSurface.helpers
      NovelSurface.seed NovelSurface.known full
  IO.println s!"before={Admission.accept NovelSurface.base NovelSurface.p NovelSurface.helpers NovelSurface.seed NovelSurface.known} clean={clean} omitted={error}"
  let mut old := ""
  for i in [:32] do
    let s := fun j : Fin 5 => i.testBit j.val
    let o : RecheckMap.Key 5 3 2 := .outlet 4 1
    old := old++s!"{i},{if required v claim s then 1 else 0},{if claim s o then 1 else 0},{if full s o then 1 else 0}\n"
  IO.FS.writeFile "prior.csv" old
