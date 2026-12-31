import TraceCheck
open TraceCheck
def parseNat (s : String) : Option Nat := do
  let x ← s.toNat?
  if toString x ≠ s then none else some x
def readRow (row : String) : Option Record := do
  let [k,i,kind,r,img,v,e,b,q] ← (row.splitOn ",").mapM parseNat | none
  if kind≠0 then none
  else some ⟨k,i,⟨.report,r,img,v,e,b,q⟩⟩
def appraise (reference : List Record) (data : String) : String := Id.run do
  let rows := data.splitOn "\n"
  if rows.getLast? ≠ some "" then return "INVALID"
  match rows.dropLast.mapM readRow with
  | none => return "INVALID"
  | some records =>
    if reference=records then return s!"MATCH {records.length}"
    return "DIFFERENT"

def main : IO Unit := do
  let expectedRows := expected 512 12
  for i in [:10] do
    let data ← IO.FS.readFile s!"input{i}.csv"
    IO.println (appraise expectedRows data)
