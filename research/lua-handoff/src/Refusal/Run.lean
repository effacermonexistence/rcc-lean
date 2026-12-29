import Omission
open Refusal Refusal.Engine
def main : IO Unit := do
  let mut s : Device := ⟨0,false,false,.work,false⟩
  for c in [Cmd.stop,.work,.resume,.work,.work,.work,.work] do
    let (e,t) := execute s boycott c
    IO.println s!"{repr s.request} -> {repr e} locked={t.locked} pending={t.pending} solved={repr (table t.size)}"
    s := t
