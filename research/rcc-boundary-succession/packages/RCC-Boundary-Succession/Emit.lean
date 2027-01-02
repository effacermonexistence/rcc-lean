import AuthorityB
open Desk
def bit (b : Bool) : Nat := if b then 1 else 0
def main : IO Unit := do
  IO.println "code,version,phase,input,mark,pulse,install,next,next_version,next_phase,raw_mark,raw_pulse,raw_install,raw_next"
  for c in List.finRange 12 do
    for i in List.finRange 16 do
      let s := unpack c
      let (o,u) := reference s i
      let (w,n) := raw c i
      let fields := [c.val,bit s.1,s.2.val,i.val,bit o.1,bit o.2.1,bit o.2.2,
        (pack u).val,bit u.1,u.2.val,bit w.1,bit w.2.1,bit w.2.2,n.val]
      IO.println (String.intercalate "," (fields.map toString))
