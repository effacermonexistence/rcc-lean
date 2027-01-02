import ExposureCap
open Workshop Lineage
def key (k : Kind) : String :=
  match k with
  | .root => "R"
  | .pair => "P"
  | .leaf => "L"
  | .handoff => "H"
  | .note => "N"

def main : IO Unit := do
  for x in catalogue do
    for (c,kids) in rules x do
      IO.println ("rule," ++ key x ++ "," ++ toString c ++ "," ++ String.join (kids.map key))
  for i in List.range 7 do
    let r := catalogue.map (fun x => toString (level rules i x))
    let t := catalogue.map (fun x => toString (level bridge i x))
    IO.println (String.intercalate "," (["base",toString i]++r))
    IO.println (String.intercalate "," (["bridge",toString i]++t))
