import TerminalFence
open VersionGate Router CarryScope PolicyFrontier AtReceiver
example : Ingredients.clear join together (right 2)=true := by decide
example : Ingredients.clear join (right 0) (right 2)=false := by decide
example : scan zero [phaseA,phaseB]=true := by decide
example : scan zero [phaseB]=false := by decide
example : accepts (right 0) phaseB=true := by decide
example : (decideLayer (right 0) phaseB).1=true := by decide
example : accepts (right 0) (live 0)=true := by decide
example : accepts (right 1) (live 0)=false := by decide
example : (decideLayer (FixtureMap.mask 4) (FixtureMap.board 8 8 31)).1=true := by decide
example : (decideLayer (FixtureMap.mask 4) (FixtureMap.board 8 8 27)).1=false := by decide
example : (UpgradeLink.assign true true (f 3)).op≠.veto := by decide
example : (UpgradeLink.assign true true (f 2)).op=.commit := by decide
example : primary (atSlot f 2) (f 2)=[] := by decide
example : primary (atSlot f 2) {(f 2) with allow:=none}≠[] := by decide
example : primary (atSlot f 2) {(f 2) with allow:=some {demo with lane:=2}}≠[] := by decide
example : primary (atSlot f 2) {(f 2) with allow:=some {demo with target:=77}}≠[] := by decide
example : primary (atSlot f 2) {(f 2) with allow:=some {demo with principal:=77}}≠[] := by decide
example : primary (atSlot f 2) {(f 2) with activeScope:=11}≠[] := by decide
example : primary (atSlot f 2) {(f 2) with stamp:=8}≠[] := by decide
example : TerminalFence.expiryAt 5 (fun _ => 19) 2=19 := by decide
example : (TerminalFence.guarded (late false) 5).retired 5=false := by decide
example : (TerminalFence.guarded (late false) 5).retired 4=true := by decide
example : (late true).retired 4=false := by decide
example : (late false).retired 4=true := by decide
