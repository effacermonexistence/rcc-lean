import Trip
open Pair
example : blocked target .jamA .backlog 2=false := by decide
example : blocked {target with separatePower:=false} .powerA .main 2=true := by decide
example : blocked {target with separateClock:=false} .freezeA .main 2=true := by decide
example : blocked {target with backlog:=.last} .jamB .backlog 2=true := by decide
example : blocked {target with delegated:=.neither} .good .delegated 2=true := by decide
example : blocked {target with b:=3} .jamA .main 2=true := by decide
example : blocked {target with lossOff:=true,separatePower:=false} .powerA .main 2=false := by decide
