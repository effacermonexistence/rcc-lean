import Grid
open Arrow
example : rule .quiet .cool .fire = .fire := by decide +kernel
example : rule .fire .quiet .quiet = .quiet := by decide +kernel
example : front 12 7 6 = .quiet := by decide +kernel
example : front 12 8 6 = .fire := by decide +kernel
example : wave 12 true 0 1 1 = .quiet := by decide +kernel
example : wave 12 true 0 1 1 = wave 12 false 0 1 1 := by decide +kernel
example : limit 12 4 4 0 = 7 := by decide +kernel
example : limit 12 3 3 0 ≤ 8 := by decide +kernel
example : limit 12 4 4 2 ≤ 18 := by decide +kernel
example : limit 12 3 3 2 < 18 := by decide +kernel
example : limit 12 3 3 1 = limit 12 3 3 2 := by decide +kernel
example : limit 12 3 3 3 < 24 := by decide +kernel
example : limit 12 1 4 0 = limit 12 1 1 0 := by decide +kernel
example : bill 12 4 1 0 = bill 12 4 0 0 := by decide +kernel
example : choose 12 0 0 = choose 12 0 1 := by decide +kernel
example : choose 12 1 0 = 4 := by decide +kernel
example : floorD 12 4 4 1 7 > 2 := by decide +kernel
example : Trains.regular 5 60 = false := by decide +kernel
example : Trains.regular 5 6 = true := by decide +kernel
example : 4 ∣ 2*(15-6) := by decide +kernel
example : 3 ∣ 2*(10-6) := by decide +kernel
example : 5 ∣ 2*(10-6) := by decide +kernel
example : Drift.report 0 true 0 1 0 ≠ Drift.report 0 false 0 1 2 := by decide +kernel
example : Drift.report 1 true 0 2 1 = Drift.report 1 false 0 2 1 := by decide +kernel
example : Drift.report 2 true 0 1 1 = Drift.report 2 false 0 1 1 := by decide +kernel
example : Panel.sample.length = 11 := by decide +kernel
example : Panel.weight (Panel.outside 3 0) Panel.sample > 4 := by decide +kernel
example : Panel.weight (Panel.outside 4 0) Panel.sample > 4 := by decide +kernel
example : Panel.weight (Panel.outside 5 0) Panel.sample > 4 := by decide +kernel
example : Panel.weight (Panel.outside 4 2) Panel.sample = 4 := by decide +kernel
example : Panel.weight (Panel.outside 4 1) Panel.sample < 12 := by decide +kernel
example : (Panel.line (n:=240) 4 (by decide)).length=6 := by decide +kernel
example : ReadGame.dist Limits.clear false true [2,1,0] = 2 := by decide +kernel
example : ReadGame.dist (Limits.needles 2) none (some 1) [0,1] = 2 := by decide +kernel
example : ReadGame.miss false true = 0 := by decide +kernel
example : Panel.Small.menu = [5,4,3,2,1,0] := by decide +kernel
example : Panel.Small.arrive 2 true 0 ≠ Panel.Small.arrive 2 false (Panel.Small.matchAt 2 0) := by decide +kernel
example : Panel.Small.matchAt 0 0 = Panel.Small.matchAt 1 0 := by decide +kernel
example : Geometry.eight.length≥9 := by decide +kernel
example : Panel.weight (Geometry.faces 9 3 0 2) Geometry.eight > 2 := by decide +kernel
example : Panel.weight (Geometry.faces 9 3 0 1) Geometry.nine < 3 := by decide +kernel
example : Panel.weight (Panel.outside 3 0) Geometry.eight < 5 := by decide +kernel
example : ReadGame.dist Examples.table .x .y Examples.hard < 3 := by decide +kernel
example : Panel.weight (Triangular.rainbow Examples.table .x .y .z) Examples.hard > 0 := by decide +kernel
example : Panel.weight (Inverse.outsideBoth Examples.table .x .y .z) Examples.hard ≥ 2 := by decide +kernel
example : Panel.weight (Inverse.outsideBoth Examples.table .x .y .z) Examples.easy < 2 := by decide +kernel
example : Reduction.hole (fun _ : Nat => (none : Option Bool)) 0 = 0 := by decide +kernel
example : Reduction.err Limits.clear true (fun _ => none) 1 = 1 := by decide +kernel
example : Depth.fee 2 0 0 2 0 = 1 := by decide +kernel
example : Depth.fee 3 0 0 3 0 = 1 := by decide +kernel
example : Depth.fee 1 0 4 3 1 = 0 := by decide +kernel
example : Depth.fee 1 4 4 3 1 = 4 := by decide +kernel
example : Depth.fee 1 2 2 3 2 < 4 := by decide +kernel
example : Depth.fee 1 6 6 1 0 > 0 := by decide +kernel
example : RingPrice.twelve.length < 12 := by decide +kernel
example : Panel.weight (Panel.outside 3 0) RingPrice.twelve ≥ 9 := by decide +kernel
example : Panel.weight (Geometry.faces 27 3 0 1) RingPrice.twelve = 5 := by decide +kernel
example : (Rounds.hidden.read 0 (true,true)) ≠ (Rounds.hidden.read 0 (false,false)) := by decide +kernel
example : (Rounds.version true).read 3 false = (Rounds.version false).read 3 false := by decide +kernel
example : (Rounds.hidden.value (true,true)) = (Rounds.hidden.value (false,false)) := by decide +kernel
example : SwitchLab.view 0 (true,true) = SwitchLab.view 1 (true,true) := by decide +kernel
example : SwitchLab.decode 0 (SwitchLab.view 1 (true,true)) = (true,true) := by decide +kernel
example : SwitchLab.fires (true,true) (true,true) true = true := by decide +kernel
example : SwitchLab.fires (true,true) (true,false) true = false := by decide +kernel
example : SwitchLab.fires (true,true) (false,true) false = true := by decide +kernel
example : SwitchLab.nextRev 7 (true,true) (true,true) true = 8 := by decide +kernel
example : SwitchLab.symbol (SwitchLab.burn (SwitchLab.atStart 3 (false,true))) .pair ≠ SwitchLab.blank := by decide +kernel
example : Fuse.steps none (Fuse.scan (List.range 5)) ≤ 5 := by decide +kernel
example : Fuse.answer false none (Fuse.single false) ≠ Fuse.answer false (some 0) (Fuse.single false) := by decide +kernel
example : (Trip.sample 3).arrival () true + (Trip.sample 3).actuation () true < (Trip.sample 3).irreversible () := by decide +kernel
example : Desk.pack (true,0)=0 := by decide +kernel
example : Desk.valid 11 3=true := by decide +kernel
example : Desk.valid 0 4=true := by decide +kernel
example : Desk.write (false,1) 13=true := by decide +kernel
example : Desk.change (true,2) 13=true := by decide +kernel
example : Desk.progress (true,5) 14=0 := by decide +kernel
example : Desk.progress (true,3) 8=3 := by decide +kernel
example : Desk.progress (false,4) 7=3 := by decide +kernel
example : Desk.remaining 3=1 := by decide +kernel
example : (Desk.raw 1 5).1.2.1=false := by decide +kernel
example : (Desk.raw 2 5).2=0 := by decide +kernel
example : RebootDebt.give (some true) true=none := by decide +kernel
example : Measured.observed 1 13=(3,33) := by decide +kernel
example : Measured.observed 2 5=(75,65) := by decide +kernel
