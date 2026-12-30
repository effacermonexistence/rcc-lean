import Witness
example : ¬(Window.Cross.exactOn (by decide : 0<5) (Window.Cross.monitor 5)) := k0
example : ¬(Window.Residue.accurate (Window.Coupled.read 5) (Window.Coupled.old 5) 36 0 (Window.Residue.machine (Window.Coupled.read 5) (Window.Coupled.old 5) 36 0)) := k1
example : ¬(Window.Common.suite (Window.Coupled.read 5) (Window.ref 6 0) [2,1,2] (Window.Schedule.targets 5)) := k2
example : ¬(¬ Window.Common.suite (Window.Coupled.read 5) (Window.Coupled.old 5) [2,1,2] (Window.Schedule.targets 5)) := k3
example : ¬(Window.Common.suite (Window.Coupled.read 5) (Window.Coupled.old 5) [5] (Window.Schedule.targets 5)) := k4
example : ¬(Window.Common.standard [2,1,2] (Window.Common.fixed 5)) := k5
example : ¬(¬ Window.Common.standard [2,1,2] (Window.Common.anchored 5)) := k6
example : ¬(Window.Common.standard [5] (Window.Common.anchored 5)) := k7
example : ¬(Window.Schedule.allSingle (fun _ => 1)) := k8
example : ¬(¬ Window.Schedule.allPools (fun _ => 1)) := k9
example : ¬(Window.Schedule.uniform 5 [2,1,2]) := k10
example : ¬(¬ Window.Schedule.pointwise 5 3 [2,1,2]) := k11
example : ¬(Window.inherits Meter.Clock.lastBit (Window.Cap.extremal 101 100) 101 0 98) := k12
example : ¬(¬ Window.inherits Meter.Clock.lastBit (Window.Cap.extremal 101 100) 101 0 99) := k13
example : ¬(Window.inherits Meter.Clock.lastBit (Window.Cap.extremal 101 101) 101 0 99) := k14
example : ¬(¬ Window.inherits Meter.Clock.lastBit (Window.Cap.extremal 101 101) 101 0 100) := k15
example : ¬(Window.inherits Meter.Clock.lastBit (Window.Reset.pool 100) 102 0 99) := k16
example : ¬(¬ Window.inherits Meter.Clock.lastBit (Window.Reset.pool 100) 102 0 100) := k17
example : ¬(Window.Portfolio.can Meter.Clock.lastBit 5 0 [1,2,0] (Window.ref 6 0) ↔ Window.Portfolio.can Meter.Clock.lastBit 5 0 [3] (Window.ref 6 0)) := k18
example : ¬(Window.Fan.suite 100 4 25) := k19
example : ¬(¬Window.Fan.suite 100 4 24) := k20
example : ¬(Window.Fan.suite 100 1 100) := k21
example : ¬(¬Window.Fan.suite 100 1 99) := k22
example : ¬(Window.Fan.suite 100 100 1) := k23
example : ¬(Window.Fan.passes 100 (Window.Fan.detector 100 (fun _ => True)) .beginAt) := k24
