import BinaryEdge
theorem k0 : Window.Binary.hard (Window.Ternary.sensor 5) 5 (Window.Schedule.targets 5) := Window.Binary.three 5 (by decide)
theorem k1 : ¬ Window.Binary.few (Window.Ternary.sensor 5) := Window.Binary.needsThree _ 5 (by decide) _ (Window.Binary.three 5 (by decide))
theorem k2 : Window.Common.suite (Window.Ternary.sensor 5) (Window.ref 6 0) [2,1,2] (Window.Schedule.targets 5) := Window.Ternary.five.1
theorem k3 : ¬ Window.Common.suite (Window.Ternary.sensor 5) (Window.Reset.pool 5) [2,1,2] (Window.Schedule.targets 5) := Window.Ternary.five.2.1
theorem k4 : Window.Common.suite (Window.Ternary.sensor 5) (Window.Reset.pool 5) [5] (Window.Schedule.targets 5) := Window.Ternary.five.2.2
theorem k5 : Window.Cross.exactOn (by decide : 0<5) (Window.Cross.monitor 5) := Window.Cross.upper (by decide : 0<5)
theorem k6 : Window.Residue.accurate (Window.Coupled.read 5) (Window.Coupled.old 5) 36 0 (Window.Residue.machine (Window.Coupled.read 5) (Window.Coupled.old 5) 36 0) := Window.Residue.enough _ _ _ _
theorem k7 : Window.Common.suite (Window.Coupled.read 5) (Window.ref 6 0) [2,1,2] (Window.Schedule.targets 5) := Window.Coupled.five.1
theorem k8 : ¬ Window.Common.suite (Window.Coupled.read 5) (Window.Coupled.old 5) [2,1,2] (Window.Schedule.targets 5) := Window.Coupled.five.2.1
theorem k9 : Window.Common.suite (Window.Coupled.read 5) (Window.Coupled.old 5) [5] (Window.Schedule.targets 5) := Window.Coupled.five.2.2
theorem k10 : Window.Common.standard [2,1,2] (Window.Common.fixed 5) := (Window.Common.totalLaw 5 2 [1,2]).mpr (by decide)
theorem k11 : ¬ Window.Common.standard [2,1,2] (Window.Common.anchored 5) := fun h => by have := (Window.Common.anchoredPeak 5 2 [1,2]).mp h; simp at this
theorem k12 : Window.Common.standard [5] (Window.Common.anchored 5) := (Window.Common.anchoredPeak 5 5 []).mpr ⟨5,List.mem_cons_self,Nat.le_refl _⟩
theorem k13 : Window.Schedule.allSingle (fun _ => 1) := Window.Schedule.separation.1
theorem k14 : ¬ Window.Schedule.allPools (fun _ => 1) := Window.Schedule.separation.2
theorem k15 : Window.Schedule.uniform 5 [2,1,2] := (Window.Schedule.total 5 2 [1,2]).mpr (by decide)
theorem k16 : ¬ Window.Schedule.pointwise 5 3 [2,1,2] := fun h => by have := (Window.Schedule.peak 5 3 [2,1,2]).mp h; simp at this; omega
theorem k17 : Window.inherits Meter.Clock.lastBit (Window.Cap.extremal 101 100) 101 0 98 := Classical.byContradiction (fun a => (by decide : ¬ Window.Cap.bound 101 100 ≤ 98) ((Window.Cap.lower _ _ _).mp a))
theorem k18 : ¬ Window.inherits Meter.Clock.lastBit (Window.Cap.extremal 101 100) 101 0 99 := (Window.Cap.lower _ _ _).mpr (by decide)
theorem k19 : Window.inherits Meter.Clock.lastBit (Window.Cap.extremal 101 101) 101 0 99 := Classical.byContradiction (fun a => (by decide : ¬ Window.Cap.bound 101 101 ≤ 99) ((Window.Cap.lower _ _ _).mp a))
theorem k20 : ¬ Window.inherits Meter.Clock.lastBit (Window.Cap.extremal 101 101) 101 0 100 := (Window.Cap.lower _ _ _).mpr (by decide)
theorem k21 : Window.inherits Meter.Clock.lastBit (Window.Reset.pool 100) 102 0 99 := (Window.Reset.noPooling 100).1 99 (by decide)
theorem k22 : ¬ Window.inherits Meter.Clock.lastBit (Window.Reset.pool 100) 102 0 100 := (Window.Reset.noPooling 100).2
theorem k23 : Window.Portfolio.can Meter.Clock.lastBit 5 0 [1,2,0] (Window.ref 6 0) ↔ Window.Portfolio.can Meter.Clock.lastBit 5 0 [3] (Window.ref 6 0) := Window.Portfolio.coalesce _ _ _ (by decide : 0<5) _ 1 [2,0]
theorem k24 : Window.Fan.suite 100 4 25 := Window.Fan.concrete.1
theorem k25 : ¬Window.Fan.suite 100 4 24 := Window.Fan.concrete.2.1
theorem k26 : Window.Fan.suite 100 1 100 := Window.Fan.concrete.2.2.1
theorem k27 : ¬Window.Fan.suite 100 1 99 := Window.Fan.concrete.2.2.2.1
theorem k28 : Window.Fan.suite 100 100 1 := Window.Fan.concrete.2.2.2.2
theorem k29 : Window.Fan.passes 100 (Window.Fan.detector 100 (fun _ => True)) .beginAt := (Window.Fan.one (by decide : 0<100)).1
