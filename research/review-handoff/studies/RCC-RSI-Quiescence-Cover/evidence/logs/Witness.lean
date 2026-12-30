import Cover
theorem k0 : Drain.Cover.relay Drain.Cover.eight (Drain.Cover.upto Drain.Cover.eight 1) 3 1 2 9 := (Drain.Cover.eightOne.2 9).mpr (by decide)
theorem k1 : ¬Drain.Cover.relay Drain.Cover.eight (Drain.Cover.upto Drain.Cover.eight 1) 3 1 2 8 := fun r => (by decide : ¬9≤8) ((Drain.Cover.eightOne.2 8).mp r)
theorem k2 : Drain.Cover.relay Drain.Cover.eight (Drain.Cover.upto Drain.Cover.eight 2) 3 1 2 17 := (Drain.Cover.eightTwo.2.1 17).mpr (by decide)
theorem k3 : ¬Drain.Cover.relay Drain.Cover.eight (Drain.Cover.upto Drain.Cover.eight 2) 3 1 2 16 := fun r => (by decide : ¬17≤16) ((Drain.Cover.eightTwo.2.1 16).mp r)
theorem k4 : Drain.Cover.relay Drain.Cover.eight (Drain.Cover.upto Drain.Cover.eight 2) 3 1 3 13 := (Drain.Cover.eightTwo.2.2.1 13).mpr (by decide)
theorem k5 : ¬Drain.Cover.relay Drain.Cover.eight (Drain.Cover.upto Drain.Cover.eight 2) 3 1 3 12 := fun r => (by decide : ¬13≤12) ((Drain.Cover.eightTwo.2.2.1 12).mp r)
theorem k6 : Drain.Cover.relay Drain.Cover.eight (Drain.Cover.upto Drain.Cover.eight 2) 3 1 4 11 := Drain.Cover.eightTwo.2.2.2.1
theorem k7 : Drain.Cover.relay Drain.Cover.eight (Drain.Cover.upto Drain.Cover.eight 2) 3 1 6 9 := Drain.Cover.eightTwo.2.2.2.2
theorem k8 : ¬Drain.Cover.relay Drain.Cover.eight (Drain.Cover.upto Drain.Cover.eight 3) 3 1 3 16 := fun r => (by decide : ¬Drain.Code.duration Drain.Cover.eight.length 3 1≤16) ((Drain.Cover.whole (by decide) (by decide) (by decide : 0<3) (by decide : 3≤3) 3 1 16).mp r)
theorem k9 : Drain.Cover.relay Drain.Cover.eight (Drain.Cover.upto Drain.Cover.eight 3) 3 1 4 13 := (Drain.Cover.next (by decide) (by decide) (by decide : 0<3) 3 1 13).mpr (by decide)
theorem k10 : ¬Drain.Cover.relay Drain.Cover.eight (Drain.Cover.upto Drain.Cover.eight 3) 3 1 4 12 := fun r => (by decide : ¬Drain.Code.duration (Drain.Cover.eight.length-Drain.Cover.eight.length/(3+1)) 3 1≤12) ((Drain.Cover.next (by decide) (by decide) (by decide : 0<3) 3 1 12).mp r)
theorem k11 : Drain.Code.relay Drain.Cover.eight 3 1 2 9 := (Drain.Cover.single (by decide) 3 1 2 9).mp ((Drain.Cover.eightOne.2 9).mpr (by decide))
