import Witnesses
theorem k0 : Meter.refines (Meter.Clock.eye Meter.Clock.opaqueClock) Meter.Cases.before Meter.Cases.after := Meter.Cases.old
theorem k1 : ¬Meter.refines (Meter.Clock.eye Meter.Clock.lastBit) Meter.Cases.before Meter.Cases.after := Meter.Cases.fails
theorem k2 : Meter.Clock.implies Meter.Clock.lastBit id := Meter.Clock.oneBit.1
theorem k3 : Meter.Clock.implies id Meter.Clock.lastBit := Meter.Clock.oneBit.2
theorem k4 : Meter.Clock.lastBit 2=Meter.Clock.lastBit 4 := Meter.Cases.initial
theorem k5 : ¬∃ r : Bool → Nat,∀ t,0<t → r (Meter.Clock.lastBit t)=t := Meter.Cases.notRecoverable
theorem k6 : Meter.Depth.separates (Meter.Clock.eye id) 100 1 := Meter.Cases.gap.1
theorem k7 : Meter.Depth.separates (Meter.Clock.eye Meter.Clock.lastBit) 100 100 := Meter.Cases.gap.2.1
theorem k8 : ¬Meter.Depth.separates (Meter.Clock.eye Meter.Clock.lastBit) 100 99 := Meter.Cases.gap.2.2
theorem k9 : Meter.Clock.implies Meter.Clock.lastBit Meter.Cases.other := Meter.Cases.strict.1
theorem k10 : Meter.Clock.implies Meter.Cases.other Meter.Clock.lastBit := Meter.Cases.strict.2.1
