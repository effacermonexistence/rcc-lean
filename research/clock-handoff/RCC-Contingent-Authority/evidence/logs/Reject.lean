import Witness
example : ¬(Meter.refines (Meter.Clock.eye Meter.Clock.opaqueClock) Meter.Cases.before Meter.Cases.after) := k0
example : ¬(¬Meter.refines (Meter.Clock.eye Meter.Clock.lastBit) Meter.Cases.before Meter.Cases.after) := k1
example : ¬(Meter.Clock.implies Meter.Clock.lastBit id) := k2
example : ¬(Meter.Clock.implies id Meter.Clock.lastBit) := k3
example : ¬(Meter.Clock.lastBit 2=Meter.Clock.lastBit 4) := k4
example : ¬(¬∃ r : Bool → Nat,∀ t,0<t → r (Meter.Clock.lastBit t)=t) := k5
example : ¬(Meter.Depth.separates (Meter.Clock.eye id) 100 1) := k6
example : ¬(Meter.Depth.separates (Meter.Clock.eye Meter.Clock.lastBit) 100 100) := k7
example : ¬(¬Meter.Depth.separates (Meter.Clock.eye Meter.Clock.lastBit) 100 99) := k8
example : ¬(Meter.Clock.implies Meter.Clock.lastBit Meter.Cases.other) := k9
example : ¬(Meter.Clock.implies Meter.Cases.other Meter.Clock.lastBit) := k10
