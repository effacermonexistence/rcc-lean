import Accept
open Reality Serial Running
example : ¬(Safe Seal.infinite id ()) := ok00
example : ¬(Live Seal.infinite id ()) := ok01
example : ¬(Nonempty (Coverage.Certificate Fibers.shadow () id Bool)) := ok02
example : ¬(¬Nonempty (Coverage.Certificate Fibers.shadow () id Unit)) := ok03
example : ¬(∀ w,Pooled.viable w) := ok04
example : ¬(¬Safe (Pressure.rotate (fun _ => false) (fun i => decide (i=37))) id ()) := ok05
example : ¬(Roster.reads 4 1 1 1) := ok06
example : ¬(¬Roster.reads 4 1 1 2) := ok07
example : ¬(inspect standard 9) := ok08
example : ¬(¬inspect standard 8) := ok09
example : ¬(¬∃ q : Poll.Tree Nat 500,ProbeTree.exact ProbeTree.point 1 (fun _ => 1) q) := ok10
example : ¬(¬∃ q : Poll.Tree Nat 6,ProbeTree.exact (fun (_ : Unit) k => StressCases.masked 0 0 k) 0 (fun _ => 0) q) := ok11
example : ¬(¬∃ l : List (Fin 4),l.length≤11 ∧ ProbeTree.exact ProbeTree.detects 1 (fun _ => 1) (ProbeTree.fixed l)) := ok12
example : ¬(¬∃ p,Safe (StressCases.late true) p ()) := ok13
example : ¬(repeated standard 8 4 2) := ok14
example : ¬(¬repeated standard 8 4 3) := ok15
example : ¬(¬deployed standard 8 99999 false) := ok16
example : ¬(deployed Sustain.limited 5 0 false) := ok17
example : ¬(¬Coupling.unlimitedFixed Sustain.limited 5) := ok18
example : ¬(deployed Sustain.fastRig 7 0 false) := ok19
example : ¬(¬deployed Sustain.fastRig 8 0 false) := ok20
example : ¬(¬deployed Sustain.limited 5 100 true) := ok21
example : ¬(¬∃ H,∀ w t,StressCases.paid w t≤H) := ok22
example : ¬(¬∃ p,Safe (Boundary.delayed) p (some 17)) := ok23
example : ¬(Live (Rotation.gate false) Rotation.idle (fun _ => true)) := ok24
example : ¬(¬Safe (Drop.badPlant .closure) (Drop.candidate .closure) () ∨ ¬Live (Drop.badPlant .closure) (Drop.candidate .closure) ()) := ok25
