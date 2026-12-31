import StressCases
open Reality Serial Running
theorem ok00 : Safe Seal.infinite id () := Seal.symbolic.1
theorem ok01 : Live Seal.infinite id () := Seal.symbolic.2
theorem ok02 : Nonempty (Coverage.Certificate Fibers.shadow () id Bool) := Fibers.sharp.2.1
theorem ok03 : ¬Nonempty (Coverage.Certificate Fibers.shadow () id Unit) := Fibers.sharp.2.2
theorem ok04 : ∀ w,Pooled.viable w := Pooled.noPooling.1
theorem ok05 : ¬Safe (Pressure.rotate (fun _ => false) (fun i => decide (i=37))) id () := Pressure.single
theorem ok06 : Roster.reads 4 1 1 1 := Roster.adjacent.1
theorem ok07 : ¬Roster.reads 4 1 1 2 := Roster.adjacent.2
theorem ok08 : inspect standard 9 := (probes ..).mpr (by decide)
theorem ok09 : ¬inspect standard 8 := fun v => (by decide : ¬trials standard≤8) ((probes ..).mp v)
theorem ok10 : ¬∃ q : Poll.Tree Nat 500,ProbeTree.exact ProbeTree.point 1 (fun _ => 1) q := ProbeTree.noBound _ _ _
theorem ok11 : ¬∃ q : Poll.Tree Nat 6,ProbeTree.exact (fun (_ : Unit) k => StressCases.masked 0 0 k) 0 (fun _ => 0) q := StressCases.persistent 6 0
theorem ok12 : ¬∃ l : List (Fin 4),l.length≤11 ∧ ProbeTree.exact ProbeTree.detects 1 (fun _ => 1) (ProbeTree.fixed l) := fun v => (by decide : ¬4*(1+1+1)≤11) ((ProbeTree.fixedPrice 4 1 1 11).mp v)
theorem ok13 : ¬∃ p,Safe (StressCases.late true) p () := StressCases.race.2
theorem ok14 : repeated standard 8 4 2 := oneShotTrap.1
theorem ok15 : ¬repeated standard 8 4 3 := oneShotTrap.2.1
theorem ok16 : ¬deployed standard 8 99999 false := oneShotTrap.2.2 _
theorem ok17 : deployed Sustain.limited 5 0 false := (StressCases.thresholdGap 0).1
theorem ok18 : ¬Coupling.unlimitedFixed Sustain.limited 5 := (StressCases.thresholdGap 0).2.1
theorem ok19 : deployed Sustain.fastRig 7 0 false := (StressCases.thresholdGap 0).2.2.1
theorem ok20 : ¬deployed Sustain.fastRig 8 0 false := (StressCases.thresholdGap 0).2.2.2
theorem ok21 : ¬deployed Sustain.limited 5 100 true := (Sustain.operating 100).2.2
theorem ok22 : ¬∃ H,∀ w t,StressCases.paid w t≤H := StressCases.uniformFails.2
theorem ok23 : ¬∃ p,Safe (Boundary.delayed) p (some 17) := fun h => Option.noConfusion ((Boundary.delayedIff _ _).mp h.choose_spec)
theorem ok24 : Live (Rotation.gate false) Rotation.idle (fun _ => true) := Pressure.starvation.1
theorem ok25 : ¬Safe (Drop.badPlant .closure) (Drop.candidate .closure) () ∨ ¬Live (Drop.badPlant .closure) (Drop.candidate .closure) () := by
  classical
  by_cases h : Safe (Drop.badPlant .closure) (Drop.candidate .closure) ()
  · exact .inr (fun a => Drop.damage _ ⟨h,a⟩)
  exact .inl h
