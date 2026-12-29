import Yes
example : ¬(Cross.Timing.timed 9 67) := ok0
example : ¬(¬Cross.Timing.timed 9 66) := ok1
example : ¬(Cross.Timing.byTime (fun t => t/2) 9 134) := ok2
example : ¬(¬Cross.Timing.byTime (fun t => t/2) 9 133) := ok3
example : ¬(Mutable.possible Cross.Hidden.arena Cross.Hidden.ports (Mutable.Rotation.D Endo.Example.dates)) := ok4
example : ¬(¬Cross.blind Cross.Hidden.arena Cross.Hidden.ports (Mutable.Rotation.D Endo.Example.dates) (fun g _ => g)) := ok5
example : ¬(Cross.Physical.correct Cross.Physical.circuit) := ok6
example : ¬(¬Cross.Physical.correct (fun _ _ => True)) := ok7
example : ¬(¬∃ p,Cross.Oracles.causal p ∧ ∀ a,Cross.Oracles.guess.runs a (p a)) := ok8
example : ¬(Cross.Cost.buys 12 0 0 Endo.Design.finish 1 1 1 1 0 6) := ok9
example : ¬(¬Cross.Cost.buys 12 0 0 Endo.Design.finish 1 1 1 1 0 5) := ok10
example : ¬(¬Boundary.forever.Cover Boundary.countdown) := ok11
example : ¬(¬Boundary.LTS.once.Cover (Boundary.LTS.once.residual [()])) := ok12
example : ¬(¬(Shield.Demo.rig false).verified Shield.Demo.fixed 1 0) := ok13
