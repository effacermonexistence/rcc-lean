import CoverageLaw
import Channel
import Limits
theorem ok0 : Cross.Timing.timed 9 67 := Cross.Timing.sixtySeven.1
theorem ok1 : ¬Cross.Timing.timed 9 66 := Cross.Timing.sixtySeven.2
theorem ok2 : Cross.Timing.byTime (fun t => t/2) 9 134 := Cross.Timing.halfSpeed.1
theorem ok3 : ¬Cross.Timing.byTime (fun t => t/2) 9 133 := Cross.Timing.halfSpeed.2
theorem ok4 : Mutable.possible Cross.Hidden.arena Cross.Hidden.ports (Mutable.Rotation.D Endo.Example.dates) := Cross.Hidden.full
theorem ok5 : ¬Cross.blind Cross.Hidden.arena Cross.Hidden.ports (Mutable.Rotation.D Endo.Example.dates) (fun g _ => g) := Cross.Hidden.strict.2
theorem ok6 : Cross.Physical.correct Cross.Physical.circuit := Cross.Physical.operational
theorem ok7 : ¬Cross.Physical.correct (fun _ _ => True) := Cross.Physical.faultyAggregate
theorem ok8 : ¬∃ p,Cross.Oracles.causal p ∧ ∀ a,Cross.Oracles.guess.runs a (p a) := Cross.Oracles.noOnline
theorem ok9 : Cross.Cost.buys 12 0 0 Endo.Design.finish 1 1 1 1 0 6 := Cross.Cost.test.1
theorem ok10 : ¬Cross.Cost.buys 12 0 0 Endo.Design.finish 1 1 1 1 0 5 := Cross.Cost.test.2.1
theorem ok11 : ¬Boundary.forever.Cover Boundary.countdown := Boundary.omegaGap
theorem ok12 : ¬Boundary.LTS.once.Cover (Boundary.LTS.once.residual [()]) := Boundary.LTS.noReset
theorem ok13 : ¬(Shield.Demo.rig false).verified Shield.Demo.fixed 1 0 := Cross.CoverageLaw.stronger.2.2
