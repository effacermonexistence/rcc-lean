import Witness
example : ¬(Drain.Rate.actual 3 true 3 0 Drain.Rate.dates) := k0
example : ¬(¬Drain.Rate.actual 3 true 2 100 Drain.Rate.dates) := k1
example : ¬(Drain.Rate.actual 3 false 6 0 Drain.Rate.dates) := k2
example : ¬(¬Drain.Rate.actual 3 false 5 0 Drain.Rate.dates) := k3
example : ¬(Drain.Rate.actual 3 false 3 3 Drain.Rate.dates) := k4
example : ¬(¬Drain.Rate.actual 3 false 3 2 Drain.Rate.dates) := k5
example : ¬(¬Drain.Rate.actual 2 true 10000 10000 Drain.Rate.dates) := k6
example : ¬((Drain.sensor true).wins (Drain.unseen 2) 2) := k7
example : ¬(¬(Drain.sensor true).wins (Drain.unseen 1) 1) := k8
example : ¬(¬(Drain.sensor false).wins (Drain.unseen 500) 500) := k9
example : ¬(Residual.front.g.Holds Residual.front.e 1 0) := k10
example : ¬(¬(Residual.fine (fun _ => True)).g.Holds (Residual.fine (fun _ => True)).e 99 0) := k11
example : ¬(¬Drain.Queue.fits [0,1,2] (fun w => ∃ i,i∈([0,1,2] : List Nat) ∧ Drain.Queue.single i=w) 2) := k12
example : ¬(Drain.Code.relay ([0,1,2,3,4,5,6,7] : List Nat) 3 1 2 9) := k13
example : ¬(¬Drain.Code.relay ([0,1,2,3,4,5,6,7] : List Nat) 3 1 2 8) := k14
example : ¬(Reveal.Delay.achievable 8 2 3 1 5 6) := k15
example : ¬(¬Reveal.Delay.achievable 8 2 3 1 5 5) := k16
example : ¬(Reveal.Delay.achievable 8 8 3 1 5 2) := k17
example : ¬(¬Reveal.Delay.achievable 8 8 3 1 5 1) := k18
example : ¬(∃ p,(Reveal.Delay.progressive 1).protects (fun _ => 3) 1 p) := k19
example : ¬(¬∃ p,(Reveal.Delay.progressive 0).protects (fun _ => 3) 1 p) := k20
