import Results
theorem k0 : Drain.Rate.actual 3 true 3 0 Drain.Rate.dates := Drain.Rate.examples.1
theorem k1 : ¬Drain.Rate.actual 3 true 2 100 Drain.Rate.dates := Drain.Rate.examples.2.1
theorem k2 : Drain.Rate.actual 3 false 6 0 Drain.Rate.dates := Drain.Rate.examples.2.2.1
theorem k3 : ¬Drain.Rate.actual 3 false 5 0 Drain.Rate.dates := Drain.Rate.examples.2.2.2.1
theorem k4 : Drain.Rate.actual 3 false 3 3 Drain.Rate.dates := Drain.Rate.examples.2.2.2.2.1
theorem k5 : ¬Drain.Rate.actual 3 false 3 2 Drain.Rate.dates := Drain.Rate.examples.2.2.2.2.2
theorem k6 : ¬Drain.Rate.actual 2 true 10000 10000 Drain.Rate.dates := Drain.Rate.unstable _ _
theorem k7 : (Drain.sensor true).wins (Drain.unseen 2) 2 := Drain.twoTicks
theorem k8 : ¬(Drain.sensor true).wins (Drain.unseen 1) 1 := Drain.short
theorem k9 : ¬(Drain.sensor false).wins (Drain.unseen 500) 500 := Drain.bad _
theorem k10 : Residual.front.g.Holds Residual.front.e 1 0 := Drain.Queue.noBoundInGeneral.2
theorem k11 : ¬(Residual.fine (fun _ => True)).g.Holds (Residual.fine (fun _ => True)).e 99 0 := Drain.Queue.noBoundInGeneral.1 _ _
theorem k12 : ¬Drain.Queue.fits [0,1,2] (fun w => ∃ i,i∈([0,1,2] : List Nat) ∧ Drain.Queue.single i=w) 2 := (Drain.Queue.tight (L:=[0,1,2]) (by decide) (by decide)).1
theorem k13 : Drain.Code.relay ([0,1,2,3,4,5,6,7] : List Nat) 3 1 2 9 := (Drain.Code.optimal (by decide) (by decide) _ _ _ _ (by decide)).mpr (by decide)
theorem k14 : ¬Drain.Code.relay ([0,1,2,3,4,5,6,7] : List Nat) 3 1 2 8 := fun u => (by decide : ¬Drain.Code.duration 4 3 1≤8) ((Drain.Code.optimal (by decide) (by decide) _ _ _ 2 (by decide)).mp u)
theorem k15 : Reveal.Delay.achievable 8 2 3 1 5 6 := Reveal.Delay.exampleLate.1
theorem k16 : ¬Reveal.Delay.achievable 8 2 3 1 5 5 := Reveal.Delay.exampleLate.2
theorem k17 : Reveal.Delay.achievable 8 8 3 1 5 2 := Reveal.Delay.lateEight.1
theorem k18 : ¬Reveal.Delay.achievable 8 8 3 1 5 1 := Reveal.Delay.lateEight.2
theorem k19 : ∃ p,(Reveal.Delay.progressive 1).protects (fun _ => 3) 1 p := Reveal.Delay.spread.1
theorem k20 : ¬∃ p,(Reveal.Delay.progressive 0).protects (fun _ => 3) 1 p := Reveal.Delay.spread.2
