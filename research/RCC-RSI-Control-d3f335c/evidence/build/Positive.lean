import Trade
theorem ok0 : Joint.Protocol (fun x y : RCC17.Path => x=y) id Challenge.Clock.cal 1 1 := Audit.causality.1
theorem ok1 : ¬Challenge.Clock.Online Challenge.Clock.cal 1 2 := Audit.causality.2 1
theorem ok2 : ¬∃ p, Audit.split.Wins p := Audit.cutsNotEnough.2
theorem ok3 : ¬Audit.annual.whole.Holds (Audit.annual.step id) 1 9 := Audit.scopeGap.2 9
theorem ok4 : ¬∃ p, Audit.either.robust [] p := Audit.zeroIsNotEmpty.2.1
theorem ok5 : ¬∃ x, ∀ i,Audit.menu i x := Audit.triple.2
theorem ok6 : ¬Twin.code Twin.Five.box 3 3 2 := Twin.Five.exact.1
theorem ok7 : Twin.code Twin.Five.box 3 3 3 := Twin.Five.exact.2
theorem ok8 : ¬OneTag.joint SplitExample.regime 2 1 3 SplitExample.observation id := fun a => (by decide : ¬4≤3) ((SplitExample.exact 3).mp a)
theorem ok9 : ¬(Mutable.system Mutable.growing).affordable 1 0 List.length 999 := Mutable.lateGap.2 999
theorem ok10 : ¬(Mutable.system Mutable.swap).affordable 1 0 List.length 1 := fun a => (by decide : ¬2≤1) ((Mutable.alternating 1).mp a)
theorem ok11 : ¬(Mutable.system Mutable.bundled).affordable 1 0 List.length 0 := Mutable.paysOnce.2
theorem ok12 : ¬Coupled.possible SplitExample.regime 2 1 3 SplitExample.observation id (fun _ => ⟨_,rfl⟩) true := fun h => (by decide : ¬4≤3) ((Coupled.four 3).mp h)
theorem ok13 : Coupled.possible SplitExample.regime 2 1 4 SplitExample.observation id (fun _ => ⟨_,rfl⟩) true := (Coupled.four 4).mpr (Nat.le_refl _)
theorem ok14 : SplitExample.fits 3 1 2 := (SplitExample.trade 3 1 2).mpr (by decide)
theorem ok15 : Coupled.noPaths.Wins Coupled.bypass := Coupled.underpriced.1
