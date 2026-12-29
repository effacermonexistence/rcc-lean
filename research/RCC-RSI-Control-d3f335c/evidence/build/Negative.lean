import Positive
example : ¬(Joint.Protocol (fun x y : RCC17.Path => x=y) id Challenge.Clock.cal 1 1) := ok0
example : ¬(¬Challenge.Clock.Online Challenge.Clock.cal 1 2) := ok1
example : ¬(¬∃ p, Audit.split.Wins p) := ok2
example : ¬(¬Audit.annual.whole.Holds (Audit.annual.step id) 1 9) := ok3
example : ¬(¬∃ p, Audit.either.robust [] p) := ok4
example : ¬(¬∃ x, ∀ i,Audit.menu i x) := ok5
example : ¬(¬Twin.code Twin.Five.box 3 3 2) := ok6
example : ¬(Twin.code Twin.Five.box 3 3 3) := ok7
example : ¬(¬OneTag.joint SplitExample.regime 2 1 3 SplitExample.observation id) := ok8
example : ¬(¬(Mutable.system Mutable.growing).affordable 1 0 List.length 999) := ok9
example : ¬(¬(Mutable.system Mutable.swap).affordable 1 0 List.length 1) := ok10
example : ¬(¬(Mutable.system Mutable.bundled).affordable 1 0 List.length 0) := ok11
example : ¬(¬Coupled.possible SplitExample.regime 2 1 3 SplitExample.observation id (fun _ => ⟨_,rfl⟩) true) := ok12
example : ¬(Coupled.possible SplitExample.regime 2 1 4 SplitExample.observation id (fun _ => ⟨_,rfl⟩) true) := ok13
example : ¬(SplitExample.fits 3 1 2) := ok14
example : ¬(Coupled.noPaths.Wins Coupled.bypass) := ok15
