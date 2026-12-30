import OptimalSuite7
theorem good0 : ¬Dynamic.Win Dynamic.timer none := Dynamic.finiteOnly.2
theorem good1 : ¬Upgrade.Basis Dynamic.timer := Upgrade.timerNoBasis
theorem good2 : Dynamic.Survive Dynamic.timer 10 none := Dynamic.finiteOnly.1 10
theorem good3 : ¬LiveAudit7.SafeTree (fun (_ : Unit) (_ : Unit) (_ : Unit) => False) (fun _ (_ : Unit) => False) (fun _ => 0) (fun _ => 0) (fun _ => True) 0 1 := LiveAudit7.rejectSilence
theorem good4 : ¬∃ d : Unit → Bool,∀ x : Bool,d ()=x := LiveAudit7.noBinding
theorem good5 : ¬Info.Code (fun _ : Bool => ()) (fun _ => ()) (fun w a : Bool => a=w) 16 := Observed7.blindNone 16
theorem good6 : Info.Code (fun w : Observed7.Pair Nat => w) Prod.fst Observed7.good 2 := Observed7.informedTwo
theorem good7 : Dynamic.Win Interruption7.stuck () := Interruption7.activeNoRecovery.1
theorem good8 : ¬Limits.Recover Interruption7.stuck (fun _ => False) 7 () := Interruption7.activeNoRecovery.2 7
theorem good9 : ¬Limits.Recover Interruption7.graph Interruption7.finished 42 none := Interruption7.noUniform.1 42
theorem good10 : Limits.Recover Interruption7.walk (fun s => s=true) 1 false := Interruption7.reachesNotLocked.1
theorem good11 : JointOrder.Mix JointOrder.two JointOrder.mid := JointOrder.strict.1
theorem good12 : ¬JointOrder.Covers JointOrder.two JointOrder.mid := JointOrder.strict.2
theorem good13 : JointUniversal.Order JointUniversal.oldZero JointUniversal.joined := JointUniversal.zeroException.1
