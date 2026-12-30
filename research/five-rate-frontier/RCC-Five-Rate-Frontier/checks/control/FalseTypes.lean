import TrueTypes
example : ¬(¬Dynamic.Win Dynamic.timer none) := good0
example : ¬(¬Upgrade.Basis Dynamic.timer) := good1
example : ¬(Dynamic.Survive Dynamic.timer 10 none) := good2
example : ¬(¬LiveAudit7.SafeTree (fun (_ : Unit) (_ : Unit) (_ : Unit) => False) (fun _ (_ : Unit) => False) (fun _ => 0) (fun _ => 0) (fun _ => True) 0 1) := good3
example : ¬(¬∃ d : Unit → Bool,∀ x : Bool,d ()=x) := good4
example : ¬(¬Info.Code (fun _ : Bool => ()) (fun _ => ()) (fun w a : Bool => a=w) 16) := good5
example : ¬(Info.Code (fun w : Observed7.Pair Nat => w) Prod.fst Observed7.good 2) := good6
example : ¬(Dynamic.Win Interruption7.stuck ()) := good7
example : ¬(¬Limits.Recover Interruption7.stuck (fun _ => False) 7 ()) := good8
example : ¬(¬Limits.Recover Interruption7.graph Interruption7.finished 42 none) := good9
example : ¬(Limits.Recover Interruption7.walk (fun s => s=true) 1 false) := good10
example : ¬(JointOrder.Mix JointOrder.two JointOrder.mid) := good11
example : ¬(¬JointOrder.Covers JointOrder.two JointOrder.mid) := good12
example : ¬(JointUniversal.Order JointUniversal.oldZero JointUniversal.joined) := good13
