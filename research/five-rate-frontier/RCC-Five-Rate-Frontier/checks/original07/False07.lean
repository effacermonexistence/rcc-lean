import Audit
example : Example.opt 2 1 = 8 := Example.costs
example : ∃ a : Bool, ∀ x : Bool, a = x := Limits.stalePair
example : ∃ a : Fin 3, ∀ x : Fin 3, a ≠ x := Evidence.pairwiseNotEnough
example : Ground.Proof (fun (_ : Unit) d => d ()) (fun _ => False) () := Ground.noCircular
example : Dynamic.Win Dynamic.timer none := Dynamic.finiteOnly
