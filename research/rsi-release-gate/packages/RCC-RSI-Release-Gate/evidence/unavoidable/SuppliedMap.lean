import Protected
namespace SuppliedMap
def vec (k : Nat) (i : Fin 10) := k.testBit i.val
def graph (k : Nat) (i j : Fin 10) := k.testBit (i.val*10+j.val)
def demo : Anchor.Layout 10 := ⟨vec 1,vec 1016,graph 8194⟩
theorem checked : Anchor.viable demo=false := by decide +kernel
theorem conclusion : ¬Protected.StaticProof demo := by
  intro a; have w := (Protected.staticProof demo).mp a; exact Bool.noConfusion (checked.symm.trans w)
theorem membership : (List.finRange 10).all (fun i =>
  decide (Anchor.red demo i=vec 1019 i))=true := by decide +kernel
theorem output : (List.finRange 10).all (fun i => (List.finRange 10).all (fun j =>
  decide (Anchor.filterEdge demo (graph 68158982) i j=graph 9734 i j)))=true := by decide +kernel
#print axioms conclusion
#print axioms membership
#print axioms output
end SuppliedMap
