import Transport
namespace Replace.Channel
variable {X Y : Type}
-- X can include a generation, installed policy, previous status, and a command.
-- Y is all the successor can read. No factorization of failures is assumed.
def feasible (R : X → Y → Prop) (b : X → Bool) :=
  ∃ f : Y → Bool, ∀ x y, R x y → f y=b x
theorem exactCode (R : X → Y → Prop) (b : X → Bool) :
    feasible R b ↔ ∀ i j y,R i y → R j y → b i=b j := by
  classical
  constructor
  · rintro ⟨f,h⟩ i j y a v
    exact (h _ _ a).symm.trans (h _ _ v)
  · intro h
    refine ⟨fun y => decide (∃ i, R i y ∧ b i=true),?_⟩
    intro x y r
    cases e : b x with
    | true => exact decide_eq_true ⟨x,r,e⟩
    | false =>
      apply decide_eq_false
      rintro ⟨i,v,t⟩
      exact Bool.noConfusion (e.symm.trans ((h x i y r v).trans t))
-- A new format may have no decoder in common with an old one unless the format is known.
def write (k b : Bool) (y : Bool) := y=Swap.encode k b
theorem known (k : Bool) : feasible (write k) id :=
  ⟨Swap.encode k,fun b y e => by rw [show y=Swap.encode k b from e];exact Swap.inverse _ _⟩
theorem hidden : ¬ feasible (fun b y => ∃ k,write k b y) id := by
  intro h
  have : false=true := (exactCode _ _).mp h false true false ⟨false,rfl⟩ ⟨true,rfl⟩
  cases this
theorem newFormat : feasible
    (fun b z : _ => write (Prod.fst (z : Bool × Bool)) b z.2) id :=
  ⟨fun z => Swap.encode z.1 z.2,fun b z e => by
    change Swap.encode z.1 z.2=b
    rw [show z.2=Swap.encode z.1 b from e]; exact Swap.inverse _ _⟩
end Replace.Channel
