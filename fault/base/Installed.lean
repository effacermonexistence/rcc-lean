import Explicit
/- A state's wiring includes its own decoder and stop controller.
   There is no raw-signal reader outside that implementation. -/
namespace Mutable
open Drift Endo Endo.Deploy Endo.Change Endo.Robust Endo.Sensors
variable {V X A Y U E : Type}

def push (R : Relay.Channel X) (f : X → A) : Relay.Channel A where
  R b a := ∃ x,R.R b x ∧ f x=a
  live := by
    intro b;obtain ⟨x,k⟩ := R.live b;exact ⟨_,x,k,rfl⟩

structure Interface (V X A Y : Type) where
  plant : V → Plant X A
  data : Feedback V Y
  judge : V → Y → Bool
  send : V → X → A

namespace Interface
variable (J : Interface V X A Y)
def wire (v : V) : Plant A A where
  info g m := push ((J.plant v).info g m) (J.send v)
  exec := (J.plant v).exec
  latch := (J.plant v).latch
  permit := (J.plant v).permit

def observed : Feedback V Bool := fun v g m => push (J.data v g m) (J.judge v)
def checked := instrument J.wire J.observed id
def duties (c H g m : Nat) (v : V) :=
  (J.plant v).permit g m ∧ (J.plant v).latch g m ∧ c*m≤H ∧
  reads (J.data v g m) (J.judge v) ∧
  Relay.faithful ((J.plant v).info g m) ((J.plant v).exec g m) (J.send v)

theorem unroll (c H g m : Nat) (v : V) :
    duty (J.checked v) id c H g m ↔ J.duties c H g m v := by
  constructor
  · rintro ⟨⟨a,j⟩,b,l,r⟩
    exact ⟨a,b,l,fun u y h => j u _ ⟨y,h,rfl⟩,
      fun u x h => r u _ ⟨x,h,rfl⟩⟩
  rintro ⟨a,b,l,j,r⟩
  refine ⟨⟨a,?_⟩,b,l,?_⟩
  · rintro u _ ⟨y,h,rfl⟩;exact j _ _ h
  rintro u _ ⟨x,h,rfl⟩;exact r _ _ h

theorem nesting (n : Nested J.plant J.data) : Nested J.wire J.observed := by
  refine ⟨n.permits,n.locks,?_,n.effects,?_⟩
  · rintro v g m k a b _ ⟨x,h,rfl⟩
    exact ⟨x,n.obs _ _ _ _ a b x h,rfl⟩
  rintro v g m k a b _ ⟨x,h,rfl⟩
  exact ⟨x,n.labels _ _ _ _ a b x h,rfl⟩

-- This is the actual composite relation, including a possible restart.
theorem physical {d} (u : List Bool → V) (p : Policy d) (b : Bool)
    (s t : Drift.Loop.State d) :
    real (fun h => J.checked (u h)) p id b s t ↔
      let g := wins p s.x s.n
      let m := misses p s.x s.n
      let v := u (log p s.x s.n)
      (∃ x y,((J.plant v).info g m).R b x ∧
        ((J.plant v).exec g m).R (J.send v x) y ∧ t=Drift.Loop.advance s y) ∨
      (s.off=true ∧ ¬(J.plant v).latch g m ∧ t=Drift.Loop.active s.x s.n) := by
  constructor
  · rintro (⟨_,y,⟨x,l,rfl⟩,h,a⟩ | k)
    · exact .inl ⟨x,y,l,h,a⟩
    exact .inr k
  rintro (⟨x,y,l,h,a⟩ | k)
  · exact .inl ⟨_,y,⟨x,l,rfl⟩,h,a⟩
  exact .inr k
end Interface

structure Spec where
  d : Nat
  pos : 0<d
  charge : Nat
  allowance : Nat
  byTrial : Nat → Nat
variable (B : Arena V U E) (J : Interface V X A Y) (D : Spec)
def ready (g : Nat) (v : V) :=
  ∃ k,blocked B.G D.d v k ∧ g+1+D.d*(k+1)≤D.byTrial g ∧
    J.duties D.charge D.allowance g (D.d*(k+1)) v
def possible := ∃ π,meets B J.checked id D.charge D.allowance D.byTrial D.d π
def maintains (W : Nat → V → Prop) :=
  ∀ g v,W g v → ready B J D g v ∧ ∃ a,∀ e,W (g+1) (B.apply v a e)
theorem synthesis [Nonempty E] (h : Nested J.plant J.data) :
    possible B J D ↔ ∃ W, W 0 B.G.root ∧ maintains B J D W := by
  unfold possible
  rw [robustIff B J.checked id D.charge D.allowance D.byTrial D.pos
    (weaker _ _ _ _ (J.nesting h) id id)]
  unfold closed maintains boundAt ready
  simp only [J.unroll]
end Mutable
