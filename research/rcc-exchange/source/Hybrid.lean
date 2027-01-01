import Std
namespace Hybrid
-- Hidden states include corruption history, time, model and physical layout.
-- No observer receives x. Branches may be nondeterministic and correlated.
structure Arena (X A Z : Type) where
  step : X → A → Z → X → Prop
  allowed : X → A → Prop
  safe : X → Prop
  goal : X → Prop
  reads : A → Nat
  acts : A → Nat
inductive Plan (A Z : Type)
| stop
| go (a : A) (next : Z → Plan A Z)
variable {X A Z : Type} (g : Arena X A Z)
def succ (B : X → Prop) (a : A) (z : Z) (y : X) :=
  ∃ x, B x ∧ g.step x a z y
def legal (x : X) (a : A) := g.safe x ∧ g.allowed x a ∧ ∃ z y, g.step x a z y

-- Only reachable branches cost anything; charge every feasible trace.
def executes : Plan A Z → X → Nat → Nat → Nat → Prop
| .stop,x,_,_,_ => g.safe x ∧ g.goal x
| .go _ _,_,0,_,_ => False
| .go a k,x,t+1,m,n => legal g x a ∧ g.reads a ≤ m ∧ g.acts a ≤ n ∧
  ∀ z y, g.step x a z y → executes (k z) y t (m-g.reads a) (n-g.acts a)

def can (B : X → Prop) (t m n : Nat) :=
  ∃ p, ∀ x, B x → executes g p x t m n
def terminal (B : X → Prop) := ∀ x, B x → g.safe x ∧ g.goal x
def win : Nat → (X → Prop) → Nat → Nat → Prop
| 0,B,_,_ => terminal g B
| t+1,B,m,n => terminal g B ∨ ∃ a, g.reads a ≤ m ∧ g.acts a ≤ n ∧
    (∀ x, B x → legal g x a) ∧
    ∀ z, win t (succ g B a z) (m-g.reads a) (n-g.acts a)

theorem exact (B : X → Prop) (t m n : Nat) : can g B t m n ↔ win g t B m n := by
  classical
  induction t generalizing B m n with
  | zero =>
    constructor
    · rintro ⟨(_|⟨a,k⟩),p⟩
      · exact p
      · exact fun x u => False.elim (p x u)
    · exact fun h => ⟨.stop,h⟩
  | succ t ih =>
    rw [win]
    constructor
    · rintro ⟨(_|⟨a,k⟩),p⟩
      · exact Or.inl p
      by_cases b : ∃ x, B x
      · obtain ⟨x,u⟩ := b
        refine Or.inr ⟨a,(p x u).2.1,(p x u).2.2.1,fun y v => (p y v).1,?_⟩
        intro z
        apply (ih ..).mp
        refine ⟨k z,?_⟩
        rintro y ⟨w,v,e⟩
        exact (p w v).2.2.2 z y e
      exact Or.inl (fun x u => False.elim (b ⟨x,u⟩))
    · rintro (endNow|⟨a,r,l,ok,h⟩)
      · exact ⟨.stop,endNow⟩
      have c := fun z => (ih ..).mpr (h z)
      exact ⟨.go a (fun z => (c z).choose),fun x u =>
        ⟨ok x u,r,l,fun z y e => (c z).choose_spec y ⟨x,u,e⟩⟩⟩

-- A weighted worst-path budget is not necessarily the weighted sum
-- of two separately maximized coordinates.
def scalar (u v : Nat) : Arena X A Z :=
  {g with reads := fun a => u*g.reads a+v*g.acts a, acts := fun _ => 0}

theorem weighted (B : X → Prop) (t u v b : Nat) :
  can (scalar g u v) B t b 0 ↔ win (scalar g u v) t B b 0 :=
  exact _ _ _ _ _
end Hybrid
