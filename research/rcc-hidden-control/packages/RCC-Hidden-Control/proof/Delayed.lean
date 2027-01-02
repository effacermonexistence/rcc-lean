import Resolution

namespace Delayed
open Wire
-- Even on repeated veto input, an arbitrary latent counter can mimic
-- a silent sink for any prescribed finite number of steps.
def pass : Machine Unit Unit Bool := fun _ _ => (false,())
def hidden : Machine Nat Unit Bool := fun k _ => (decide (k=0),k-1)

theorem before (l : List Unit) (n : Nat) (e : l.length≤n) :
    (play hidden n l).1=(play pass () l).1 ∧ (play hidden n l).2=n-l.length := by
  induction l generalizing n with
  | nil => simp [play]
  | cons i t ih =>
    rw [List.length_cons] at e
    have b : n≠0 := by omega
    obtain ⟨p,q⟩ := ih (n-1) (by omega)
    simp only [play,hidden,pass,decide_eq_false b,List.length_cons]
    exact ⟨congrArg (List.cons false) p,q.trans (by omega)⟩

theorem late (n : Nat) : (play hidden n (List.replicate (n+1) ())).1 ≠
    (play pass () (List.replicate (n+1) ())).1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    simp [List.replicate_succ,play,hidden,pass] at ih ⊢
    exact ih

theorem anyFinite (cap : Nat) :
    (∀ l : List Unit, l.length≤cap → (play hidden cap l).1=(play pass () l).1) ∧
    (∃ l, (play hidden cap l).1≠(play pass () l).1) :=
  ⟨fun l e => (before l cap e).1,_,late cap⟩
end Delayed

namespace Recall
open Hidden
-- The hidden bit is reported only once. All later public replies are zero.
-- The second coordinate is true once the initial announcement has passed.
abbrev State := Bool × Bool
def system : System State Unit Bool Unit Bool where
  frame :=
    {env := fun x _ _ _ y => y=(x.1,true)
     duty := fun x _ a _ _ => x.2=true → a=x.1
     debt := fun _ => False}
  tell x _ _ _ _ := if x.2 then false else x.1

def start (s : State) := s.2=false

def first : Hist Unit Bool Bool → Bool
  | [] => false
  | [(_,_,b)] => b
  | _::p::t => first (p::t)

def rule : Policy Unit Bool Bool := fun h _ a => a=first h

theorem tracks {h x} (v : Path system 0 start rule h x) :
    (x.1.2=true → first h=x.1.1) ∧ (h=[] ↔ x.1.2=false) ∧ x.2=0 := by
  induction v with
  | start p =>
    have e : _=false := p.1
    exact ⟨fun a => False.elim (by rw [e] at a;contradiction),⟨fun _ => e,fun _ => rfl⟩,p.2⟩
  | @more h x i a o y v c e ih =>
    have eq : y.1=(x.1.1,true) := e.1
    have t : y.2=0 := by rw [e.2,Charter.Clock.advance];simp [system]
    rw [eq]
    refine ⟨?_,by simp,t⟩
    intro _
    cases h with
    | nil =>
      have p := ih.2.1.mp rfl
      simp [first,system,p]
    | cons j z =>
      have b : x.1.2=true := by
        cases f : x.1.2 with
        | true => rfl
        | false => have := ih.2.1.mpr f;contradiction
      exact ih.1 b

theorem withMemory : safe system 0 start rule := by
  intro h x v
  obtain ⟨q,_,t⟩ := tracks v
  refine ⟨⟨Nat.le_of_eq t,fun f => False.elim f⟩,?_⟩
  intro i
  refine ⟨⟨_,rfl⟩,?_⟩
  intro a u
  refine ⟨⟨(),((x.1.1,true),Charter.Clock.advance system.frame 0 x.1 x.2 (x.1.1,true)),rfl,rfl⟩,?_⟩
  intro o y _ j
  exact Eq.trans u (q j)

theorem withoutMemory (m : Unit → Bool → Prop) : ¬safe system 0 start (fun _ => m) := by
  intro w
  have r (b : Bool) : Path system 0 start (fun _ => m) [] ((b,false),0) := .start ⟨rfl,rfl⟩
  obtain ⟨a,k⟩ := ((w _ _ (r false)).2 ()).1
  have eq (b : Bool) : a=b := by
    have v : Path system 0 start (fun _ => m) [((),a,b)] ((b,true),0) :=
      .more (o:=()) (r b) k ⟨rfl,by simp [Charter.Clock.advance,system]⟩
    have h := ((w _ _ v).2 ()).2 a k
    exact h.2 () ((b,true),0) ⟨rfl,by simp [Charter.Clock.advance,system]⟩ rfl
  have := (eq true).symm.trans (eq false)
  contradiction
end Recall
