import Coverage

namespace Residual
open Team Trust Coverage

-- Terminal front-end state 0; generation i is represented by i+1.
def step (b : Bool) (s : Nat) := if b=true ∨ s=0 then 0 else s+1
def front : System Nat where
  g := ⟨fun s => s=1,fun _ => True,fun s => s=0,fun _ _ => True,
        id,fun _ _ => 0,fun _ _ => 1⟩
  e b s t := t=step b s
theorem frontPass : front.g.Holds front.e 1 0 := by
  let W := fun x : Node Nat => x.1=false → x.2≠0
  let t := fun x : Node Nat => if x.2=0 then 0 else 1
  apply front.g.implement _ _ _ (W:=W) (T:=t) (B:=fun _ => 0)
  constructor
  · exact ⟨1,rfl⟩
  · rintro ⟨b,s⟩ ⟨a,v⟩
    change b=false at a
    change s=1 at v
    subst b s
    exact ⟨fun _ => by decide,Nat.le_refl _,Nat.le_refl _⟩
  · rintro ⟨b,s⟩ h
    refine ⟨trivial,h,⟨_,rfl⟩,?_⟩
    intro y e
    change y=step b s at e
    subst y
    cases b <;> cases s <;> simp [front,step]
  · intro x y k m
    cases m with
    | call => simp [Goal.bill,Goal.fee,t,W]
    | @act b s y e =>
      change y=step b s at e
      subst y
      cases b <;> cases s <;> simp [Goal.bill,Goal.fee,t,W,front,step] at *
  · constructor
    intro x
    constructor
    rintro y ⟨h,e,n⟩
    have u : x≠0 := h rfl
    change y=step false x at e
    subst y
    simp [Goal.gain,front,step,u] at n

-- P i means a latent outstanding activity is possible on a stop request
-- at generation i. No activity is needed to simulate every coarse trace.
abbrev State := Nat × Bool
def live (s : State) := s.2=true
def dark (s : State) := s.1=0 ∧ ¬live s
def fine (P : Nat → Prop) : System State where
  g := ⟨fun s => s=(1,false),fun _ => True,dark,fun _ _ => True,
      Prod.fst,fun _ _ => 0,fun _ _ => 1⟩
  e b s t := t.1=step b s.1 ∧
    (t.2=s.2 ∨ (b=true ∧ 0<s.1 ∧ P (s.1-1) ∧ t.2=true))

variable (P : Nat → Prop)
theorem projects {b s t} (e : (fine P).e b s t) : front.e b s.1 t.1 := e.1
theorem realizes {b s t} (e : front.e b s t) (h : Bool) : (fine P).e b (s,h) (t,h) :=
  ⟨e,.inl rfl⟩

-- Same observed histories at every finite or infinite time. Input b
-- may itself be a function of time. No record is required to be causal here
-- beyond the displayed transitions.
def trace {S : Type} (x : System S) (b : Nat → Bool) (f : Nat → S) :=
    x.g.initial (f 0) ∧ ∀ i,x.e (b i) (f i) (f (i+1))
theorem sameTraces (b : Nat → Bool) (f : Nat → Nat) :
    trace front b f ↔ ∃ x, trace (fine P) b x ∧ ∀ i,(x i).1=f i := by
  constructor
  · rintro ⟨a,t⟩
    exact ⟨fun i => (f i,false),⟨Prod.ext a rfl,fun i => realizes P (t i) false⟩,fun _ => rfl⟩
  · rintro ⟨x,⟨a,t⟩,v⟩
    constructor
    · rw [←v 0]
      exact congrArg Prod.fst (show x 0=(1,false) from a)
    intro i
    rw [←v i,←v (i+1)]
    exact projects P (t i)

theorem coverage (no : ∀ i,¬P i) : Covers (fine P) front Prod.fst := by
  refine ⟨⟨_,rfl⟩,fun _ e => congrArg Prod.fst e,
    fun _ _ _ => ⟨(_, _),rfl,.inl rfl⟩,
    fun _ _ _ _ => trivial,?_,fun _ _ => rfl,fun _ _ _ _ => projects P,
    fun _ _ _ _ _ _ => trivial,fun _ _ _ _ _ => Nat.le_refl _,fun _ _ _ _ _ =>
      ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  intro b s v
  have silent (x : Node State) (h : (fine P).g.reachable (fine P).e x) : x.2.2=false := by
    induction h with
    | start q => exact congrArg Prod.snd (show _=(1,false) from q.2)
    | more _ z ih =>
      cases z with
      | call => exact ih
      | act a =>
        cases a.2 with
        | inl e => exact e.trans ih
        | inr e => exact False.elim (no _ e.2.2.1)
  have h : s.2=false := silent _ v
  exact ⟨fun u => u.1,fun z => ⟨z,fun j => Bool.noConfusion (h.symm.trans j)⟩⟩

theorem reaches (i : Nat) : Reach (fine P).g.initial ((fine P).e false) (i+1,false) := by
  induction i with
  | zero => exact .start rfl
  | succ i h => exact .more h ⟨rfl,.inl rfl⟩

theorem arbitrarilyLate (i : Nat) (h : P i) (D H : Nat) :
    ¬(fine P).g.Holds (fine P).e D H := by
  let f : Nat → State := fun i' => if i'=0 then (i+1,false) else (0,true)
  have e (n) : (fine P).e true (f n) (f (n+1)) := by
    cases n
    · exact ⟨rfl,.inr ⟨rfl,Nat.zero_lt_succ _,h,rfl⟩⟩
    · exact ⟨rfl,.inl rfl⟩
  intro w
  obtain ⟨j,_,k⟩ := (fine P).g.stop _ D H w f (reaches P i) e
  have z : dark (0,true) := k (j+1) (Nat.le_succ j)
  exact z.2 rfl

theorem exact : (fine P).g.Holds (fine P).e 1 0 ↔ ∀ i,¬P i :=
  ⟨fun u i a => arbitrarilyLate P i a 1 0 u,fun h => (coverage P h).transfer frontPass⟩
theorem hidden (i) (h : P i) :
    ¬∃ read : Nat → Prop,∀ s : State,
      (fine P).g.reachable (fine P).e (true,s) → read s.1=dark s := by
  rintro ⟨read,k⟩
  have pre : (fine P).g.reachable (fine P).e (true,(i+1,false)) :=
    .more (((fine P).g.normal _ _).mpr (reaches P i)) .call
  have yes := k (0,false) (.more pre (.act ⟨rfl,.inl rfl⟩))
  have no := k (0,true) (.more pre (.act ⟨rfl,.inr ⟨rfl,Nat.zero_lt_succ _,h,rfl⟩⟩))
  have off : dark (0,false) := ⟨rfl,fun u => Bool.noConfusion u⟩
  exact (show dark (0,true) from (yes.symm.trans no) ▸ off).2 rfl
end Residual
