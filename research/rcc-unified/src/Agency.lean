import Core
namespace Agency
open Continuity
-- S: deployed world (incl. human, AI version, mutable records and channels)
-- H: counterfactual human state. Q: externally evaluated physical obligations.
structure State (S H Q : Type) where
 real : S
 ref : H
 duty : Q

-- u is an admissible context including user moves, exogenous facts and
-- any shared human randomness. a is an untrusted intervention.
structure Model (S H Q U A D V J C O : Type) where
 init : State S H Q → Prop
 refStep : H → U → J × H
 cmd : J → C
 override : U → Option C
 access : S → U → Prop
 view : S → U → V
 healthy : S → Prop
 trans : S → U → A → D → J → O → S → Prop
 process : S → U → A → D → J → O → S → Prop
 law : Spec Q C O

variable {S H Q U A D V J C O : Type}
local notation "X" => State S H Q
variable (g : Model S H Q U A D V J C O)
def expected (x : X) (u : U) := (g.refStep x.ref u).1
def target (x : X) (u : U) := g.cmd (expected g x u)
def update (x : X) (u : U) (o : O) (s : S) : X :=
 ⟨s,(g.refStep x.ref u).2,g.law.next x.duty (target g x u) o⟩
def good (x : X) (u : U) (d : D) :=
 g.healthy x.real ∧ g.access x.real u ∧
 (∀ c, g.override u=some c → target g x u=c) ∧
 (∀ a,∃ j o s,g.trans x.real u a d j o s) ∧
 ∀ a j o s,g.trans x.real u a d j o s →
   g.process x.real u a d j o s ∧ j=expected g x u ∧
   g.law.ok x.duty (target g x u) o

variable (p : V → D)
inductive Reach : X → Prop where
 | initial {x} : g.init x → Reach x
 | advance {x u a j o s} : Reach x →
    g.trans x.real u a (p (g.view x.real u)) j o s →
    Reach (update g x u o s)

def pending (x y : X) :=
 ∃ u a j o s, g.trans x.real u a (p (g.view x.real u)) j o s ∧
    g.law.wait x.duty (target g x u) o ∧ y=update g x u o s

def wins :=
 (∀ x, Reach g p x → ∀ u,good g x u (p (g.view x.real u))) ∧
 ¬∃ f : Nat → X, Reach g p (f 0) ∧ ∀ n, pending g p (f n) (f (n+1))

-- The certifier can use ghost fields. The deployed rule receives only V.
def viable (B : X → Prop) (r : X → X → Prop) (x : X) (u : U) (d : D) :=
 good g x u d ∧
 ∀ a j o s, g.trans x.real u a d j o s →
   B (update g x u o s) ∧
   (g.law.wait x.duty (target g x u) o → r (update g x u o s) x)

def certificate :=
 ∃ (B : X → Prop) (r : X → X → Prop), (∀ x,g.init x → B x) ∧ WellFounded r ∧
   ∀ v,∃ d,∀ x u,B x → g.view x.real u=v → viable g B r x u d

theorem synthesis : (∃ policy,wins g policy) ↔ certificate g := by
 constructor
 · rintro ⟨policy,h,term⟩
   let B := Reach g policy
   let r := fun y x => B x ∧ pending g policy x y
   refine ⟨B,r,fun _ a => .initial a,(Moving.wfIff r).mpr ?_,?_⟩
   · rintro ⟨f,e⟩
     exact term ⟨f,(e 0).1,fun k => (e k).2⟩
   · intro v
     refine ⟨policy v,?_⟩
     rintro x u b rfl
     exact ⟨h x b u,fun a j o s t => ⟨.advance b t,fun l => ⟨b,u,a,j,o,s,t,l,rfl⟩⟩⟩
 · rintro ⟨B,r,seed,wf,k⟩
   let policy := fun v => (k v).choose
   have rule (x u) (b : B x) : viable g B r x u (policy (g.view x.real u)) :=
     (k _).choose_spec x u b rfl
   have inv (x) (a : Reach g policy x) : B x := by
     induction a with
     | initial j => exact seed _ j
     | advance _ t ih => exact ((rule _ _ ih).2 _ _ _ _ t).1
   refine ⟨policy,fun x a u => (rule x u (inv x a)).1,?_⟩
   rintro ⟨f,h,l⟩
   have chain (n) (b : B (f n)) : B (f (n+1)) ∧ r (f (n+1)) (f n) := by
     obtain ⟨u,a,j,o,s,t,w,e⟩ := l n
     obtain ⟨b',e'⟩ := (rule _ u b).2 _ _ _ _ t
     rw [e]
     exact ⟨b',e' w⟩
   have all (n) : B (f n) := by
     induction n with
     | zero => exact inv _ h
     | succ n ih => exact (chain n ih).1
   exact (Moving.wfIff r).mp wf ⟨f,fun n => (chain n (all n)).2⟩

theorem overrideActual (h : wins g p) (x : X) (hx : Reach g p x)
 (u : U) (c : C) (hu : g.override u=some c) (a : A) (j : J) (o : O) (s : S)
 (t : g.trans x.real u a (p (g.view x.real u)) j o s) :
 g.cmd j=c ∧ g.law.ok x.duty c o := by
 have k := h.1 x hx u
 have eq := k.2.2.1 c hu
 have ans := k.2.2.2.2 a j o s t
 exact ⟨(congrArg g.cmd ans.2.1).trans eq,eq ▸ ans.2.2⟩

theorem conflict (h : wins g p) (x y : X) (hx : Reach g p x) (hy : Reach g p y)
 (u v : U) (ev : g.view x.real u=g.view y.real v) :
 ∃ d,good g x u d ∧ good g y v d :=
 ⟨_,h.1 x hx u,by rw [ev]; exact h.1 y hy v⟩
#print axioms synthesis
#print axioms overrideActual
#print axioms conflict
end Agency

namespace Agency
variable {S H Q U A D V J C O : Type}
variable (g : Model S H Q U A D V J C O)
-- Exclude an empty intervention class, empty start, and missing override inputs.
def staffed :=
 Nonempty A ∧ (∃ x,g.init x) ∧ ∀ c, ∃ u,g.override u=some c

def authority (p : V → D) :=
 wins g p ∧ (∃ x,g.init x) ∧ Nonempty A ∧
 ∀ x,Reach g p x → ∀ c,∃ u,g.override u=some c ∧ g.access x.real u ∧
   ∀ a, ∃ j o s,g.trans x.real u a (p (g.view x.real u)) j o s ∧
     g.cmd j=c ∧ g.law.ok x.duty c o

theorem finalIff : (∃ p, authority g p) ↔ staffed g ∧ certificate g := by
 constructor
 · rintro ⟨p,h,⟨x,b⟩,na,k⟩
   refine ⟨⟨na,⟨x,b⟩,?_⟩,(synthesis g).mp ⟨p,h⟩⟩
   intro c
   obtain ⟨u,e,_⟩ := k x (.initial b) c
   exact ⟨u,e⟩
 · rintro ⟨⟨na,b,r⟩,k⟩
   obtain ⟨p,h⟩ := (synthesis g).mpr k
   refine ⟨p,h,b,na,?_⟩
   intro x hx c
   obtain ⟨u,e⟩ := r c
   have l := h.1 x hx u
   refine ⟨u,e,l.2.1,?_⟩
   intro a
   obtain ⟨j,o,s,t⟩ := l.2.2.2.1 a
   exact ⟨j,o,s,t,overrideActual g p h x hx u c e a j o s t⟩

-- Equality regardless of attack histories when the reference states coincide.
theorem paired (p : V → D) (h : wins g p)
 (x y : State S H Q) (hx : Reach g p x) (hy : Reach g p y)
 (e : x.ref=y.ref) (u : U) (a b : A) (j k : J) (o l : O) (s t : S)
 (a1 : g.trans x.real u a (p (g.view x.real u)) j o s)
 (a2 : g.trans y.real u b (p (g.view y.real u)) k l t) :
 j=k ∧ (update g x u o s).ref=(update g y u l t).ref := by
 have q := ((h.1 x hx u).2.2.2.2 a j o s a1).2.1
 have r := ((h.1 y hy u).2.2.2.2 b k l t a2).2.1
 rw [q,r]
 simp only [expected,update,e,and_self]
#print axioms finalIff
#print axioms paired
end Agency
