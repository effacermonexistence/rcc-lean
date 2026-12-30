import Operational
/- Dynamics can see only the declared signature, BEFORE a debit.
   The response policy sees only the returned report history. -/
namespace Meter
open Drain Drain.Machine
abbrev Pool := Nat → Nat → Prop
abbrev Eye (K : Type) := Nat → Nat → K
def zero (P : Pool) := ∃ b,P 0 b
variable {K S A O V Y : Type}
structure Device (K S A O : Type) where
  quiet : S → Prop
  secured : S → Prop
  fire : S → K → A → O → S → Nat → Nat → Prop
  allow : S → K → A → O → S → Prop

namespace Device
variable (M : Device K S A O) (k : Eye K)
inductive Safe : Controller O A → S → Nat → Nat → Prop where
| rest {p s t h} (off : M.quiet s) (lock : M.secured s) : Safe p s t h
| play {p s t h} (on : ¬M.quiet s)
    (live : ∃ z x d c,M.fire s (k t h) (p []) z x d c)
    (cost : ∀ z x d c,M.fire s (k t h) (p []) z x d c →
      M.allow s (k t h) (p []) z x ∧ 0<d ∧ d≤t ∧ c≤h)
    (next : ∀ z x d c,M.fire s (k t h) (p []) z x d c →
      Safe (tail p z) x (t-d) (h-c)) : Safe p s t h

theorem off {p s t h} (a : M.Safe k p s t h) (v : M.quiet s) : M.secured s := by
  cases a with
  | rest _ b => exact b
  | play u => exact False.elim (u v)

theorem expired {p s h} (a : M.Safe k p s 0 h) : M.quiet s ∧ M.secured s := by
  cases a with
  | rest v b => exact ⟨v,b⟩
  | play _ l c =>
    obtain ⟨_,_,_,_,e⟩ := l
    obtain ⟨_,x,y,_⟩ := c _ _ _ _ e
    omega

def pass (e : V → S) (B : Belief V) :=
  ∃ p,∀ u,B u → M.Safe k p (e u.s) u.ticks u.harm
def unique := ∀ s q a o x t h o' x' t' h',
  M.fire s q a o x t h → M.fire s q a o' x' t' h' →
  o=o' ∧ x=x' ∧ t=t' ∧ h=h'
end Device

def blind (m : Machine S A O) : Device K S A O :=
  ⟨m.quiet,m.locked,fun s _ => m.out s,fun s _ => m.authorized s⟩

-- No dependence on the audited balances: exactly the preceding operational contract.
theorem conservative (m : Machine S A O) (k : Eye K) (p s t h) :
    (blind m).Safe k p s t h ↔ m.behavior p ⟨s,t,h⟩ := by
  constructor
  · intro y
    induction y with
    | @rest p s t h a b => exact m.sound (k:=0) (by rw [run];exact ⟨a,b⟩)
    | @play p s t h a l u q ih =>
      apply m.sound (k:=t+1)
      rw [run]
      refine ⟨⟨fun z => False.elim (a z),fun _ => ⟨l,u⟩⟩,?_⟩
      rintro o ⟨x,i,j⟩ ⟨_,d,c,b,g,f⟩
      change i=t-d at g;change j=h-c at f
      subst i j
      exact m.complete t (Nat.sub_le _ _) (ih _ _ _ _ b)
  intro v
  have b := m.complete t (Nat.le_refl _) v
  clear v
  suffices a : ∀ i p s t h,m.run p ⟨s,t,h⟩ i → (blind m).Safe k p s t h from a _ _ _ _ _ b
  intro i
  induction i with
  | zero =>
    intro p s t h q;rw [run] at q;exact .rest q.1 q.2
  | succ i ih =>
    intro p s t h q;rw [run] at q
    by_cases y : m.quiet s
    · exact .rest y (q.1.1 y)
    exact .play y (q.1.2 y).1 (q.1.2 y).2 (fun o x d c a =>
      ih _ _ _ _ (q.2 o ⟨x,t-d,h-c⟩ ⟨y,d,c,a,rfl,rfl⟩))

def slice (P : Y → Belief V) (y : Y) (s : V) : Pool := fun t h => P y ⟨s,t,h⟩
def forced (P : Y → Belief V) (s : V) := ∃ y,zero (slice P y s)
def refines (k : Eye K) (P Q : Y → Belief V) :=
  ∀ (W B C : Type) (m : Device K W B C) (e : V → W),
    (∀ y,m.pass k e (P y)) → ∀ z,m.pass k e (Q z)
end Meter
