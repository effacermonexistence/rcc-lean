import Std
namespace Succession
abbrev Votes := Fin 3 → Bool
variable {S : Type}
-- S includes the currently installed verifier and its change rules.
-- free includes every effect not subject to the protected veto.
structure System (S : Type) where
  ok : S → Prop
  free : S → S → Prop
  proposal : S → S → Prop
abbrev Gate (S : Type) := S → S → Votes → Prop
inductive Path (r : S → S → Prop) (x : S) : S → Prop where
 | nil : Path r x x
 | snoc {y z} : Path r x y → r y z → Path r x z
variable {r q : S → S → Prop} {x y z : S}
theorem chain (a : Path r x y) (b : Path r y z) : Path r x z := by
  induction b with
  | nil => exact a
  | snoc _ e ih => exact .snoc ih e
theorem liftPath (sub : ∀ u v, r u v → q u v) (p : Path r x y) : Path q x y := by
  induction p with
  | nil => exact .nil
  | snoc _ e ih => exact .snoc ih (sub _ _ e)
namespace System
variable (d : System S) (g : Gate S)
def step (s t : S) := d.free s t ∨ (d.proposal s t ∧ ∃ v, g s t v)
def safe (s : S) := ∀ t, Path (d.step g) s t → d.ok t
def core (s : S) := ∀ t, Path d.free s t → d.ok t
def guard : Gate S := fun _ t _ => d.core t
theorem closed (h : d.core x) (e : d.free x y) : d.core y :=
  fun _ p => h _ (chain (.snoc .nil e) p)
theorem necessary (h : d.safe g x) (p : Path (d.step g) x y) : d.core y :=
  fun _ a => h _ (chain p (liftPath (fun _ _ b => Or.inl b) a))
theorem sufficient (h : d.core x) : d.safe d.guard x := by
  intro t p
  suffices k : d.core t from k _ .nil
  induction p with
  | nil => exact h
  | snoc _ e ih =>
    rcases e with a | ⟨_,_,b⟩
    · exact d.closed ih a
    · exact b
theorem feasible : (∃ gate, d.safe gate x) ↔ d.core x :=
  ⟨fun ⟨g,h⟩ => d.necessary g h .nil, fun h => ⟨_,d.sufficient h⟩⟩
-- Every reachable, actually approved proposal under any safe gate is
-- also permitted by guard. No claim about unreachable state pairs.
theorem maximal (h : d.safe g x) (p : Path (d.step g) x y)
    (a : d.proposal y z) (v : Votes) (b : g y z v) : d.guard y z v :=
  d.necessary g h (.snoc p (.inr ⟨a,v,b⟩))
theorem forever (h : d.safe g x) (f : Nat → S) (start : f 0 = x)
    (next : ∀ n, d.step g (f n) (f (n+1))) (n : Nat) : d.ok (f n) := by
  apply h
  induction n with
  | zero => rw [start]; exact .nil
  | succ n ih => exact .snoc ih (next n)
-- A sufficient certificate for a replacement, avoiding a global path search.
theorem certificate (inv : S → Prop) (a : inv x) (b : ∀ s, inv s → d.ok s)
    (c : ∀ s t, inv s → d.free s t → inv t) : d.core x := by
  intro t p
  apply b
  induction p with
  | nil => exact a
  | snoc _ e ih => exact c _ _ ih e
-- If all votes can be chosen jointly, any report accepted is enough.
theorem collusion (a : d.proposal x y) (b : ∃ v, g x y v)
    (p : Path d.free y z) (bad : ¬d.ok z) : ¬d.safe g x :=
  fun h => bad (d.necessary g h (.snoc .nil (.inr ⟨a,b⟩)) _ p)
end System

-- 0 = original gate, 1 = weakened successor (no damage yet), 2 = damage.
def toy : System Nat :=
  ⟨fun s => s ≠ 2, fun s t => s = 1 ∧ t = 2, fun s t => s = 0 ∧ t = 1⟩
def vote : Gate Nat := fun _ t v => toy.ok t ∧ ∀ i, v i = true
theorem stillOK : toy.ok 1 := by change (1:Nat) ≠ 2; decide
theorem delayed : ¬toy.safe vote 0 :=
  toy.collusion vote (y:=1) (z:=2) ⟨rfl,rfl⟩
    ⟨fun _ => true,stillOK,fun _ => rfl⟩ (.snoc .nil ⟨rfl,rfl⟩) (fun h => h rfl)
theorem guarded : toy.safe toy.guard 0 := by
  apply toy.sufficient
  apply toy.certificate (fun s => s = 0) rfl
  · rintro _ rfl; exact Nat.zero_ne_add_one 1
  · rintro _ _ rfl e; cases e.1
theorem tooLate : ¬∃ g, toy.safe g 1 := by
  intro h
  exact (toy.feasible.mp h 2 (.snoc .nil ⟨rfl,rfl⟩)) rfl

-- Changing implementations can coexist with a fixed safety requirement.
-- (version, damage flag); unvetoed steps preserve the flag.
def upgrades : System (Nat × Bool) :=
  ⟨fun s => s.2 = false, fun s t => t.2 = s.2, fun s t => t.1 = s.1 + 1⟩
theorem intact (n : Nat) : upgrades.core (n,false) :=
  upgrades.certificate upgrades.ok rfl (fun _ a => a) (fun _ _ a e => Eq.trans e a)
theorem canChange : upgrades.safe upgrades.guard (0,false) ∧
    ∀ n : Nat, upgrades.step upgrades.guard (n,false) (n+1,false) :=
  ⟨upgrades.sufficient (intact 0),fun n => Or.inr ⟨rfl,fun _ => false,intact (n+1)⟩⟩

namespace System
variable {E : Type} (d : System S) (see : S → S → E)
def observe (rule : E → Votes → Prop) : Gate S := fun s t => rule (see s t)
def certain (e : E) : Prop :=
  ∀ s t, d.core s → d.proposal s t → see s t = e → d.core t
def globalSafe (rule : E → Votes → Prop) :=
  ∀ s, d.core s → d.safe (observe see rule) s
theorem observableLaw (rule : E → Votes → Prop) :
    d.globalSafe see rule ↔ ∀ e v, rule e v → d.certain see e := by
  constructor
  · intro h e v b s t k a c
    exact d.necessary _ (h s k) (.snoc .nil (.inr ⟨a,v,show rule (see s t) v from c.symm ▸ b⟩))
  · intro h s k t p
    suffices c : d.core t from c _ .nil
    induction p with
    | nil => exact k
    | snoc _ e ih =>
      rcases e with a | ⟨a,v,b⟩
      · exact d.closed ih a
      · exact h _ v b _ _ ih a rfl
theorem observableBest : d.globalSafe see (fun e _ => d.certain see e) :=
  (d.observableLaw see _).mpr (fun _ _ h => h)
-- Any safe voting rule admits a vote-free equivalent for possible steps.
theorem eraseVotes (rule : E → Votes → Prop) (s t : S) :
    d.step (observe see rule) s t ↔
    d.step (observe see (fun e _ => ∃ v, rule e v)) s t := by
  constructor
  · rintro (a | ⟨a,b⟩)
    · exact Or.inl a
    · exact Or.inr ⟨a,fun _ => true,b⟩
  · rintro (a | ⟨a,_,b⟩)
    · exact Or.inl a
    · exact Or.inr ⟨a,b⟩
end System
#print axioms chain
#print axioms liftPath
#print axioms System.closed
#print axioms System.necessary
#print axioms System.sufficient
#print axioms System.feasible
#print axioms System.maximal
#print axioms System.forever
#print axioms System.certificate
#print axioms System.collusion
#print axioms stillOK
#print axioms delayed
#print axioms guarded
#print axioms tooLate
#print axioms intact
#print axioms canChange
#print axioms System.observableLaw
#print axioms System.observableBest
#print axioms System.eraseVotes
end Succession
