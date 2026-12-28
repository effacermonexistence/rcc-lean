import FourOnly

/-!
Scope stress test. This file explicitly changes the quantifier order
over questions and observations. It is NOT a counterexample to fixedFour.

One sensor is selected from a fixed menu of nine before reading the current
world. Each hides both an internal and an external distinction. Selection
uses only evaluations of the given predicate on hypothetical inputs and
the public clock. No sensor is given the actual answer or a reference label.
-/
namespace RCC.FourCheck.Menu
open RCC.Audit

inductive Fold where
  | ab | ac | bc

def left : Fold → Fin 3
  | .ab => 0
  | .ac => 0
  | .bc => 1

def right : Fold → Fin 3
  | .ab => 1
  | .ac => 2
  | .bc => 2

def merge (k : Fold) (x : Fin 3) : Fin 3 :=
  if x = right k then left k else x

def choosePair (f : Fin 3 → Bool) : Fold :=
  if f 0 = f 1 then .ab else if f 0 = f 2 then .ac else .bc

theorem twoAgree (f : Fin 3 → Bool) :
    f (left (choosePair f)) = f (right (choosePair f)) := by
  unfold choosePair
  split
  · rename_i h
    exact h
  · rename_i h01
    split
    · rename_i h02
      exact h02
    · rename_i h02
      change f 1 = f 2
      cases e : f 0 <;> cases a : f 1 <;> cases b : f 2 <;> simp_all

theorem preserve (f : Fin 3 → Bool) (x : Fin 3) :
    f (merge (choosePair f) x) = f x := by
  unfold merge
  split
  · rename_i h
    exact (twoAgree f).trans (congrArg f h.symm)
  · rfl

theorem hiddenPair (k : Fold) :
    left k ≠ right k ∧ merge k (left k) = merge k (right k) := by
  cases k <;> unfold merge <;> decide

/-- Unbounded clock, three possible internal and four external values.
At any given time there are 12 possible pairs of hidden coordinates. -/
structure World where
  clock : Nat
  inside : Fin 3
  outside : Option (Fin 3)

abbrev Q := World → Bool
abbrev Setting := Fold × Fold

/-- None of the sensors depends on the question. For the three states
with outside=none it merges two internal values. For inside=0 and a
present external value it merges two external values. -/
def sensor (setting : Setting) (w : World) : World :=
  match w.outside with
  | none => ⟨w.clock,merge setting.1 w.inside,none⟩
  | some j => if w.inside = 0 then ⟨w.clock,0,some (merge setting.2 j)⟩ else w

def route (q : Q) (clock : Nat) : Setting :=
  (choosePair (fun i => q ⟨clock,i,none⟩),
   choosePair (fun j => q ⟨clock,0,some j⟩))

def observe (q : Q) (w : World) : World := sensor (route q w.clock) w
def policy : Local Q World := fun q repr => some (q repr)

/-- Even at a prescribed time, and with the other feature unchanged,
each coordinate has two indistinguishable values. -/
theorem opacityAtEveryTime (q : Q) (t : Nat) :
    (∃ a b : World, a.clock = t ∧ b.clock = t ∧ a.outside = b.outside ∧
      observe q a = observe q b ∧ a.inside ≠ b.inside) ∧
    (∃ a b : World, a.clock = t ∧ b.clock = t ∧ a.inside = b.inside ∧
      observe q a = observe q b ∧ a.outside ≠ b.outside) := by
  let u := (route q t).1
  let v := (route q t).2
  constructor
  · refine ⟨⟨t,left u,none⟩,⟨t,right u,none⟩,rfl,rfl,rfl,?_,(hiddenPair u).1⟩
    exact congrArg (fun i => World.mk t i none) (hiddenPair u).2
  · refine ⟨⟨t,0,some (left v)⟩,⟨t,0,some (right v)⟩,rfl,rfl,rfl,?_,?_⟩
    · exact congrArg (fun i => World.mk t 0 (some i)) (hiddenPair v).2
    · exact fun e => (hiddenPair v).1 (Option.some.inj e)

theorem fourForEveryQuestion (q : Q) :
    Four (observe q) World.inside World.outside policy := by
  obtain ⟨⟨a,b,_,_,_,same,ne⟩,⟨c,d,_,_,_,eq,diff⟩⟩ := opacityAtEveryTime q 0
  have h : Hidden (observe q) World.inside := ⟨a,b,same,ne⟩
  exact ⟨h,⟨c,d,eq,diff⟩,hidden_noDecoder _ _ h,fun _ _ e => by contradiction⟩

theorem rightForEveryQuestion (q : Q) (w : World) :
    policy q (observe q w) = some (q w) := by
  cases w with
  | mk t x o =>
    cases o with
    | none =>
      exact congrArg some (preserve (fun i => q ⟨t,i,none⟩) x)
    | some j =>
      by_cases h : x = 0
      · subst x
        exact congrArg some (preserve (fun i => q ⟨t,0,some i⟩) j)
      · simp [policy,observe,sensor,h]

/-- Same task universe and same decision rule; distinct order of access.
No fixed selected sensor answers every question. Selecting first can. -/
theorem orderSeparation :
    (∀ q, Four (observe q) World.inside World.outside policy) ∧
    (∀ q w, policy q (observe q w) = some (q w)) ∧
    (∀ q, ¬ ∃ p : Local Q World, Four (observe q) World.inside World.outside p ∧
                    Perfect (observe q) (fun (r : Q) w => r w) p) :=
  ⟨fourForEveryQuestion, rightForEveryQuestion,
    fun q => noPerfectPolicy (observe q) World.inside World.outside⟩

/-- This example does not share a global information blind spot.
All potential observations taken together discriminate all worlds. -/
theorem pooledViewSeparates (a b : World) (eq : ∀ q, observe q a = observe q b) : a = b := by
  classical
  let q : Q := fun w => if w = a then true else false
  have e : q a = q b := Option.some.inj
    ((rightForEveryQuestion q a).symm.trans
      ((congrArg (policy q) (eq q)).trans (rightForEveryQuestion q b)))
  by_cases h : b = a
  · exact h.symm
  · simp [q,h] at e

/-- If the task menu itself includes reporting the whole state, changing
sensors cannot help when even the identity question has no decoder. -/
theorem reportStateBarrier {S V : Type} (obs : (S → S) → S → V)
    (opaqueAtId : NoDecoder (obs id)) :
    ¬ ∃ f : (S → S) → V → S, ∀ q s, f q (obs q s) = q s := by
  rintro ⟨f,ok⟩
  exact opaqueAtId ⟨f id,ok id⟩

end RCC.FourCheck.Menu
#print axioms RCC.FourCheck.Menu.twoAgree
#print axioms RCC.FourCheck.Menu.preserve
#print axioms RCC.FourCheck.Menu.hiddenPair
#print axioms RCC.FourCheck.Menu.opacityAtEveryTime
#print axioms RCC.FourCheck.Menu.fourForEveryQuestion
#print axioms RCC.FourCheck.Menu.rightForEveryQuestion
#print axioms RCC.FourCheck.Menu.orderSeparation
#print axioms RCC.FourCheck.Menu.pooledViewSeparates
#print axioms RCC.FourCheck.Menu.reportStateBarrier
