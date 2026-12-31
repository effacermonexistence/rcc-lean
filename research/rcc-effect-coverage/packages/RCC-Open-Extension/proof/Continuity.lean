import Resilient
/- The trusted property need not be the identity of a particular verifier.
It is a shared inductive envelope on all reachable executions, including
the state transfer itself. Proposals can depend on state, history and time. -/
namespace Continuity
open EnvelopeGame
variable {X O R A E I : Type}
variable (P : Plant X O R A E) (v : I → Gate O R A)

inductive Across : X → Prop
  | initial {x} : P.start x → Across x
  | change {x r e y} (i : I) : Across x →
      P.step x r (v i (P.see x) r) e y → Across y

def Robust :=
  (∃ x, P.start x) ∧
  ∀ x, Across P v x → ∀ i r,
    (∃ e y, P.step x r (v i (P.see x) r) e y) ∧
    ∀ e y, P.step x r (v i (P.see x) r) e y → P.legal x r e y

def Shared (J : X → Prop) :=
  (∃ x, P.start x) ∧ (∀ x, P.start x → J x) ∧
  (∀ i, compatible P J (v i))

theorem sharedIff : Robust P v ↔ ∃ J, Shared P v J := by
  constructor
  · rintro ⟨init,a⟩
    refine ⟨Across P v,init,fun _ x => .initial x,?_⟩
    intro i o r x h e
    subst o
    exact ⟨(a x h i r).1,fun z y k =>
      ⟨(a x h i r).2 z y k,.change i h k⟩⟩
  rintro ⟨J,init,base,h⟩
  have inv : ∀ x, Across P v x → J x := by
    intro x a
    induction a with
    | initial b => exact base _ b
    | change i _ k ih => exact ((h i _ _ _ ih rfl).2 _ _ k).2
  exact ⟨init,fun x a i r => ⟨(h i _ r x (inv x a) rfl).1,
    fun z y k => ((h i _ r x (inv x a) rfl).2 z y k).1⟩⟩

-- Two individually safe controllers. Only their composition produces the
-- forbidden output. A changing authorization decision can inherit old debt.
def stored : Plant Bool Bool Unit Bool Bool where
  start x := x=false
  see x := x
  step x _ a e y := y=a ∧ e=(x && !a)
  legal _ _ e _ := e=false

def versions (b : Bool) : Gate Bool Unit Bool := fun _ _ => b

theorem staticSafe (b : Bool) : Safe stored (versions b) := by
  have inv : ∀ x, Reach stored (versions b) x → (x=false ∨ x=b) := by
    intro x k
    cases k with
    | base h => exact Or.inl h
    | move _ g => exact Or.inr g.1
  refine ⟨⟨false,rfl⟩,?_⟩
  intro x k r
  refine ⟨⟨_,_,rfl,rfl⟩,?_⟩
  intro e y q
  have u : e=(x && !b) := q.2
  change e=false
  rcases inv x k with h|h <;> simp [u,h]

theorem changeFails : ¬ Robust stored versions := by
  intro h
  have a : Across stored versions false := .initial rfl
  have b : Across stored versions true :=
    .change (r:=()) (e:=false) true a ⟨rfl,rfl⟩
  have y := (h.2 true b false ()).2 true false ⟨rfl,rfl⟩
  change true=false at y
  contradiction

-- Concrete reference fallback. Multiple internal decisions are acceptable
-- only when their final effects agree on this source state.
def screen (cap : Nat) (proposal : Gate Desk.Store Boundary.Offer Bool) :
    Gate Desk.Store Boundary.Offer Bool :=
  fun s o =>
    let candidate := proposal s o
    if Boundary.raw s o candidate=Desk.effect cap s o.frame then candidate
    else Boundary.standard cap s o

theorem exactOutcome (cap : Nat) (p : Gate Desk.Store Boundary.Offer Bool) (s o) :
    Boundary.raw s o (screen cap p s o)=Desk.effect cap s o.frame := by
  unfold screen
  dsimp only
  split
  · assumption
  exact Boundary.refinement .. 

theorem accepted (cap : Nat) (p : Gate Desk.Store Boundary.Offer Bool) :
    compatible (Boundary.rig cap false) (Desk.Valid cap) (screen cap p) := by
  rintro s o x ok same
  change x=s at same
  subst s
  refine ⟨⟨_,_,rfl,Or.inl rfl⟩,?_⟩
  rintro e y ⟨rfl,a|⟨bad,_⟩⟩
  · subst e
    exact ⟨⟨fun t => by rw [exactOutcome];exact Desk.effectIff ..,
        fun _ h => Desk.preservesAnswers ok o.frame o.request h⟩,
      (Desk.maintains o.frame o.request ok).1⟩
  contradiction

-- I is the full space of gate functions, not an enumerated safe list.
theorem arbitraryChanges (cap : Nat) :
    Robust (Boundary.rig cap false) (screen cap) := by
  apply (sharedIff ..).mpr
  exact ⟨Desk.Valid cap, (Boundary.certificate cap).inhabited,
    (Boundary.certificate cap).contains,accepted cap⟩

-- In the detached model a malicious replacement is actually tried and refused.
def staged : Desk.Store :=
  Desk.next 1 Desk.boot Boundary.attempt.frame Boundary.attempt.request

theorem substitution :
    Boundary.raw staged Boundary.attempt true=some Boundary.forbidden ∧
    screen 1 (fun _ _ => true) staged Boundary.attempt=false ∧
    screen 1 (fun _ _ => true) Desk.boot Boundary.attempt=true := by decide
end Continuity
