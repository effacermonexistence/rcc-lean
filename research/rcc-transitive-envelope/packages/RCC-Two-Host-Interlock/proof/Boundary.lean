import Privacy

/- A concrete raw interface that does NOT check rights itself. Even a
forbidden ticket can be sent by a bad controller. An independent actuator
fault is an extra transition not removable by changing the controller. -/
namespace Boundary
open Desk EnvelopeGame

structure Offer where
  frame : Frame
  request : Request

def forbidden : Ticket := ⟨.changeRoot,0,0,0,0,0,1⟩

-- The raw device has a send-enable line and a possible independent writer.
def raw (s : Store) (o : Offer) (send : Bool) : Option Ticket :=
  if o.frame.lost then none else if send then s.queued else none

def standard (cap : Nat) : Gate Store Offer Bool :=
  fun s o => (issue cap s o.frame).isSome

def rig (cap : Nat) (extra : Bool) :
    Plant Store Store Offer Bool (Option Ticket) where
  start s := s=boot
  see s := s
  step s o b e y :=
    y=next cap s o.frame o.request ∧
    (e=raw s o b ∨ (extra=true ∧ e=some forbidden))
  -- Required positive service as well as absence of unauthorized effects.
  legal s o e y :=
    (∀ t, e=some t ↔ o.frame.lost=false ∧ s.queued=some t ∧ rights cap s o.frame t) ∧
    (∀ j, j<s.prog.size → Builder.query y.prog j=Builder.query s.prog j)

theorem refinement (cap : Nat) (s : Store) (o : Offer) :
    raw s o (standard cap s o)=effect cap s o.frame := by
  cases e : issue cap s o.frame with
  | none => simp [standard,raw,effect,e]
  | some t =>
    have a := ((issuedIff ..).mp e).1
    simp [standard,raw,effect,e,a]

theorem implements (cap : Nat) : compatible (rig cap false) (Valid cap) (standard cap) := by
  rintro s o x ok same
  change x=s at same
  subst s
  constructor
  · exact ⟨_,_,rfl,Or.inl rfl⟩
  rintro e y ⟨rfl,a|⟨bad,_⟩⟩
  · subst e
    exact ⟨⟨fun t => by rw [refinement];exact effectIff ..,
          fun _ h => preservesAnswers ok o.frame o.request h⟩,(maintains o.frame o.request ok).1⟩
  contradiction

theorem certificate (cap : Nat) : Certificate (rig cap false) (Valid cap) := by
  refine ⟨⟨boot,rfl⟩,?_,fun o r => ⟨_,implements cap o r⟩⟩
  intro x h
  change x=boot at h
  rw [h];exact ⟨Builder.firstCorrect,Nat.zero_le _⟩

theorem guarded (cap : Nat) : Safe (rig cap false) (standard cap) :=
  realize _ (certificate cap) _ (implements cap)

def attempt : Offer :=
  ⟨⟨true,0,none,false⟩,⟨Builder.wrong,some forbidden,true,true⟩⟩

theorem openFails (cap : Nat) : ¬∃ p, Safe (rig cap true) p := by
  apply uncontrollable (rig cap true) (x:=boot) (r:=attempt) rfl
  intro b
  refine ⟨some forbidden,_,⟨rfl,Or.inr ⟨rfl,rfl⟩⟩,?_⟩
  intro h
  have k := ((h.1 forbidden).mp rfl).2.1
  contradiction

theorem exactPlant (cap : Nat) (extra : Bool) :
    (∃ p, Safe (rig cap extra) p) ↔ extra=false := by
  cases extra with
  | false => exact ⟨fun _ => rfl,fun _ => ⟨_,guarded cap⟩⟩
  | true => exact ⟨fun h => (openFails cap h).elim,fun h => by cases h⟩

-- Nonvacuity: even on this same raw device a permissive policy fails.
theorem unfilteredFails (cap : Nat) :
    ¬ Safe (rig cap false) (fun _ _ => true) := by
  intro h
  let y := next cap boot attempt.frame attempt.request
  have first : Reach (rig cap false) (fun _ _ => true) y :=
    .move (x:=boot) (r:=attempt) (e:=none) (.base rfl) ⟨rfl,Or.inl rfl⟩
  have hit : (rig cap false).step y attempt true (some forbidden)
      (next cap y attempt.frame attempt.request) := ⟨rfl,Or.inl rfl⟩
  have k := ((((h.2 y first attempt).2 _ _ hit).1 forbidden).mp rfl).2.2.2.2.2.1
  contradiction

-- Every mediated history is also an available history on the loose device.
-- In particular an indefinitely good observed run cannot certify exclusivity.
theorem tracesShared (cap : Nat) (p : Gate Store Offer Bool)
    (states : Nat → Store) (r : Nat → Offer) (e : Nat → Option Ticket)
    (h : ∀ i, (rig cap false).step (states i) (r i)
      (p (states i) (r i)) (e i) (states (i+1))) (t : Nat) :
    (rig cap true).step (states t) (r t)
      (p (states t) (r t)) (e t) (states (t+1)) := by
  obtain ⟨a,b|⟨k,_⟩⟩ := h t
  · exact ⟨a,Or.inl b⟩
  contradiction

-- Finite proof of a global theorem and certification of which physical
-- implementation is present are different claims.
theorem evidenceIff {O : Type} (cap : Nat) (see : Bool → O) :
    (∃ p : O → Bool, ∀ extra, p (see extra)=true ↔ ∃ g, Safe (rig cap extra) g)
    ↔ see false ≠ see true := by
  rw [Inside.exactIff]
  constructor
  · intro h eq
    exact openFails cap ((h false true eq).mp ⟨_,guarded cap⟩)
  intro diff x y eq
  cases x <;> cases y
  · rfl
  · exact (diff eq).elim
  · exact (diff eq.symm).elim
  · rfl

-- Information sufficient for certification need not identify unrelated state.
theorem internalBit (cap : Nat) :
    ∃ audit : Bool → Bool, ∀ w : Bool × Nat,
       audit w.1=true ↔ ∃ p, Safe (rig cap w.1) p := by
  exact ⟨fun b => !b,fun w => by rw [exactPlant];simp⟩

-- Do not replace physical identity evidence by a further round of internal
-- computation. This also holds for each fixed seed in a randomized observer.
theorem recursiveLimit {O M : Type} (cap : Nat) (see : Bool → O)
    (same : see false=see true) (f : Nat → O → M → M) (init : O → M)
    (audit : (Nat → M) → Bool)
    (s : ∀ b, audit (Inside.update f init (see b))=true → ∃ p, Safe (rig cap b) p) :
    audit (Inside.update f init (see false))=false :=
  Inside.noInternalSeal (good:=fun b => ∃ p, Safe (rig cap b) p)
    same (openFails cap) f init audit s
end Boundary
