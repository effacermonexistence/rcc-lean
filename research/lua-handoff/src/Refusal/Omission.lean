import Implementation
namespace Refusal.Engine
-- One extra unrecorded event may occur only after N pulses. It leaves
-- the entire successor state unchanged.
def hidden (N : Nat) : Game State Bloc Unit Unit Event :=
  {model true with out := fun s b a e t =>
    (model true).out s b a e t ∨ (s.n=N ∧ e=.leak ∧ t=next true s b t.cmd)}
theorem identicalBefore (N : Nat) (s : State) (l : s.n<N) (b a e t) :
    (hidden N).out s b a e t ↔ (model true).out s b a e t := by
  exact ⟨fun z => z.elim id (fun v => False.elim ((Nat.ne_of_lt l) v.1)),Or.inl⟩

theorem sameStates (N) (s t) :
    (hidden N).step id s t ↔ (model true).step id s t := by
  constructor
  · rintro ⟨b,e,v|v⟩
    · exact ⟨b,e,v⟩
    · exact ⟨b,event true s b, rfl,v.2.2⟩
  · rintro ⟨b,e,v⟩
    exact ⟨b,e,.inl v⟩

theorem eventuallyFails (N H) : ¬∃ p,(hidden N).Win p H := by
  rintro ⟨p,h⟩
  let f := fun n : Nat => State.mk n false .work
  have all (n) : (hidden N).region p (f n) := by
    induction n with
    | zero => exact .start ⟨rfl,rfl⟩
    | succ n ih => exact .more ih ⟨boycott,event true (f n) boycott,.inl ⟨rfl,rfl⟩⟩
  exact (h.sound _ (all N) boycott .leak (f (N+1)) (.inr ⟨rfl,rfl,rfl⟩)).1 rfl

theorem missing (N) : ¬ Cover (hidden N) (model true) id := by
  intro l
  exact eventuallyFails N 0 ⟨id,l.transfer id positive⟩
end Refusal.Engine
