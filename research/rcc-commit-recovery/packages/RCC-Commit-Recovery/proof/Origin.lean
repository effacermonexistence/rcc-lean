import Meaning
namespace Meaning
variable {X Z A Y K M : Type} (p : Plant X Z A Y K) (c : Machine M Z A Y)

-- Lift to a reference ledger. openReq in p now means issuance at this state.
-- Ledger is invisible to the machine, no storage by the plant is assumed.
def nextDebt (D : K → Prop) (x : X) (a : A) (z : Z) (y : X) :=
  fun k => (D k ∨ p.openReq k x) ∧ ¬p.paid k x a z y
def ledger : Plant (X × (K → Prop)) Z A (Y × (K → Prop)) K where
  init s := p.init s.1 ∧ s.2 = fun _ => False
  step s a z t := p.step s.1 a z t.1 ∧ t.2 = nextDebt p s.2 s.1 a z t.1
  safe s := p.safe s.1
  allowed s := p.allowed s.1
  answer s := (p.answer s.1,fun k => s.2 k ∨ p.openReq k s.1)
  openReq k s := s.2 k ∨ p.openReq k s.1
  paid k s a z t := p.paid k s.1 a z t.1

theorem stays : persistent (ledger p) := by
  intro k s a z t o h u
  left
  rw [h.2]
  exact ⟨o,u⟩

theorem original (M : Type) : possible (ledger p) M ↔ cover (ledger p) M :=
  joint _ (stays p)

-- Independent trace semantics. No reference to the machine's mutable names.
variable (issue doneAt : Nat → Prop)
def balance : Nat → Prop
  | 0 => False
  | n+1 => (balance n ∨ issue n) ∧ ¬doneAt n

theorem trace (n : Nat) : balance issue doneAt n ↔
    ∃ i, i < n ∧ issue i ∧ ∀ j, i ≤ j → j < n → ¬ doneAt j := by
  induction n with
  | zero => simp [balance]
  | succ n ih =>
    rw [balance,ih]
    constructor
    · rintro ⟨(⟨i,l,q,h⟩|q),u⟩
      · refine ⟨i,by omega,q,?_⟩
        intro j a b
        by_cases e : j = n
        · exact e.symm ▸ u
        exact h j a (by omega)
      · refine ⟨n,by omega,q,?_⟩
        intro j a b
        have e : j = n := by omega
        exact e.symm ▸ u
    · rintro ⟨i,l,q,h⟩
      refine ⟨?_,h n (by omega) (by omega)⟩
      by_cases e : i=n
      · exact .inr (e ▸ q)
      exact .inl ⟨i,by omega,q,fun j a b => h j a (by omega)⟩

theorem service :
  (∀ i, issue i → ∃ j, i ≤ j ∧ doneAt j) ↔
  (∀ i, balance issue doneAt i ∨ issue i → ∃ j, i ≤ j ∧ doneAt j) := by
  constructor
  · intro h i b
    rcases b with b|b
    · obtain ⟨k,_,q,u⟩ := (trace issue doneAt i).mp b
      obtain ⟨j,l,t⟩ := h k q
      exact ⟨j,Nat.le_of_not_gt (fun r => u j l r t),t⟩
    exact h i b
  exact fun h i b => h i (.inr b)

-- On every labelled lifted trajectory the ghost state agrees with trace semantics.
theorem bridge (s : Nat → X × (K → Prop)) (a : Nat → A) (z : Nat → Z)
    (start : (ledger p).init (s 0))
    (h : ∀ i, (ledger p).step (s i) (a i) (z i) (s (i+1))) (k : K) (n : Nat) :
    (s n).2 k ↔ balance (fun i => p.openReq k (s i).1)
      (fun i => p.paid k (s i).1 (a i) (z i) (s (i+1)).1) n := by
  induction n with
  | zero => rw [start.2]; rfl
  | succ n ih => rw [(h n).2,balance]; simp only [nextDebt,ih]

-- Every actual sequence lifts, with identical actions and delivered symbols.
theorem lift (s : Nat → X) (a : Nat → A) (z : Nat → Z)
    (start : p.init (s 0)) (h : ∀ i,p.step (s i) (a i) (z i) (s (i+1))) :
    ∃ t : Nat → X × (K → Prop), (∀ i,(t i).1 = s i) ∧
      (ledger p).init (t 0) ∧ ∀ i,(ledger p).step (t i) (a i) (z i) (t (i+1)) := by
  let d : Nat → K → Prop := Nat.rec (fun _ => False)
    (fun i D => nextDebt p D (s i) (a i) (z i) (s (i+1)))
  exact ⟨fun i => (s i,d i),fun _ => rfl,⟨start,rfl⟩,fun i => ⟨h i,rfl⟩⟩
end Meaning
