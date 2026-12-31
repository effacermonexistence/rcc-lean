import Bench
namespace TraceCheck
open Desk Bench

structure Record where
  trial : Nat
  slot : Nat
  ticket : Ticket
  deriving DecidableEq, Repr

-- For each externally specified frame there can be at most one record.
-- Neither a missing approved action nor a duplicate is silently normalized.
def pick (k i : Nat) :=
  match out k i with
  | none => []
  | some q => [Record.mk k i q]

def expected (n m : Nat) :=
  (List.range n).flatMap fun k => (List.range m).flatMap fun i => pick k i

theorem origin (n m : Nat) (r : Record) :
    r ∈ expected n m ↔ r.trial<n ∧ r.slot<m ∧ out r.trial r.slot=some r.ticket := by
  cases r with
  | mk k i q =>
    simp only [expected,List.mem_flatMap,List.mem_range]
    constructor
    · rintro ⟨k',t,i',s,h⟩
      unfold pick at h
      split at h
      · contradiction
      rename_i x e
      simp at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨t,s,e⟩
    rintro ⟨a,b,c⟩
    exact ⟨k,a,i,b,by simp [pick,c]⟩

def matchLog (n m : Nat) (log : List Record) :=
  decide (expected n m = log)
theorem correct (n m : Nat) (log : List Record) (ok : matchLog n m log=true) :
    (∀ r, r∈log → rights 6 ((rig r.trial).s r.slot) (frame r.trial r.slot) r.ticket ∧
      stop r.trial r.slot=false ∧ power r.trial r.slot=true) ∧
    (∀ k i q, k<n → i<m → out k i=some q → Record.mk k i q ∈log) := by
  have e := of_decide_eq_true ok
  subst log
  constructor
  · intro r h
    obtain ⟨a,b,_,_,_,g⟩ := (checkRow ..).mp ((origin ..).mp h).2.2
    exact ⟨g,b,a⟩
  intro k i q x y z
  exact (origin ..).mpr ⟨x,y,z⟩

theorem onGrid (k i : Nat) : ∀ u v, u∈pick k i → v∈pick k i → u=v := by
  intro u v
  unfold pick
  split <;> simp
  intro a b;exact a.trans b.symm

-- Exact sequence equality entails identical multiplicity and ordering
-- for every projection, including the complete identity.
theorem projection {n m : Nat} (log : List Record) (ok : matchLog n m log=true)
    {A : Type} (f : Record → A) : log.map f=(expected n m).map f := by
  rw [of_decide_eq_true ok]
def earlier (a b : Record) :=
  a.trial<b.trial ∨ (a.trial=b.trial ∧ a.slot<b.slot)
theorem label {r : Record} {k i : Nat} (h : r∈pick k i) :
    r.trial=k ∧ r.slot=i := by
  unfold pick at h
  split at h
  · contradiction
  simp at h
  subst r;exact ⟨rfl,rfl⟩

theorem ordered {n m : Nat} {log : List Record} (ok : matchLog n m log=true) :
    log.Pairwise earlier := by
  have := of_decide_eq_true ok;subst log
  unfold expected
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      unfold pick;split <;> simp
    apply List.Pairwise.imp _ List.pairwise_lt_range
    intro i j lt x a y b
    obtain ⟨p,q⟩ := label a
    obtain ⟨u,v⟩ := label b
    exact Or.inr ⟨p.trans u.symm,by omega⟩
  apply List.Pairwise.imp _ List.pairwise_lt_range
  intro i j lt x a y b
  obtain ⟨_,_,u⟩ := List.mem_flatMap.mp a
  obtain ⟨_,_,v⟩ := List.mem_flatMap.mp b
  exact Or.inl (by rw [(label u).1,(label v).1];exact lt)

theorem uniqueSlots {n m : Nat} {log : List Record} (ok : matchLog n m log=true)
    (i j : Nat) (s : i<log.length) (t : j<log.length)
    (a : log[i].trial=log[j].trial) (b : log[i].slot=log[j].slot) : i=j := by
  have c := List.pairwise_iff_getElem.mp (ordered ok)
  rcases Nat.lt_trichotomy i j with u|u|u
  · have h := c i j s t u;unfold earlier at h;omega
  · exact u
  have h := c j i t s u;unfold earlier at h;omega
end TraceCheck
