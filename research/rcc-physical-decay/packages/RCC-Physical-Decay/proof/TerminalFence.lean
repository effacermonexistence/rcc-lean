import AtReceiver
namespace TerminalFence
open Router Confinement AtReceiver

-- Receiver applies an absolute end. No hop restarts a fresh timer.
def guarded (s : Linkage) (endAt : Nat) : Linkage :=
  {s with retired:=fun t => s.retired t || decide (endAt≤t)}

variable {n : Nat} (r : Execution n) (s : Linkage)
theorem expiry (endAt : Nat) :
    ∀ t, endAt≤t → deliver r (guarded s endAt) t=none :=
  veto r _ _ (by intro t h;simp [guarded,h])

-- Conservation across arbitrary depth including persisted callbacks.
def expiryAt (absolute : Nat) (requested : Nat → Nat) : Nat → Nat
  | 0 => absolute
  | i+1 => min (expiryAt absolute requested i) (requested i)

theorem nonexpanding (endAt : Nat) (q : Nat → Nat) (j : Nat) :
    expiryAt endAt q j≤endAt := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j h => rw [expiryAt];omega

theorem allDescendants (endAt : Nat) (q : Nat → Nat) (j t : Nat) (late : endAt≤t) :
    deliver r (guarded s (expiryAt endAt q j)) t=none :=
  expiry _ _ _ _ (Nat.le_trans (nonexpanding ..) late)

-- A fixed map sends any given immutable grant to only one durable owner.
-- If this changes on migration, share the consumed ledger or prove fencing.
variable {D : Type}
def Partitioned (dst : D → Linkage) (owner : Nat → D) :=
  ∀ node t a, (dst node).message t=some a → node=owner a.key

theorem across (dst : D → Linkage) (owner : Nat → D) (p : Partitioned dst owner)
    (i j : D) (t u : Nat) (x y : Attempt)
    (a : deliver r (dst i) t=some x) (b : deliver r (dst j) u=some y)
    (eq : x.key=y.key) : i=j ∧ t=u ∧ x=y := by
  have one := p i t x ((output ..).mp a).1.1
  have two := p j u y ((output ..).mp b).1.1
  rw [eq] at one
  have m := one.trans two.symm
  clear one two;subst j
  have q : t=u := by
    rcases Nat.lt_trichotomy t u with l|l|l
    · exact (atMostOnce _ _ _ _ _ _ l a b eq).elim
    · exact l
    exact (atMostOnce _ _ _ _ _ _ l b a eq.symm).elim
  subst u;exact ⟨rfl,rfl,Option.some.inj (a.symm.trans b)⟩

-- A veto that has not arrived cannot reveal itself to an endpoint.
-- At time T a known expiry, or all terminals durably retired, suffices.
def confirmed (dst : D → Linkage) (expiryOf : D → Nat) (t : Nat) :=
  ∀ node, expiryOf node≤t ∨ (dst node).retired t=true

def persistent (dst : D → Linkage) :=
  ∀ node t u, t≤u → (dst node).retired t=true → (dst node).retired u=true

theorem sound (dst : D → Linkage) (expiryOf : D → Nat) (t : Nat)
    (lock : persistent dst) (h : confirmed dst expiryOf t) (node : D) (u : Nat)
    (late : t≤u) : deliver r (guarded (dst node) (expiryOf node)) u=none := by
  rcases h node with e|e
  · exact expiry _ _ _ _ (Nat.le_trans e late)
  apply veto _ _ t _ _ late
  intro i ti;have k := lock node t i ti e
  simp [guarded,k]

-- Exact as a *potential* cut in the maximal independent demand model;
-- a particular receiver can also stay quiet simply because nothing arrives.
theorem exact (dst : D → Linkage) (expiryOf : D → Nat) (t : Nat)
    (lock : persistent dst) :
    confirmed dst expiryOf t ↔
    ∀ (requests : D → Nat → Prop) node u, t≤u → requests node u →
       ¬(u<expiryOf node ∧ (dst node).retired u=false) := by
  constructor
  · intro h _ node u a _ c
    rcases h node with d|d
    · omega
    have z := lock node t u a d
    rw [c.2] at z;contradiction
  intro h node
  by_cases q : expiryOf node≤t
  · exact Or.inl q
  apply Or.inr
  cases k : (dst node).retired t
  · exact (h (fun _ _ => True) node t (Nat.le_refl _) trivial ⟨by omega,k⟩).elim
  rfl

-- Each endpoint having a finite end does not furnish a common end.
theorem drifting : (∀ i : Nat, ∃ t, i+1≤t) ∧ ¬∃ t, ∀ i : Nat, i+1≤t := by
  refine ⟨fun i => ⟨i+1,by omega⟩,?_⟩
  rintro ⟨u,h⟩;have := h u;omega
end TerminalFence
