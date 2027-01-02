import Least
namespace Charter
-- Include the current admission rule and any pending authority in S.
-- The rule actually in force chooses (possibly nondeterministically) via menu.
-- env and duty are the implementation relation and the external contract.
structure Frame (S I A O : Type) where
  env : S → I → A → O → S → Prop
  duty : S → I → A → O → S → Prop
  debt : S → Prop

abbrev Menu (S I A : Type) := S → I → A → Prop
variable {S I A O : Type} (D : Frame S I A O) (F : Menu S I A)

def link (x y : S) := ∃ i a o, F x i a ∧ D.env x i a o y

inductive Seen (s : S) : S → Prop where
  | base : Seen s s
  | more {x y} : Seen s x → link D F x y → Seen s y

def covered (x : S) :=
  ∀ i, (∃ a, F x i a) ∧ ∀ a, F x i a →
    (∃ o y, D.env x i a o y) ∧ ∀ o y, D.env x i a o y → D.duty x i a o y

-- n successive transitions all still owing retirement; endpoints included.
def over : Nat → S → Prop
  | 0,x => D.debt x
  | n+1,x => D.debt x ∧ ∃ y, link D F x y ∧ over n y

def control (s : S) (H : Nat) :=
  ∀ x, Seen D F s x → covered D F x ∧ ¬over D F H x

-- The rank is an audit witness. It is not supplied by a replacement.
def cert (s : S) (H : Nat) (X : S → Prop) (r : S → Nat) :=
  X s ∧ ∀ x, X x → covered D F x ∧ r x ≤ H ∧ (D.debt x → 0 < r x) ∧
    ∀ y, link D F x y → X y ∧ (D.debt x → D.debt y → r y < r x)

theorem overDebt {n x} (e : over D F n x) : D.debt x := by
  cases n with
  | zero => exact e
  | succ => exact e.1

theorem rankBound {s H X r} (q : cert D F s H X r) (n : Nat) {x : S}
    (v : X x) (p : over D F n x) : n < r x := by
  induction n generalizing x with
  | zero => exact (q.2 x v).2.2.1 p
  | succ n ih =>
    obtain ⟨t,y,h,k⟩ := p
    obtain ⟨w,d⟩ := (q.2 x v).2.2.2 y h
    exact Nat.lt_of_le_of_lt (ih w k) (d t (overDebt D F k))

theorem sound {s H X r} (q : cert D F s H X r) : control D F s H := by
  intro x t
  have v : X x := by
    induction t with
    | base => exact q.1
    | more _ h ih => exact ((q.2 _ ih).2.2.2 _ h).1
  exact ⟨(q.2 x v).1,fun b => Nat.not_lt_of_ge (q.2 x v).2.1 (rankBound D F q H v b)⟩

def minimal (s : S) (r : S → Nat) :=
  ∀ x, Seen D F s x → ¬over D F (r x) x ∧ ∀ k, ¬over D F k x → r x ≤ k

theorem exactWitness {s H} (w : control D F s H) :
    ∃ r, cert D F s H (Seen D F s) r ∧ minimal D F s r := by
  classical
  have q (x : S) : ∃ n, Seen D F s x →
      ¬over D F n x ∧ ∀ k, ¬over D F k x → n ≤ k := by
    by_cases h : Seen D F s x
    · obtain ⟨n,a,b⟩ := Nine.TDR.least (fun k => ¬over D F k x) ⟨H,(w x h).2⟩
      exact ⟨n,fun _ => ⟨a,b⟩⟩
    exact ⟨0,fun e => False.elim (h e)⟩
  let r := fun x => Classical.choose (q x)
  have m : minimal D F s r := fun x => Classical.choose_spec (q x)
  have pos (x) (e : Seen D F s x) (b : D.debt x) : 0 < r x := by
    have k := (m x e).1
    by_cases v : r x=0
    · rw [v] at k;exact False.elim (k b)
    omega
  refine ⟨r,⟨.base,?_⟩,m⟩
  intro x h
  refine ⟨(w x h).1,(m x h).2 _ (w x h).2,pos x h,?_⟩
  intro y e
  have v : Seen D F s y := .more h e
  refine ⟨v,?_⟩
  intro b _
  have k := (m x h).1
  have l := pos x h b
  have a : ¬over D F (r x - 1) y := by
    intro u
    rw [show r x=r x-1+1 by omega] at k
    exact k ⟨b,y,e,u⟩
  have := (m y v).2 _ a
  omega

theorem successionIff (s : S) (H : Nat) :
    control D F s H ↔ ∃ X r, cert D F s H X r := by
  constructor
  · intro h
    obtain ⟨r,a,_⟩ := exactWitness D F h
    exact ⟨_,_,a⟩
  rintro ⟨_,_,q⟩
  exact sound D F q

theorem leastRank {s H r} (m : minimal D F s r) {X t}
    (k : cert D F s H X t) (x : S) (e : Seen D F s x) : r x ≤ t x := by
  have u : X x := by
    induction e with
    | base => exact k.1
    | more _ l ih => exact ((k.2 _ ih).2.2.2 _ l).1
  exact (m x e).2 _ (fun v => Nat.lt_irrefl _ (rankBound D F k _ u v))

theorem loses {s H x} (t : Seen D F s x) (bad : over D F H x) :
    ¬control D F s H := fun q => (q x t).2 bad
end Charter
