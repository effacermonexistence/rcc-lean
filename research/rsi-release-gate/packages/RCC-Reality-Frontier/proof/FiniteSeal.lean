import Fibers
namespace Seal
open Reality
-- The index type is finite, the real state and event types need not be.
structure Table (n : Nat) where
  seed : Fin n → Bool
  alarm : Fin n → Bool
  blocked : Fin n → Bool
  edge : Fin n → Fin n → Bool
variable {n : Nat}
def check (t : Table n) (m : Fin n → Bool) (active : Bool) : Bool :=
  (List.finRange n).all fun i =>
    ((!t.seed i) || m i) &&
    ((!m i) || ((!t.alarm i) && ((!active) || (!t.blocked i)) &&
        (List.finRange n).all fun j => (!t.edge i j) || m j))
def Obligations (t : Table n) (m : Fin n → Bool) (active : Bool) :=
  (∀ i,t.seed i=true → m i=true) ∧
  (∀ i,m i=true → t.alarm i=false) ∧
  (active=true → ∀ i,m i=true → t.blocked i=false) ∧
  (∀ i j,m i=true → t.edge i j=true → m j=true)

theorem checkIff (t : Table n) (m : Fin n → Bool) (active : Bool) :
    check t m active=true ↔ Obligations t m active := by
  have all (i : Fin n) : i∈List.finRange n := by simp [List.finRange]
  have neg (b : Bool) : ((!b)=true) ↔ b=false := by cases b <;> decide
  simp only [check,List.all_eq_true,all,forall_const,Bool.and_eq_true,
    Bool.or_eq_true,neg]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro i a;exact (h i).1.resolve_left (by simp [a])
    · intro i a;exact ((h i).2.resolve_left (by simp [a])).1.1
    · intro b i a;exact (((h i).2.resolve_left (by simp [a])).1.2).resolve_left (by simp [b])
    intro i j a b;exact (((h i).2.resolve_left (by simp [a])).2 j).resolve_left (by simp [b])
  rintro ⟨s,o,p,e⟩ i
  constructor
  · cases a : t.seed i
    · exact .inl rfl
    exact .inr (s i a)
  cases a : m i
  · exact .inl rfl
  refine .inr ⟨⟨o i a,?_⟩,?_⟩
  · cases b : active
    · exact .inl rfl
    exact .inr (p b i a)
  intro j
  cases b : t.edge i j
  · exact .inl rfl
  exact .inr (e i j a b)

variable {W S V A E : Type}
variable (p : Plant W S V A E) (w : W) (f : V → A)
-- Bind to actual closed-loop steps, not to a promised implementation.
structure Links (tag : S → Fin n) (t : Table n) (m : Fin n → Bool) (active : Bool) : Prop where
  entry : ∀ s,p.initial w s → t.seed (tag s)=true
  moves : ∀ s e u,m (tag s)=true → Fibers.edge p w f s e u → t.edge (tag s) (tag u)=true
  unsafeFlag : ∀ s e u,m (tag s)=true → Fibers.edge p w f s e u →
    ¬ p.permit w s e u → t.alarm (tag s)=true
  dead : active=true → ∀ s,m (tag s)=true →
    (¬∃ e u,Fibers.edge p w f s e u) → t.blocked (tag s)=true

theorem sound {tag : S → Fin n} {t : Table n} {m} {a}
    (links : Links p w f tag t m a) (yes : check t m a=true) :
    Safe p f w ∧ (a=true → Live p f w) := by
  have k := (checkIff ..).mp yes
  have hold (s) (r : Reach p f w s) : m (tag s)=true := by
    induction r with
    | root e => exact k.1 _ (links.entry _ e)
    | next _ e h => exact k.2.2.2 _ _ h (links.moves _ _ _ h e)
  constructor
  · intro s r e u b
    apply Classical.byContradiction;intro h
    exact Bool.noConfusion ((k.2.1 _ (hold _ r)).symm.trans (links.unsafeFlag _ _ _ (hold _ r) b h))
  intro h s r
  apply Classical.byContradiction;intro b
  exact Bool.noConfusion ((k.2.2.1 h _ (hold _ r)).symm.trans (links.dead h _ (hold _ r) b))

-- Semantic completeness relative to a fixed tag. Constructing an exact
-- table from an arbitrary hidden transition relation can require choice.
theorem character (tag : S → Fin n) (a : Bool) :
    (∃ t m,Links p w f tag t m a ∧ check t m a=true) ↔
    ∀ s,Fibers.Hull p w f tag s →
      Fibers.clean p w f s ∧ (a=true → ∃ e u,Fibers.edge p w f s e u) := by
  classical
  constructor
  · rintro ⟨t,m,L,y⟩ s h
    have k := (checkIff ..).mp y
    have hold : m (tag s)=true := by
      induction h with
      | boot e => exact k.1 _ (L.entry _ e)
      | alias _ e ih => rw [←e];exact ih
      | advance _ e ih => exact k.2.2.2 _ _ ih (L.moves _ _ _ ih e)
    constructor
    · intro e u b
      exact Classical.byContradiction (fun r => Bool.noConfusion
        ((k.2.1 _ hold).symm.trans (L.unsafeFlag _ _ _ hold b r)))
    intro b
    exact Classical.byContradiction (fun r => Bool.noConfusion
      ((k.2.2.1 b _ hold).symm.trans (L.dead b _ hold r)))
  intro h
  let m := fun q => decide (∃ s,Fibers.Hull p w f tag s ∧ tag s=q)
  let t : Table n := ⟨m,fun _ => false,fun _ => false,fun _ j => m j⟩
  have back (s) (u : m (tag s)=true) : Fibers.Hull p w f tag s := by
    obtain ⟨x,v,e⟩ := of_decide_eq_true u
    exact .alias v e
  refine ⟨t,m,⟨?_,?_,?_,?_⟩,(checkIff ..).mpr ⟨fun _ e => e,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ e => e⟩⟩
  · exact fun s e => decide_eq_true ⟨s,.boot e,rfl⟩
  · exact fun s e u r v => decide_eq_true ⟨u,.advance (back _ r) v,rfl⟩
  · exact fun s e u r v b => False.elim (b ((h _ (back _ r)).1 e u v))
  exact fun b s r v => False.elim (v ((h _ (back _ r)).2 b))

-- A nontrivial infinite-state family: the parity of the actual effect is
-- enforced at the sole output constructor. No upper bound on state/event.
def infinite : Plant Unit Nat Unit Unit Nat where
  initial _ s := s=0
  view _ _ := ()
  step _ s _ e u := (∃ k,e=2*k) ∧ u=s+1
  permit _ _ e _ := e%2=0
def one : Table 1 := ⟨fun _ => true,fun _ => false,fun _ => false,fun _ _ => true⟩
theorem symbolic : Safe infinite id () ∧ Live infinite id () := by
  have link : Links infinite () id (fun _ => 0) one (fun _ => true) true := by
    refine ⟨fun _ _ => rfl,fun _ _ _ _ _ => rfl,?_,?_⟩
    · rintro _ e _ _ ⟨⟨k,rfl⟩,_⟩ bad
      exact False.elim (bad (by change (2*k)%2=0;omega))
    exact fun _ s _ bad => False.elim (bad ⟨0,s+1,⟨0,rfl⟩,rfl⟩)
  have k := sound infinite () id link (by decide)
  exact ⟨k.1,k.2 rfl⟩
end Seal
