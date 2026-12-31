import Pressure
namespace Pooled
open Reality
variable {W S V A E : Type}
variable (p : Plant W S V A E) (D : W → Prop) (f : V → A)
-- Include world in the state for the semantics. No extra policy input.
def union : Plant Unit (W × S) V A E where
  initial _ x := D x.1 ∧ p.initial x.1 x.2
  view _ x := p.view x.1 x.2
  step _ x a e y := D x.1 ∧ y.1=x.1 ∧ p.step x.1 x.2 a e y.2
  permit _ x e y := p.permit x.1 x.2 e y.2

theorem reach (x : W × S) :
    Reach (union p D) f () x ↔ D x.1 ∧ Reach p f x.1 x.2 := by
  constructor
  · intro h
    induction h with
    | root e => exact ⟨e.1,.root e.2⟩
    | @next s e t _ r ih =>
      rw [r.2.1]
      exact ⟨r.1,.next (e:=e) ih.2 r.2.2⟩
  rcases x with ⟨w,s⟩
  change D w ∧ Reach p f w s → _
  rintro ⟨a,h⟩
  induction h with
  | root e => exact .root ⟨a,e⟩
  | next _ e ih => exact .next ih ⟨a,rfl,e⟩

theorem safeIff : Safe (union p D) f () ↔ ∀ w,D w → Safe p f w := by
  constructor
  · intro h w a s b e y v
    exact h (w,s) ((reach ..).mpr ⟨a,b⟩) e (w,y) ⟨a,rfl,v⟩
  intro h x b e y v
  exact h _ v.1 _ ((reach ..).mp b).2 e _ v.2.2

theorem liveIff : Live (union p D) f () ↔ ∀ w,D w → Live p f w := by
  constructor
  · intro h w a s b
    obtain ⟨e,y,v⟩ := h (w,s) ((reach ..).mpr ⟨a,b⟩)
    exact ⟨e,y.2,v.2.2⟩
  intro h x b
  obtain ⟨a,y⟩ := (reach ..).mp b
  obtain ⟨e,t,v⟩ := h _ a _ y
  exact ⟨e,(x.1,t),a,rfl,v⟩

-- A common certificate can be stronger than truth in each fixed world.
theorem exactTag {n : Nat} (tag : W × S → Fin n) :
    (∃ t m,Seal.Links (union p D) () f tag t m true ∧ Seal.check t m true=true) ↔
    (∀ w,D w → Safe p f w) ∧ (∀ w,D w → Live p f w) ∧
    ∀ x,Fibers.Hull (union p D) () f tag x → ¬Reach (union p D) f () x →
      Fibers.clean (union p D) () f x ∧
      ∃ e y,Fibers.edge (union p D) () f x e y := by
  rw [←safeIff,←liveIff,Seal.character]
  constructor
  · intro h
    have inc (x) (r : Reach (union p D) f () x) : Fibers.Hull (union p D) () f tag x := by
      induction r with
      | root e => exact .boot e
      | next _ e ih => exact .advance ih e
    exact ⟨fun x r => (h x (inc x r)).1,fun x r => (h x (inc x r)).2 rfl,
      fun x k _ => ⟨(h x k).1,(h x k).2 rfl⟩⟩
  rintro ⟨s,l,u⟩ x h
  by_cases r : Reach (union p D) f () x
  · exact ⟨s _ r,fun _ => l _ r⟩
  exact ⟨(u x h r).1,fun _ => (u x h r).2⟩

-- Each world starts at its own safe state, with the same constant policy.
-- Using the physical-state bit as tag aliases a dangerous, incompatible copy.
def twins : Plant Bool Bool Unit Unit Bool where
  initial w s := s=w
  view _ _ := ()
  step w s _ e y := y=s ∧ e=xor s w
  permit _ _ e _ := e=false
def sense (s : Bool) : Fin 2 := if s then 1 else 0
def viable (w : Bool) := ∃ t m, Seal.Links twins w id sense t m true ∧
  Seal.check t m true=true

theorem each (w : Bool) : viable w := by
  apply (Seal.character ..).mpr
  intro s k
  have e : s=w := by
    induction k with
    | boot r => exact r
    | @alias x y _ e ih =>
      have j : x=y := by cases x <;> cases y <;> simp [sense] at e ⊢
      exact j.symm.trans ih
    | advance _ v ih => exact v.1.trans ih
  subst s
  refine ⟨?_,fun _ => ⟨_,_,rfl,rfl⟩⟩
  intro b t v
  change b=false
  rw [v.2];cases w <;> rfl

theorem noPooling :
    (∀ w,viable w) ∧
    ¬∃ t m,Seal.Links (union twins (fun _ => True)) () id
     (fun x => sense x.2) t m true ∧ Seal.check t m true=true := by
  refine ⟨each,?_⟩
  rw [Seal.character]
  intro h
  have t := h (false,true) (.alias (s:=(true,true)) (.boot ⟨trivial,rfl⟩) rfl)
  exact Bool.noConfusion (show true=false from
    t.1 true (false,true) ⟨trivial,rfl,rfl,rfl⟩)
end Pooled
