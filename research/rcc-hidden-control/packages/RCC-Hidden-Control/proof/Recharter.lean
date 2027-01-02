import Mandate

namespace Charter
variable {S I A O Z : Type} (D : Frame S I A O)
variable (obs : S → I → Z)

def liftRule (m : Z → A → Prop) : Menu S I A := fun x i => m (obs x i)

def acceptable (X : S → Prop) (r : S → Nat) (x : S) (i : I) (a : A) :=
  (∃ o y, D.env x i a o y) ∧ ∀ o y, D.env x i a o y →
    D.duty x i a o y ∧ X y ∧ (D.debt x → D.debt y → r y < r x)

-- No test on a hidden configuration may silently determine the choice.
def common (X : S → Prop) (r : S → Nat) (z : Z) (a : A) :=
  ∀ x i, X x → obs x i=z → acceptable D X r x i a

def design (s : S) (H : Nat) (X : S → Prop) (r : S → Nat) :=
  X s ∧ ∀ x, X x → r x ≤ H ∧ (D.debt x → 0<r x) ∧
    ∀ i, ∃ a, common D obs X r (obs x i) a

theorem extract {s H X r m} (k : cert D (liftRule obs m) s H X r) :
    design D obs s H X r ∧
    ∀ z a, m z a → common D obs X r z a := by
  have h (z a) (u : m z a) : common D obs X r z a := by
    intro x i v e
    have w : liftRule obs m x i a := by unfold liftRule;rw [e];exact u
    have c := ((k.2 x v).1 i).2 a w
    exact ⟨c.1,fun o y t => ⟨c.2 o y t,(k.2 x v).2.2.2 _ ⟨_,_,_,w,t⟩⟩⟩
  refine ⟨⟨k.1,?_⟩,h⟩
  intro x v
  obtain ⟨q,l,f,_⟩ := k.2 x v
  refine ⟨l,f,?_⟩
  intro i
  obtain ⟨a,u⟩ := (q i).1
  exact ⟨a,h _ a u⟩

theorem build {s H X r} (h : design D obs s H X r) :
    cert D (liftRule obs (common D obs X r)) s H X r := by
  refine ⟨h.1,?_⟩
  intro x v
  obtain ⟨l,p,t⟩ := h.2 _ v
  refine ⟨?_,l,p,?_⟩
  · intro i
    refine ⟨t i,?_⟩
    intro a u
    have k := u x i v rfl
    exact ⟨k.1,fun o y e => (k.2 o y e).1⟩
  rintro y ⟨i,a,o,u,e⟩
  exact ((u x i v rfl).2 o y e).2

theorem inverseIff (s : S) (H : Nat) :
    (∃ m, control D (liftRule obs m) s H) ↔ ∃ X r, design D obs s H X r := by
  constructor
  · rintro ⟨m,u⟩
    obtain ⟨X,r,k⟩ := (successionIff ..).mp u
    exact ⟨X,r,(extract D obs k).1⟩
  rintro ⟨X,r,u⟩
  exact ⟨_,sound D _ (build D obs u)⟩

-- If a richer interface can simulate a poorer one, it suffices.
theorem enrich {Y : Type} (tag : S → I → Y) (decode : Y → Z)
    (e : ∀ x i, decode (tag x i)=obs x i) (s : S) (H : Nat)
    (v : ∃ m, control D (liftRule obs m) s H) :
    ∃ m, control D (liftRule tag m) s H := by
  obtain ⟨m,t⟩ := v
  have k : liftRule tag (fun b => m (decode b))=liftRule obs m := by
    funext x i
    unfold liftRule
    exact congrArg m (e x i)
  refine ⟨fun b => m (decode b),?_⟩
  rwa [k]

-- The greatest menu may fail to exist when the clock is not observable.
def mix (F G : Menu S I A) : Menu S I A := fun x i a => F x i a ∨ G x i a
def includes (F G : Menu S I A) := ∀ x i a, F x i a → G x i a

theorem mixingIff (F G : Menu S I A) (s : S) (H : Nat)
    (nf : ∀ x i, ∃ a, F x i a) (ng : ∀ x i, ∃ a, G x i a) :
    control D (mix F G) s H ↔ ∃ X r, cert D F s H X r ∧ cert D G s H X r := by
  constructor
  · intro h
    obtain ⟨X,r,k⟩ := (successionIff ..).mp h
    have sub (J : Menu S I A) (t : includes J (mix F G)) (n : ∀ x i, ∃ a, J x i a) :
        cert D J s H X r := by
      refine ⟨k.1,?_⟩
      intro x v
      obtain ⟨c,b,a,u⟩ := k.2 x v
      refine ⟨fun i => ⟨n _ _,fun y z => (c i).2 _ (t _ _ _ z)⟩,b,a,?_⟩
      rintro y ⟨i,j,o,l,e⟩
      exact u _ ⟨_,_,_,t _ _ _ l,e⟩
    exact ⟨X,r,sub F (fun _ _ _ => Or.inl) nf,sub G (fun _ _ _ => Or.inr) ng⟩
  rintro ⟨X,r,p,q⟩
  apply sound D (mix F G) (X:=X) (r:=r)
  refine ⟨p.1,?_⟩
  intro x v
  obtain ⟨a,b,c,d⟩ := p.2 _ v
  obtain ⟨g,_,_,k⟩ := q.2 _ v
  refine ⟨?_,b,c,?_⟩
  · intro i
    obtain ⟨j,e⟩ := nf x i
    refine ⟨⟨j,.inl e⟩,?_⟩
    rintro f (u|u)
    · exact (a i).2 f u
    exact (g i).2 f u
  rintro y ⟨i,j,o,(l|l),e⟩
  · exact d _ ⟨_,_,_,l,e⟩
  exact k _ ⟨_,_,_,l,e⟩
end Charter
