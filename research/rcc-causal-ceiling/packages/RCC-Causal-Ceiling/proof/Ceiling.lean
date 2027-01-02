import ClockE

namespace TraceBudget
-- No state bound, maximum horizon, cost cap or finite branching assumption.
-- A step may include a change in the available rules or in the endpoint.
abbrev Graph (S : Type) := S → Nat → S → Prop
variable {S : Type} (E : Graph S)
inductive Walk : S → Nat → S → Prop where
  | nil (x) : Walk x 0 x
  | step {x a y b z} : E x a y → Walk y b z → Walk x (a+b) z

def reach (s x : S) := ∃ c, Walk E s c x
def cap (s : S) (B : Nat) := ∀ c y, Walk E s c y → c≤B
def exactAt (s : S) (B : Nat) := cap E s B ∧ ∃ y, Walk E s B y
def price (s : S) (v : S → Nat) :=
  ∀ x, reach E s x → ∀ c y, E x c y → c+v y ≤ v x

variable {s x y z : S} {a b B : Nat}
theorem single (h : E x a y) : Walk E x a y := by
  simpa using Walk.step (E:=E) h (.nil y)

theorem cat (v : Walk E x a y) (t : Walk E y b z) : Walk E x (a+b) z := by
  induction v with
  | nil => simpa using t
  | step p _ ih => rw [Nat.add_assoc];exact .step p (ih t)

theorem next (p : reach E s x) (q : E x a y) : reach E s y := by
  obtain ⟨_,h⟩ := p
  exact ⟨_,cat E h (single E q)⟩

theorem sumBound {v} (q : price E s v) (u : reach E s x) (p : Walk E x a y) :
    a+v y≤v x := by
  induction p with
  | nil => simp
  | step e _ ih =>
    have := ih (next E u e)
    have := q _ u _ _ e
    omega

theorem sound {v} (q : price E s v) : cap E s (v s) := by
  intro n t p
  have := sumBound E q ⟨0,.nil s⟩ p
  omega

theorem attainable (k : cap E s B) : ∃ n, exactAt E s n := by
  obtain ⟨n,p,l⟩ := Nine.TDR.least (cap E s) ⟨B,k⟩
  refine ⟨n,p,?_⟩
  by_cases h : n=0
  · subst n;exact ⟨s,.nil s⟩
  apply Classical.byContradiction
  intro g
  have a : cap E s (n-1) := by
    intro b t u
    have := p b t u
    have e : b≠n := fun q => g ⟨t,q ▸ u⟩
    omega
  have := l _ a
  omega

-- Least potential, constructed from the model rather than supplied credits.
theorem sharpPotential (k : cap E s B) :
    ∃ v, price E s v ∧ ∀ t, reach E s t → exactAt E t (v t) := by
  classical
  have sel (t) : ∃ n, reach E s t → exactAt E t n := by
    by_cases e : reach E s t
    · obtain ⟨d,w⟩ := e
      have m : cap E t B := by
        intro c y p
        have := k _ _ (cat E w p)
        omega
      obtain ⟨n,h⟩ := attainable E m
      exact ⟨n,fun _ => h⟩
    exact ⟨0,fun j => False.elim (e j)⟩
  let v := fun t => Classical.choose (sel t)
  have best (t) : reach E s t → exactAt E t (v t) := Classical.choose_spec (sel t)
  refine ⟨v,?_,best⟩
  intro u e c t h
  obtain ⟨z,q⟩ := (best t (next E e h)).2
  exact (best u e).1 _ z (.step h q)

theorem capIff (s : S) (B : Nat) :
    cap E s B ↔ ∃ v, price E s v ∧ v s≤B := by
  constructor
  · intro t
    obtain ⟨v,p,g⟩ := sharpPotential E t
    obtain ⟨z,l⟩ := (g s ⟨_,.nil s⟩).2
    exact ⟨v,p,t _ z l⟩
  rintro ⟨v,h,k⟩ c y q
  exact Nat.le_trans (sound E h c y q) k

theorem finiteIff (s : S) :
    (∃ B, cap E s B) ↔ ∃ v, price E s v := by
  constructor
  · rintro ⟨B,k⟩
    obtain ⟨v,p,_⟩ := (capIff ..).mp k
    exact ⟨v,p⟩
  rintro ⟨_,q⟩;exact ⟨_,sound E q⟩

theorem profitableReturn (t : reach E s x) (p : Walk E x a x) (pos : 0<a) :
    ¬∃ B, cap E s B := by
  intro k
  obtain ⟨v,q⟩ := (finiteIff ..).mp k
  have := sumBound E q t p
  omega

-- Acyclic does not imply safe on an infinite state space.
def ladder : Graph Nat := fun x c y => c=1 ∧ y=x+1
theorem climb (x n : Nat) : Walk ladder x n (x+n) := by
  induction n generalizing x with
  | zero => exact .nil _
  | succ n ih =>
    have w := Walk.step (E:=ladder) (x:=x) (y:=x+1) (a:=1) ⟨rfl,rfl⟩ (ih (x+1))
    rw [show 1+n=n+1 by omega,show x+1+n=x+(n+1) by omega] at w
    exact w

theorem noCeiling : ¬∃ B, cap ladder 0 B := by
  rintro ⟨b,h⟩
  have := h _ _ (climb 0 (b+1))
  omega

theorem motion {i j k} (p : Walk ladder i k j) : j=i+k := by
  induction p with
  | nil => rfl
  | step f _ ih => rcases f with ⟨rfl,rfl⟩;omega
end TraceBudget
