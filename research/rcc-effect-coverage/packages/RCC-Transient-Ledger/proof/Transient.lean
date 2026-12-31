import Renewal

/- step x a b y: a independently specified effect units, b recorded
   upper-bound units. One step is one atomic boundary in the model.
   We do not infer a from b. Every finite prefix is an allowable stop. -/
namespace Transient
variable {S : Type}
abbrev Graph (S : Type) := S → Nat → Nat → S → Prop
inductive Walk (g : Graph S) (p : S → Prop) : S → S → Nat → Nat → Nat → Prop where
  | nil (x : S) (ok : p x) : Walk g p x x 0 0 0
  | step {x y z : S} {a b u v n : Nat} (ok : p x) (edge : g x a b y)
      (tail : Walk g p y z u v n) : Walk g p x z (a+u) (b+v) (n+1)

abbrev Run (g : Graph S) := Walk g (fun _ => True)
variable {g : Graph S} {p : S → Prop} {x y z : S} {a b n c d m : Nat}

theorem origin (w : Walk g p x y a b n) : p x := by
  cases w with
  | nil _ h => exact h
  | step h _ _ => exact h

theorem widen (w : Walk g p x y a b n) {q : S → Prop}
    (h : ∀ i, p i → q i) : Walk g q x y a b n := by
  induction w with
  | nil x k => exact .nil x (h x k)
  | step k e _ ih => exact .step (h _ k) e ih

theorem join (u : Walk g p x y a b n) (v : Walk g p y z c d m) :
    Walk g p x z (a+c) (b+d) (n+m) := by
  induction u with
  | nil => simpa using v
  | step k e _ ih =>
    rw [Nat.add_assoc, Nat.add_assoc, Nat.succ_add]
    exact .step k e (ih v)

theorem one (h : g x a b y) : Run g x y a b 1 := by
  simpa using Walk.step (p:=fun _ => True) trivial h (.nil y trivial)

def Reach (g : Graph S) (r y : S) := ∃ a b n, Run g r y a b n
theorem atRoot (g : Graph S) (r : S) : Reach g r r := ⟨0,0,0,.nil _ trivial⟩
theorem reachStep {r : S} (u : Reach g r x) (e : g x a b y) : Reach g r y := by
  obtain ⟨_,_,_,w⟩ := u
  exact ⟨_,_,_,join w (one e)⟩

def Bounded (g : Graph S) (r : S) (k : Nat) :=
  ∀ z u v i, Run g r z u v i → u ≤ k+v

def Charges (g : Graph S) (r : S) (f : S → Nat) :=
  ∀ i j u v, Reach g r i → g i u v j → u + f j ≤ v + f i

theorem pay {r : S} {f : S → Nat} (h : Charges g r f) (start : Reach g r x)
    (w : Run g x y a b n) : a+f y ≤ b+f x := by
  induction w with
  | nil => simp
  | step _ e _ ih =>
    have l := h _ _ _ _ start e
    have k := ih (reachStep start e)
    omega

theorem leastNat (P : Nat → Prop) (found : ∃ j, P j) :
    ∃ j, P j ∧ ∀ i, P i → j≤i := by
  obtain ⟨v,w⟩ := found
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases has : ∃ i, i<v ∧ P i
    · obtain ⟨i,t,u⟩ := has
      exact ih i t u
    exact ⟨v,w,fun i t => Nat.le_of_not_lt (fun l => has ⟨i,l,t⟩)⟩

-- Every reachable suffix has a finite reserve if the root is bounded.
-- Choosing the smallest such reserve produces a certificate on edges.
theorem potential (g : Graph S) (r : S) (k : Nat) :
    Bounded g r k ↔ ∃ f : S → Nat, f r≤k ∧ Charges g r f := by
  constructor
  · intro bound
    have get : ∀ x, ∃ t, (Reach g r x → Bounded g x t) ∧
        (∀ i, Bounded g x i → t≤i) := by
      intro x
      by_cases h : Reach g r x
      · obtain ⟨a,b,n,w⟩ := h
        have valid : Bounded g x (k+b) := by
          intro y u v i p
          have g1 := bound y _ _ _ (join w p)
          omega
        obtain ⟨j,jp,jl⟩ := leastNat (Bounded g x) ⟨_,valid⟩
        exact ⟨j,fun _ => jp,jl⟩
      exact ⟨0,fun t => (h t).elim,fun _ _ => Nat.zero_le _⟩
    let f := fun x => Classical.choose (get x)
    have spec := fun x => Classical.choose_spec (get x)
    refine ⟨f,(spec r).2 k bound,?_⟩
    intro x y a b hx e
    have d : Bounded g x (f x) := (spec x).1 hx
    have short := d _ _ _ _ (one e)
    have tail : Bounded g y (f x+b-a) := by
      intro z u v i w
      have whole := d _ _ _ _ (.step trivial e w)
      omega
    have q : f y ≤ f x+b-a := (spec y).2 _ tail
    omega
  rintro ⟨f,t,h⟩ z u v i w
  have c := pay h (atRoot g r) w
  omega

def Balanced (g : Graph S) (r : S) :=
  ∀ x a b n, Reach g r x → Run g x x a b n → a ≤ b

theorem required (g : Graph S) (r : S) (k : Nat) (b : Bounded g r k) :
    Balanced g r := by
  obtain ⟨_,_,h⟩ := (potential g r k).mp b
  intro x i j n p w
  have k := pay h p w
  omega
end Transient
