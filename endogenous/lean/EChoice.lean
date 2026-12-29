import ECoherent
namespace RCC17.Game
/- S is the information state, not the hidden true world. The move includes
   the checker and proposal. feasible enforces resource and trust obligations;
   succ contains every reachable new information state. -/
structure Model (S A : Type) where
  feasible : S → A → Prop
  succ : S → A → S → Prop

variable {S A : Type} (G : Model S A)

def Good (p : S → Prop) (s : S) (a : A) :=
  G.feasible s a ∧ (∃ t, G.succ s a t) ∧ ∀ t, G.succ s a t → p t

def viable : Nat → S → Prop
  | 0,_ => True
  | n+1,s => ∃ a, Good G (viable n) s a

def Forever (s : S) :=
  ∃ p : S → Prop, p s ∧ ∀ x, p x → ∃ a, Good G p x a

theorem shorter (n h : Nat) (x : S) (le : n ≤ h) :
    viable G h x → viable G n x := by
  induction n generalizing h x with
  | zero => exact fun _ => trivial
  | succ n ih =>
    cases h with
    | zero => omega
    | succ h =>
      rintro ⟨a,e,r,g⟩
      exact ⟨a,e,r,fun t p => ih h t (by omega) (g t p)⟩

theorem policy (s : S) :
    Forever G s ↔ ∃ (p : S → Prop) (f : (x : S) → p x → A),
      p s ∧ ∀ x hx, Good G p x (f x hx) := by
  constructor
  · rintro ⟨p,h,t⟩
    exact ⟨p,fun x hx => Classical.choose (t x hx),h,fun x hx => Classical.choose_spec (t x hx)⟩
  · rintro ⟨p,f,h,t⟩
    exact ⟨p,h,fun x hx => ⟨f _ hx,t _ _⟩⟩

theorem allHorizons (s : S) (inf : Forever G s) : ∀ h, viable G h s := by
  obtain ⟨p,h,g⟩ := inf
  intro n
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,f,r,q⟩ := g _ h
    exact ⟨a,f,r,fun t e => ih t (q t e)⟩

theorem finiteMenu {m : Nat} (F : Model S (Fin m)) (s : S) :
    Forever F s ↔ ∀ n, viable F n s := by
  refine ⟨allHorizons _ _,fun hs => ⟨fun x => ∀ h, viable F h x,hs,?_⟩⟩
  intro x hx
  have down (a n h) (le : n≤h) (u : Good F (viable F h) x a) :
      Good F (viable F n) x a :=
    ⟨u.1,u.2.1,fun t e => shorter F _ _ t le (u.2.2 t e)⟩
  obtain ⟨a,r⟩ := commonChoice (fun a n => Good F (viable F n) x a)
    down (fun i => hx (i+1))
  exact ⟨a,(r 0).1,(r 0).2.1,fun t e i => (r i).2.2 t e⟩

/- A budget can be picked only at the first installation. After that it
   is consumed. A finite certificate for every horizon is not a policy. -/
def clock : Model (Option Nat) Nat where
  feasible x _ := x ≠ some 0
  succ x a y := y = some (match x with | none => a | some n => n-1)

theorem fuel (n j : Nat) : viable clock n (some j) ↔ n ≤ j := by
  induction n generalizing j with
  | zero => simp [viable]
  | succ n ih =>
    constructor
    · rintro ⟨_,ok,_,p⟩
      have e := (ih (j-1)).mp (p _ rfl)
      have a : j ≠ 0 := fun l => ok (congrArg some l)
      omega
    · intro h
      refine ⟨0,by simp [clock,show j≠0 by omega],⟨_,rfl⟩,?_⟩
      intro t e
      change t=some (j-1) at e
      subst t
      exact (ih _).mpr (by omega)

theorem noCompactMenu : (∀ n, viable clock n none) ∧ ¬Forever clock none := by
  constructor
  · intro n
    cases n with
    | zero => trivial
    | succ n =>
      refine ⟨n,by simp [clock],⟨_,rfl⟩,?_⟩
      intro t e
      change t=some n at e
      subst t
      exact (fuel _ _).mpr (Nat.le_refl _)
  · rintro ⟨p,h,g⟩
    obtain ⟨a,_,_,r⟩ := g none h
    have q : Forever clock (some a) := ⟨p,r _ rfl,g⟩
    exact Nat.not_succ_le_self _ ((fuel _ _).mp (allHorizons _ _ q (a+1)))

def known (tasks index : Nat) := index < tasks
def growth (x y : Nat) := (∀ i, known x i → known y i) ∧ ∃ i, known y i ∧ ¬known x i

def extend : Model Nat Unit where
  feasible n _ := growth n (n+1)
  succ n _ t := t=n+1

theorem autonomous (s : Nat) : Forever extend s := by
  refine ⟨fun _ => True,trivial,fun i _ => ⟨(),?_,⟨_,rfl⟩,fun _ _ => trivial⟩⟩
  change growth i (i+1)
  exact ⟨fun _ p => Nat.lt_succ_of_lt p, i,Nat.lt_succ_self _,Nat.lt_irrefl _⟩

def symmetric (s : Bool) (a : Bool) := a=s

theorem incompatible :
    (∀ s, ∃ a, symmetric s a) ∧ ¬(∃ a, ∀ s, symmetric s a) := by
  refine ⟨fun s => ⟨s,rfl⟩,?_⟩
  rintro ⟨a,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

theorem safeAlternative :
    (∃ a : Option Bool, ∀ s : Bool, a=none ∨ a=some s) ∧
    ¬(∃ a : Bool, ∀ s : Bool, a=s) := ⟨⟨none,fun _ => Or.inl rfl⟩,incompatible.2⟩
end RCC17.Game

#print axioms RCC17.Game.shorter
#print axioms RCC17.Game.policy
#print axioms RCC17.Game.allHorizons
#print axioms RCC17.Game.finiteMenu
#print axioms RCC17.Game.fuel
#print axioms RCC17.Game.noCompactMenu
#print axioms RCC17.Game.autonomous
#print axioms RCC17.Game.incompatible
#print axioms RCC17.Game.safeAlternative
