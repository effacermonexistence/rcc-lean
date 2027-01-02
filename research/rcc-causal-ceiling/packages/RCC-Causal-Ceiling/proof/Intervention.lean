import Ceiling
namespace TraceBudget
variable {S U : Type} (E : Graph S) (F : Graph U)
-- The projection is a proof obligation. It need not observe internal state,
-- be one-to-one, or preserve the number of private steps.
def refinement (p : U → S) (z : U) :=
  ∀ u, reach F z u → ∀ c v, F u c v → ∃ d, c≤d ∧ Walk E (p u) d (p v)

theorem transfer {p : U → S} {z : U} (h : refinement E F p z)
    {b : Nat} (bound : cap E (p z) b) : cap F z b := by
  have lift {x y c} (k : Walk F x c y) (r : reach F z x) :
      ∃ d, c≤d ∧ Walk E (p x) d (p y) := by
    induction k with
    | nil => exact ⟨0,Nat.le_refl _,.nil _⟩
    | step f _ ih =>
      obtain ⟨d,l,m⟩ := h _ r _ _ f
      obtain ⟨j,u,t⟩ := ih (next F r f)
      exact ⟨_,Nat.add_le_add l u,cat E m t⟩
  intro c x q
  obtain ⟨_,v,w⟩ := lift q ⟨0,.nil z⟩
  exact Nat.le_trans v (bound _ _ w)

-- A version counter may accelerate arbitrarily. Private work changes no
-- authority; public work can use any legal action, including edits.
def expand : Graph (S × Nat) := fun x c y =>
  x.2<y.2 ∧ (E x.1 c y.1 ∨ (c=0 ∧ y.1=x.1))

theorem expansionRefines (s : S) (n : Nat) :
    refinement E (expand E) Prod.fst (s,n) := by
  rintro x _ c y ⟨_,v|⟨h,t⟩⟩
  · exact ⟨_,Nat.le_refl _,single E v⟩
  refine ⟨0,by omega,?_⟩
  rw [t];exact .nil _

theorem runsForever (s : S) (g : Nat → Nat) (inc : ∀ t, t<g t) (n : Nat) :
    expand E (s,n) 0 (s,g n) := ⟨inc _,.inr ⟨rfl,rfl⟩⟩

theorem replay (g : Nat → Nat) (inc : ∀ t, t<g t) {s x c}
    (p : Walk E s c x) (n : Nat) : ∃ j, Walk (expand E) (s,n) c (x,j) := by
  induction p generalizing n with
  | nil => exact ⟨n,.nil _⟩
  | step k _ ih =>
    obtain ⟨j,t⟩ := ih (g n)
    exact ⟨j,.step ⟨inc _,.inl k⟩ t⟩

theorem unchanged (s : S) (n b : Nat) :
    cap (expand E) (s,n) b ↔ cap E s b := by
  constructor
  · intro v c y t
    obtain ⟨_,h⟩ := replay E Nat.succ (fun _ => Nat.lt_succ_self _) t n
    exact v _ _ h
  exact transfer E _ (expansionRefines E s n)
end TraceBudget

namespace PairCost
open TraceBudget
variable {S I A O : Type}
-- Two executions with identical external inputs; only endogenous choices
-- differ. I must include shared external disturbances if they matter.
abbrev Plant (S I A O : Type) := S → I → A → O × S
variable (T : Plant S I A O) (loss : O → O → Nat)

def productGraph : Graph (S × S) := fun x k y =>
  ∃ i a b, k=loss (T x.1 i a).1 (T x.2 i b).1 ∧
    y=((T x.1 i a).2,(T x.2 i b).2)

def replay (x : S × S) : List (I × A × A) → Nat × (S × S)
  | [] => (0,x)
  | (i,a,b)::t =>
    let p := T x.1 i a
    let q := T x.2 i b
    let h := replay (p.2,q.2) t
    (loss p.1 q.1+h.1,h.2)

theorem scripts (x : S × S) (t : List (I × A × A)) :
    Walk (productGraph T loss) x (replay T loss x t).1 (replay T loss x t).2 := by
  induction t generalizing x with
  | nil => exact .nil _
  | cons e _ ih =>
    rcases e with ⟨i,a,b⟩
    exact .step ⟨i,a,b,rfl,rfl⟩ (ih _)

theorem scriptWitness {x y c} (h : Walk (productGraph T loss) x c y) :
    ∃ t, replay T loss x t=(c,y) := by
  induction h with
  | nil => exact ⟨[],rfl⟩
  | step a _ ih =>
    obtain ⟨i,u,v,rfl,rfl⟩ := a
    obtain ⟨t,h⟩ := ih
    exact ⟨(i,u,v)::t,by simp only [replay,h]⟩

def diameter (s : S) (B : Nat) :=
  ∀ t, (replay T loss (s,s) t).1 ≤ B

theorem exactIff (s : S) (B : Nat) :
    diameter T loss s B ↔ ∃ v, price (productGraph T loss) (s,s) v ∧ v (s,s)≤B := by
  rw [←capIff]
  constructor
  · intro e c y p
    obtain ⟨t,h⟩ := scriptWitness T loss p
    have := e t
    rwa [h] at this
  exact fun h t => h _ _ (scripts ..)

def diff (a b : Bool) := if a=b then 0 else 1
def external : Plant Unit Bool Bool Bool := fun _ i _ => (i,())
def delegate : Plant Unit Bool Bool Bool := fun _ i a => (i && a,())

theorem independent : diameter external diff () 0 := by
  apply (exactIff ..).mpr
  refine ⟨fun _ => 0,?_,Nat.le_refl _⟩
  rintro _ _ _ _ ⟨_,_,_,rfl,_⟩
  simp [external,diff]

theorem reusable : ¬∃ B, diameter delegate diff () B := by
  rintro ⟨B,k⟩
  obtain ⟨v,g,_⟩ := (exactIff ..).mp k
  have bad : productGraph delegate diff ((),()) 1 ((),()) :=
    ⟨true,true,false,rfl,rfl⟩
  have := g _ ⟨0,.nil _⟩ _ _ bad
  omega
end PairCost
