import Menu
namespace Adaptive
open DesignCuts
variable {X O : Type}

-- A public binary decision can change the possible next states AND reports.
-- Safety, nonblocking, and universal continuations are separate conditions.
structure Step (X O : Type) where
  safe : X → Bool → Prop
  move : X → Bool → O → X → Prop

def valid (g : Step X O) (a : Bool) (x : X) :=
  g.safe x a ∧ ∃ o y,g.move x a o y
def child (g : Step X O) (A : X → Prop) (a : Bool) (o : O) :=
  fun y => ∃ x,A x ∧ g.move x a o y

-- A setup can be used at a leaf; the physical prefix and all public
-- counters must be represented in the state. One common leaf contract.
def ok (g : Step X O) (P : (X → Prop) → Prop) :
    Nat → (X → Prop) → Prop
  | 0,A => P A
  | k+1,A => ∃ a,(∀ x,A x → valid g a x) ∧ ∀ o,ok g P k (child g A a o)

def Core (P : (X → Prop) → Prop) (r : Nat) :=
  ∀ A,¬P A → ∃ l : List X,l.length≤r ∧ (∀ x,x∈l → A x) ∧
    ∀ B,(∀ x,x∈l → B x) → ¬P B

theorem leaf (d : Setup X) : Core (passes d) 2 := by
  classical
  intro A u
  by_cases full : ∃ x,A x
  · have v : ∃ x y,A x ∧ A y ∧ ¬passes d (two x y) := by
      apply Classical.byContradiction
      exact fun h => u ((small d A full).mpr (fun x y a b =>
        Classical.byContradiction (fun e => h ⟨x,y,a,b,e⟩)))
    obtain ⟨x,y,p,q,h⟩ := v
    refine ⟨[x,y],by simp,by simp [p,q],?_⟩
    intro B c t
    have i := c x (by simp)
    exact h ((small d B ⟨x,i⟩).mp t x y i (c _ (by simp)))
  have ha : ¬d.allowed := by
    intro h
    apply u
    rw [passes,FiveRates.twoWitness _ _ _ d.mono]
    exact ⟨h,fun z => False.elim (full ⟨_,z.property⟩),
      fun z => False.elim (full ⟨_,z.property⟩)⟩
  exact ⟨[],by simp,by simp,fun _ _ p => ha p.1⟩

theorem lift (g : Step X O) (A : X → Prop) (a : Bool) (o : O)
    (l : List X) (h : ∀ y,y∈l → child g A a o y) :
    ∃ m : List X,m.length=l.length ∧ (∀ x,x∈m → A x) ∧
      ∀ B : X → Prop,(∀ x,x∈m → B x) → ∀ y,y∈l → child g B a o y := by
  induction l with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons y l ih =>
    obtain ⟨x,p,e⟩ := h y (by simp)
    obtain ⟨m,u,v,w⟩ := ih (fun t b => h t (by simp [b]))
    refine ⟨x::m,by simp [u],?_,?_⟩
    · intro t r;rcases List.mem_cons.mp r with rfl|z
      · exact p
      exact v _ z
    intro B b z r
    rcases List.mem_cons.mp r with rfl|t
    · exact ⟨x,b x (by simp),e⟩
    exact w B (fun j k => b j (by simp [k])) _ t

def tries (g : Step X O) (P : (X → Prop) → Prop) (a : Bool) (A : X → Prop) :=
  (∀ x,A x → valid g a x) ∧ ∀ o,P (child g A a o)
theorem one (g : Step X O) {P : (X → Prop) → Prop} {r : Nat} (hr : 0<r)
    (k : Core P r) (a : Bool) : Core (tries g P a) r := by
  classical
  intro A e
  by_cases h : ∀ x,A x → valid g a x
  · have t : ∃ o,¬P (child g A a o) :=
      Classical.byContradiction (fun n => e ⟨h,fun o =>
        Classical.byContradiction (fun j => n ⟨o,j⟩)⟩)
    obtain ⟨o,t⟩ := t
    obtain ⟨l,u,v,w⟩ := k _ t
    obtain ⟨m,j,r,s⟩ := lift g A a o l v
    exact ⟨m,by omega,r,fun B b p => w _ (s B b) (p.2 o)⟩
  have t : ∃ x,A x ∧ ¬valid g a x := Classical.byContradiction (fun n =>
    h (fun x b => Classical.byContradiction (fun j => n ⟨x,b,j⟩)))
  obtain ⟨x,b,t⟩ := t
  exact ⟨[x],hr,by simp [b],fun B w u => t (u.1 x (w x (by simp)))⟩

theorem binary (g : Step X O) {P : (X → Prop) → Prop} {r : Nat} (hr : 0<r)
    (k : Core P r) (n : Nat) : Core (ok g P n) (2^n*r) := by
  induction n with
  | zero => simpa [ok] using k
  | succ n ih =>
    intro A e
    have f (a : Bool) : ¬tries g (ok g P n) a A := fun t => e ⟨a,t⟩
    have z : 0<2^n*r := Nat.mul_pos (Nat.pow_pos (by decide)) hr
    obtain ⟨l,u,v,w⟩ := one g z ih false A (f false)
    obtain ⟨m,i,j,b⟩ := one g z ih true A (f true)
    refine ⟨l++m,?_,?_,?_⟩
    · rw [List.length_append,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc];omega
    · intro x t
      exact (List.mem_append.mp t).elim (v x) (j x)
    rintro B h ⟨a,t⟩
    cases a
    · exact w B (fun x s => h x (List.mem_append.mpr (.inl s))) t
    exact b B (fun x s => h x (List.mem_append.mpr (.inr s))) t

theorem bound (g : Step X O) (d : Setup X) (n : Nat) :
    Core (ok g (passes d) n) (2^(n+1)) := by
  rw [Nat.pow_succ]
  exact binary g (by decide) (leaf d) n
end Adaptive
