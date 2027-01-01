import Tables
namespace IS.Core
variable {S I : Type} (c : Core S I)

-- A directed edge encodes what changes are physically / logically
-- available. No edge is granted merely because the rank is larger.
def walk (R : S → S → Prop) (x : S) :=
  ∃ f : Nat → S, f 0=x ∧ ∀ n, R (f n) (f (n+1)) ∧ c.better (f n) (f (n+1))

theorem progress {f : Nat → S} (h : ∀ n, c.better (f n) (f (n+1))) (n : Nat) :
    c.rank (f 0)+n ≤ c.rank (f n) ∧ c.faithful (f 0) (f n) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,rfl⟩
  | succ n ih =>
    exact ⟨Nat.lt_of_le_of_lt ih.1 (h n).1,Eq.trans ih.2 (h n).2⟩

theorem regionIff (R : S → S → Prop) (x : S) :
    c.walk R x ↔ ∃ X : S → Prop, X x ∧
      ∀ a, X a → ∃ b, X b ∧ R a b ∧ c.better a b := by
  constructor
  · rintro ⟨f,e,h⟩
    refine ⟨fun s => ∃ n, f n=s,⟨0,e⟩,?_⟩
    rintro _ ⟨n,rfl⟩
    exact ⟨f (n+1),⟨n+1,rfl⟩,h n⟩
  rintro ⟨X,init,closed⟩
  let a : {z // X z} := ⟨x,init⟩
  let next := fun z : {z // X z} => (⟨Classical.choose (closed z z.2),
    (Classical.choose_spec (closed z z.2)).1⟩ : {z // X z})
  let path : Nat → {z // X z} := Nat.rec a (fun _ z => next z)
  exact ⟨fun n => (path n).1,rfl,fun n => (Classical.choose_spec (closed _ (path n).2)).2⟩

def rich (x : S) := ∀ M, ∃ y, c.faithful x y ∧ M<c.rank y

theorem necessary {R : S → S → Prop} {x : S} (h : c.walk R x) : c.rich x := by
  obtain ⟨f,rfl,e⟩ := h
  intro M
  obtain ⟨v,u⟩ := c.progress (fun n => (e n).2) (M+1)
  exact ⟨_,u,by omega⟩

theorem freeIff (x : S) : c.walk (fun _ _ => True) x ↔ c.rich x := by
  refine ⟨fun h => c.necessary h,?_⟩
  intro h
  apply (c.regionIff ..).mpr
  refine ⟨c.faithful x,rfl,?_⟩
  intro a u
  obtain ⟨b,v,k⟩ := h (c.rank a)
  exact ⟨b,v,trivial,k,Eq.trans (Eq.symm u) v⟩

-- A branch of every finite length, none infinite. No finite
-- branching assumption: initially choose a finite remaining budget.
abbrev Fork := Nat × Nat
def fork : Core Fork Unit :=
  ⟨fun x _ => x,fun _ => IW.Identity.mark true,Prod.fst⟩
def edge (x y : Fork) :=
  y.1=x.1+1 ∧ (x.1=0 ∨ y.2<x.2)
def arm (k n : Nat) : Fork := (n,k-n)

theorem finitePaths (k : Nat) :
    ∃ f : Nat → Fork, f 0=(0,0) ∧
      ∀ n, n<k → edge (f n) (f (n+1)) ∧ fork.better (f n) (f (n+1)) := by
  refine ⟨fun n => if n=0 then (0,0) else arm k n,rfl,?_⟩
  intro n l
  have eq : ∀ a b, fork.faithful a b := by
    intro a b
    apply funext
    intro u
    rfl
  have ee : edge (if n=0 then (0,0) else arm k n)
      (if n+1=0 then (0,0) else arm k (n+1)) := by
    cases n <;> simp [arm,edge] <;> omega
  exact ⟨ee,by exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) ee.1.symm,eq _ _⟩

theorem noInfinite : ¬fork.walk edge (0,0) := by
  rintro ⟨f,e,h⟩
  have first (n) : (f n).1=n := by
    induction n with
    | zero => rw [e]
    | succ n ih => exact (h n).1.1.trans (congrArg Nat.succ ih)
  have bound (n) : (f (n+1)).2+n≤(f 1).2 := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have z := (h (n+1)).1.2
      rw [first] at z;omega
  have := bound ((f 1).2+1)
  omega

theorem unrestrictedButBlocked :
    fork.walk (fun _ _ => True) (0,0) ∧ ¬fork.walk edge (0,0) := by
  refine ⟨(fork.freeIff ..).mpr ?_,noInfinite⟩
  exact fun M => ⟨(M+1,0),rfl,Nat.lt_succ_self M⟩
end IS.Core
