import Split
import Hybrid
namespace PriceJoint
open Combine RingPrice Panel
open scoped Classical
theorem ring (b h m n : Nat) (pos : 0<n) :
    diagnoses (channel 27) twelve b h m n ↔
    4 ≤ n ∨ (2*b+h+1 ≤ 8 ∧ 2*b+h+1+max (b/2+1) (b+1-(4-h)) ≤ m) := by
  rw [frontier _ _ _ _ _ _ pos (by decide +kernel),exactTwelve]

def total (b h u v B : Nat) :=
  ∃ m n, 0<n ∧ diagnoses (channel 27) twelve b h m n ∧ u*m+v*n ≤ B

theorem ringCost (b h u v B : Nat) :
    total b h u v B ↔ v*4 ≤ B ∨
    (2*b+h+1≤8 ∧ u*(2*b+h+1+max (b/2+1) (b+1-(4-h))) + v ≤ B) := by
  constructor
  · rintro ⟨m,n,p,t,e⟩
    rcases (ring b h m n p).mp t with l|⟨l,a⟩
    · have := Nat.mul_le_mul_left v l;omega
    · have := Nat.mul_le_mul_left u a
      have w := Nat.mul_le_mul_left v p
      simp only [Nat.mul_one] at w
      exact .inr ⟨l,by omega⟩
  · rintro (l|⟨l,g⟩)
    · exact ⟨0,4,by decide,(ring b h 0 4 (by decide)).mpr (.inl (by decide)),by simpa using l⟩
    · exact ⟨_,1,by decide,(ring b h _ 1 (by decide)).mpr (.inr ⟨l,Nat.le_refl _⟩),by simpa using g⟩

-- Irreversible error: a wrong first attempt is unsafe. Same initial
-- execution privilege as a good attempt, but no subsequent repair.
inductive A where | observe | act (b : Bool)
def demo (clean : Bool) : Hybrid.Arena (Bool × Bool) A Bool where
  step x a z y := match a with
    | .observe => y=x ∧ (clean=true → z=x.1)
    | .act _ => y=(x.1,true)
  allowed x a := match a with
    | .observe => True
    | .act b => b=x.1
  safe _ := True
  goal x := x.2=true
  reads a := match a with | .observe => 1 | .act _ => 0
  acts a := match a with | .observe => 0 | .act _ => 1
def init (x : Bool × Bool) := x.2=false

theorem noSubstitute (clean : Bool) (t m n : Nat) (blind : clean=false ∨ m=0) :
    ¬Hybrid.can (demo clean) init t m n := by
  rintro ⟨p,h⟩
  induction t generalizing p m n with
  | zero =>
    cases p with
    | stop => exact Bool.false_ne_true (h (true,false) rfl).2
    | go => exact h (true,false) rfl
  | succ t ih =>
    cases p with
    | stop => exact Bool.false_ne_true (h (true,false) rfl).2
    | go a k =>
      cases a with
      | act b =>
        have u : b=true := (h (true,false) rfl).1.2.1
        have v : b=false := (h (false,false) rfl).1.2.1
        exact Bool.false_ne_true (v.symm.trans u)
      | observe =>
        have l : 1≤m := (h (false,false) rfl).2.1
        have c : clean=false := blind.resolve_right (by omega)
        apply ih (m:=m-1) (n:=n) (.inl c) (k false)
        intro x e
        exact (h x e).2.2.2 false x ⟨rfl,fun u => False.elim (Bool.false_ne_true (c.symm.trans u))⟩

theorem informed : Hybrid.can (demo true) init 2 1 1 := by
  refine ⟨.go .observe (fun z => .go (.act z) (fun _ => .stop)),?_⟩
  intro x _
  refine ⟨⟨trivial,trivial,x.1,x,rfl,fun _ => rfl⟩,Nat.le_refl _,Nat.zero_le _,?_⟩
  rintro z y ⟨rfl,e⟩
  refine ⟨⟨trivial,e rfl,true,(z,true),?_⟩,Nat.zero_le _,Nat.le_refl _,?_⟩
  · rw [e rfl]; rfl
  · intro w u q
    have d : u=(y.1,true) := q
    exact ⟨trivial,congrArg Prod.snd d⟩
end PriceJoint
