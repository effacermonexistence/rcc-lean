import ThresholdMenu
namespace Frontiers
open Assurance
variable {W Z : Type}

-- The opponent chooses a compatible state and observation without seeing
-- the private seed. k z of m seeds predict true. Worst-case, not average.
def within (obs : W → Z → Prop) (f : W → Bool) (m r : Nat) :=
  ∃ k : Z → Nat,(∀ z,k z≤m) ∧
   ∀ w z,obs w z → (if f w then m-k z else k z)≤r
theorem minimax (obs : W → Z → Prop) (f : W → Bool) (m r : Nat) :
    within obs f m r ↔ Evidence.recover obs f ∨ (m+1)/2≤r := by
  constructor
  · rintro ⟨k,cap,h⟩
    by_cases t : (m+1)/2≤r
    · exact .inr t
    left
    apply (Evidence.identifiable obs f).mpr
    intro x y z u v
    have a := h x z u
    have b := h y z v
    cases e : f x <;> cases j : f y <;> simp [e,j] at a b <;> first | rfl | omega
  rintro (⟨d,a⟩|b)
  · refine ⟨fun z => if d z then m else 0,fun _ => by dsimp only;split <;> omega,?_⟩
    intro w z e;dsimp only;rw [a _ _ e];cases f w <;> simp
  refine ⟨fun _ => m/2,fun _ => by dsimp only;omega,?_⟩
  intro w z _;dsimp only;split <;> omega

theorem releaseIff (seen : W → Z → Prop) (free : W → Prop) :
    (∃ p : Z → Prop,Consent.sound seen free p ∧ ∀ w z,seen w z → free w → p z) ↔
    ∀ x y z,seen x z → seen y z → free x → free y := by
  constructor
  · rintro ⟨p,h,l⟩ x y z u v e
    exact h y z v (l x z u e)
  intro a
  exact ⟨Consent.grant seen free,Consent.valid seen free,fun w z u k =>
      ⟨⟨w,u⟩,fun y h => a w y z u h k⟩⟩

-- With three labels and an exact-action requirement, any distinct pair already fails.
-- Large local witness sizes alone cannot decide rescue when they overlap.
inductive Point | a | b | c
open Point
def triangle (A : Point → Prop) := ∃ x,∀ y,A y → y=x
theorem everySingleton (x : Point) : triangle (fun y => y=x) :=
  ⟨x,fun _ h => h⟩
theorem triangleFails (code : Point → Word 1) :
    ¬cover triangle (fun _ => True) (one code) := by
  intro good
  have inj (x y) (h : code x 0=code y 0) : x=y := by
    obtain ⟨z,t⟩ := good (code y)
    exact (t x ⟨trivial,0,h⟩).trans (t y ⟨trivial,0,rfl⟩).symm
  have e : code a 0 ≠ code b 0 := fun h => Point.noConfusion (inj _ _ h)
  have f : code b 0 ≠ code c 0 := fun h => Point.noConfusion (inj _ _ h)
  have g : code a 0 ≠ code c 0 := fun h => Point.noConfusion (inj _ _ h)
  cases u : code a 0 <;> cases v : code b 0 <;> cases w : code c 0 <;> simp_all

-- A public reference variable can be a descendant of the attack.
-- An allowed-context fit and the independent pre-intervention anchor differ.
open HistoryLaw
def poisoned (u : Bool × Bool) := xor u.1 u.2
def approved (_ : List (Bool × Bool)) (u : Bool × Bool) := poisoned u
def original (_ : List (Bool × Bool)) (u : Bool × Bool) := u.1
def rewrite : Plant Unit Unit (Bool × Bool) Unit Unit Unit Bool Bool Bool where
  start _ _ := True
  cmd := id
  direct u := some (poisoned u)
  access _ _ := True
  visible _ _ := ()
  healthy _ := True
  step _ u _ _ j o _ := j=poisoned u ∧ o=j
  process _ _ _ _ _ _ _ := True
  spec := ⟨fun _ c o => o=c,fun _ _ _ => (),fun _ _ _ => False⟩
theorem poisonedAnchor :
    serves rewrite id approved ∧ ¬serves rewrite id original := by
  have pass : serves rewrite id approved := by
    rw [removeGhost]
    refine ⟨⟨⟨()⟩,⟨(),(),trivial⟩,fun c => ⟨(c,false),by cases c <;> rfl⟩⟩,
            ⟨?_,?_⟩,?_⟩
    · intro x _ u
      refine ⟨trivial,trivial,fun _ => ⟨_,_,(),rfl,rfl⟩,?_⟩
      intro a j o s t
      exact ⟨trivial,fun _ h => t.1.trans (Option.some.inj h),t.2⟩
    · rintro ⟨f,_,k⟩;obtain ⟨_,_,_,_,_,_,e,_⟩ := k 0;exact e
    rintro _ _ _ ⟨_,_,_,_,_,_,h⟩;exact h.1
  exact ⟨pass,fun p => Bool.noConfusion
    (congrFun (congrFun (unique _ _ pass p) []) (false,true))⟩
end Frontiers
