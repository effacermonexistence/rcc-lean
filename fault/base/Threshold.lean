import Sensors
namespace Endo.Example
open Drift Deploy Sensors Change

def law : Params := ⟨0,1,1,4,by decide⟩
def isolated : Params := ⟨0,1,0,4,by decide⟩
def saturated : Params := ⟨0,1,1,3,by decide⟩

theorem tenth :
    (∃ p : Policy 3,achieves law.rule p 40 10) ∧
    ¬(∃ p : Policy 3,achieves law.rule p 39 10) ∧
    (∃ p : Policy 3,achieves isolated.rule p 19 10) ∧
    ¬(∃ p : Policy 3,achieves isolated.rule p 18 10) := by
  rw [law.time (by decide : 0<3) 9,law.time (by decide : 0<3) 9,
    isolated.time (by decide : 0<3) 9,isolated.time (by decide : 0<3) 9]
  decide

theorem stall (p : Policy 3) : ∃ x,legal saturated.rule p x ∧ ∀ t,wins p x t=0 :=
  saturated.blackout (by decide) (by decide) p

def versions : Graph Nat where
  root := 0
  edge := fun v w => w=v+1
  cap := law.rule.cap
  aging := fun _ {_ _} h => law.rule.mono (Nat.le_refl _) h
  carries := by
    intro v w h m
    subst w;exact law.rule.mono (Nat.le_succ _) (Nat.le_refl _)

theorem identityRoute {f} (a : route versions f) : ∀ n,f n=n := by
  intro n;induction n with
  | zero => exact a.1
  | succ n ih => exact (show f (n+1)=f n+1 from a.2 n).trans (congrArg Nat.succ ih)
theorem bound (g k) : blocked versions 3 g k ↔ g≤k := by
  change barrier law.rule 3 g k ↔ _
  rw [law.test (by decide : 0<law.net 3)]
  simp [Params.indexAt,Params.net,law]

def clear : Relay.Channel Bool := ⟨fun b z => z=b,fun _ => ⟨_,rfl⟩⟩
def direct : Relay.Actuator Bool := ⟨fun a y => y=a,fun _ => ⟨_,rfl⟩⟩
def machine (_v : Nat) : Plant Bool Bool :=
  ⟨fun _ _ => clear,fun _ _ => direct,fun _ _ => True,fun _ _ => True⟩
def countVotes (n e : Nat) : Relay.Channel (Nat × Nat) where
  R b z := z.1=n ∧ (Relay.votes n e).R b z.2
  live := by
    intro b
    obtain ⟨x,k⟩ := (Relay.votes n e).live b
    exact ⟨(n,x),rfl,k⟩
def voters (s : Nat) : Feedback Nat (Nat × Nat) := fun v _ m => countVotes (7+s*v) m
def dates (g : Nat) := 4*(g+1)
theorem nested (s) : Nested machine (voters s) := by
  refine ⟨fun _ _ _ _ _ => id,fun _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id,
    fun _ _ _ _ _ _ _ => id,?_⟩
  rintro v g m n l b x ⟨a,u,k⟩
  refine ⟨a,u,?_⟩
  cases b <;> exact Nat.le_trans k l

theorem slope (s c H : Nat) :
    certified versions machine (voters s) c H dates 3 ↔ 6≤s ∧ c=0 := by
  rw [integrated _ _ _ _ _ _ (by decide : 0<3) (nested s)]
  constructor
  · rintro ⟨f,k,h,_,sep,u⟩
    have e : ∀ g,g≤k g := by
      intro g
      have t := (u g).1
      rw [identityRoute h g] at t;exact (bound _ _).mp t
    have enough : 2*(3*(k 1+1))+1 ≤ 7+s*f 1 := by
      apply (Relay.exactVotes _ _).mp
      intro x a b
      exact sep 1 1 (7+s*f 1,x) ⟨rfl,a⟩ ⟨rfl,b⟩
    rw [identityRoute h 1,Nat.mul_one] at enough
    constructor
    · have := e 1;omega
    by_cases z : c=0
    · exact z
    have l := (u H).2.2.2.2
    have w := Nat.mul_le_mul_right (3*(k H+1)) (show 1≤c by omega)
    have := e H;rw [Nat.one_mul] at w;omega
  rintro ⟨h,rfl⟩
  refine ⟨id,id,⟨rfl,fun _ => rfl⟩,?_,?_,?_⟩
  · exact fun z => ⟨z,by rintro _ _ rfl _ rfl;rfl⟩
  · rintro i j ⟨n,y⟩ ⟨a,l,b⟩ ⟨e,w,z⟩
    change n=7+s*i at a
    change n=7+s*j at e
    change y≤3*(i+1) at b
    change 7+s*j-y≤3*(j+1) at z
    have := Nat.mul_le_mul_right i h
    have := Nat.mul_le_mul_right j h
    omega
  intro g
  refine ⟨(bound _ _).mpr (Nat.le_refl _),?_,trivial,trivial,?_⟩
  · simp only [id,dates];omega
  simp
end Endo.Example
