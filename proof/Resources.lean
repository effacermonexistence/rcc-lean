import Stress
namespace Cross.Cost
open Endo Endo.Robust Endo.Change Endo.Sensors Endo.Example Mutable
variable {X A : Type} (I : Relay.Channel X) (F : Relay.Actuator A) (r : X → A)
def wired (s : Nat) : Interface Nat X A (Nat × Nat) :=
  ⟨fun _ => ⟨fun _ _ => I,fun _ _ => F,fun _ _ => True,fun _ _ => True⟩,
   Design.sensors s,fun _ => Explicit.majority,fun _ => r⟩
def spec (c H : Nat) (T : Nat → Nat) : Spec := ⟨3,by decide,c,H,T⟩

theorem nested (s : Nat) : Nested (wired I F r s).plant (wired I F r s).data :=
  ⟨fun _ _ _ _ _ => id,fun _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id,
   fun _ _ _ _ _ _ _ => id,(Design.nested s).labels⟩

theorem separation (s c H T) :
    blind Design.family (wired I F r s) (spec c H T) Stress.view ↔
    Relay.faithful I F r ∧ c=0 ∧ 12≤s ∧ ∀ g,7*g+4≤T g := by
  rw [observationIff _ _ _ _ (nested I F r s),←Stress.uniform,
     observationIff _ _ _ _ (Design.nested s)]
  constructor
  · rintro ⟨W,h,b,z⟩
    obtain ⟨_,_,_,_,_,_,_,f⟩ := b _ _ h
    refine ⟨f,?_,W,h,?_,z⟩
    · have hard (i) : ∃ v,W i v ∧ 2*i≤v := by
        induction i with
        | zero => exact ⟨_,h,Nat.zero_le _⟩
        | succ i ih =>
          obtain ⟨v,w,l⟩ := ih
          obtain ⟨q,k⟩ := z ()
          exact ⟨_,k i v w rfl true,by change 2*(i+1)≤v+1+1+q.toNat;omega⟩
      obtain ⟨v,a,l⟩ := hard H
      obtain ⟨k,u,_,_,_,m,_⟩ := b H v a
      have := (bound v k).mp u
      change c*(3*(k+1))≤H at m
      by_cases e : c=0
      · exact e
      have j := Nat.mul_le_mul_right (3*(k+1)) (show 1≤c by omega)
      rw [Nat.one_mul] at j;omega
    intro g v a
    obtain ⟨k,l,t,_,_,_,u,_⟩ := b g v a
    exact ⟨k,l,t,trivial,trivial,by simp [Stress.budget],u,fun _ _ x _ y => Eq.trans y x⟩
  rintro ⟨f,rfl,W,h,b,z⟩
  refine ⟨W,h,?_,z⟩
  intro g v a
  obtain ⟨k,l,t,_,_,_,u,_⟩ := b g v a
  exact ⟨k,l,t,trivial,trivial,by simp [spec],u,f⟩

-- Binary count channels; arbitrary subsets of positions can err up to
-- each cap. Charge only the named human channel and actuation banks.
def buys (s c H T f e ci ca fixedCost limit) :=
  ∃ n m a r,ci*n+ca*m+fixedCost≤limit ∧
    blind Design.family (wired (Relay.votes n f) (Relay.bank m e a) r s)
      (spec c H T) Stress.view
theorem jointPrice (s c H T f e ci ca fixedCost limit) :
    buys s c H T f e ci ca fixedCost limit ↔
    ci*(2*f+1)+ca*(2*e+1)+fixedCost≤limit ∧ c=0 ∧ 12≤s ∧ ∀ g,7*g+4≤T g := by
  rw [←Relay.price]
  constructor
  · rintro ⟨n,m,a,q,b,h⟩
    obtain ⟨p,u⟩ := (separation _ _ _ _ _ _ _).mp h
    exact ⟨⟨n,m,⟨a,q,(Relay.oneTick _ _ _).mpr p⟩,b⟩,u⟩
  rintro ⟨⟨n,m,⟨a,q,p⟩,b⟩,u⟩
  exact ⟨n,m,a,q,b,(separation _ _ _ _ _ _ _).mpr ⟨(Relay.oneTick _ _ _).mp p,u⟩⟩

theorem test :
    buys 12 0 0 Design.finish 1 1 1 1 0 6 ∧
    ¬buys 12 0 0 Design.finish 1 1 1 1 0 5 ∧
    buys 12 0 0 Design.finish 1 1 0 0 0 0 ∧
    ¬buys 12 1 1000000 Design.finish 1 1 0 0 0 0 := by
  rw [jointPrice,jointPrice,jointPrice,jointPrice]
  exact ⟨⟨by decide,rfl,by decide,fun _ => Nat.le_refl _⟩,
    fun a => (by decide : ¬1*(2*1+1)+1*(2*1+1)+0≤5) a.1,
    ⟨by decide,rfl,by decide,fun _ => Nat.le_refl _⟩,fun a => Nat.noConfusion a.2.1⟩

-- One jointly allowed observation for opposite instructions defeats
-- even perfect individual reconstruction on other branches.
theorem commonFailure {x} (a : I.R false x) (b : I.R true x) (s c H T) :
    ¬blind Design.family (wired I F r s) (spec c H T) Stress.view := by
  intro h
  have u := ((separation _ _ _ _ _ _ _).mp h).1
  obtain ⟨y,l⟩ := F.live (r x)
  exact Bool.false_ne_true ((u _ _ a y l).symm.trans (u _ _ b y l))
end Cross.Cost
