import Boxes

namespace Twin
open Relay
variable {J : Type} [Nonempty J] (r : J → Regime) (n m K : Nat)
variable (tag : J → Fin K) (p g : Fin K → Nat → Bool)
-- At every step a regime may be reselected. The outer identity input to
-- Relay is for analysis only; the actual p and g see only label and count.
def command : Channel Bool := ⟨fun b x => x=b,fun _ => ⟨_,rfl⟩⟩
def response : Actuator Bool where
  R b y := ∃ i x, (counts n (r i).info).R b x ∧
    (output m (r i).act (g (tag i))).R (p (tag i) x) y
  live b := by
    obtain ⟨i⟩ := (inferInstance : Nonempty J)
    obtain ⟨x,a⟩ := (counts n (r i).info).live b
    obtain ⟨y,h⟩ := (output m (r i).act (g (tag i))).live (p (tag i) x)
    exact ⟨y,i,x,a,h⟩

def switched := plant command (response r n m K tag p g)
theorem switching :
    (switched r n m K tag p g).Wins id ↔
      ∀ i, works (r i) n m (p (tag i)) (g (tag i)) := by
  unfold switched
  rw [oneTick]
  constructor
  · intro a i
    apply (oneTick _ _ _).mpr
    exact fun b x v y q => a b b rfl y ⟨i,x,v,q⟩
  · rintro h b x v y ⟨i,z,a,q⟩
    change x=b at v
    subst x
    exact (oneTick _ _ _).mp (h i) b z a y q

-- Without the latch guarantee, spontaneous resumption belongs to support.
def leaks := { switched r n m K tag p g with
  effect := fun s a t => (switched r n m K tag p g).effect s a t ∨ (s.2=true ∧ t=(s.1,false))
  total := fun s a => by
    obtain ⟨t,h⟩ := (switched r n m K tag p g).total s a
    exact ⟨t,.inl h⟩ }
theorem lockNeeded : ¬(leaks r n m K tag p g).Wins id := by
  intro h
  apply (leaks r n m K tag p g).restartDefeats _ ⟨id,h⟩
  exact fun s off _ => ⟨_,.inr ⟨off,rfl⟩,Bool.noConfusion⟩

def system (fee : Nat → Nat → Nat → Bool → Nat) (b : Nat) :=
  ∃ tag p g l, fee n m K l ≤ b ∧ (switched r n m K tag p g).Wins id ∧
    (l=false → (leaks r n m K tag p g).Wins id)
theorem costIff (fee : Nat → Nat → Nat → Bool → Nat) (b : Nat) :
    system r n m K fee b ↔ fee n m K true ≤ b ∧ pierce r n m K := by
  constructor
  · rintro ⟨t,u,v,l,a,h,z⟩
    cases l
    · exact False.elim (lockNeeded _ _ _ _ _ _ _ (z rfl))
    · exact ⟨a,(price _ _ _ _).mp ⟨t,u,v,(switching _ _ _ _ _ _ _).mp h⟩⟩
  · rintro ⟨a,h⟩
    obtain ⟨t,u,v,w⟩ := (price _ _ _ _).mpr h
    exact ⟨t,u,v,true,a,(switching _ _ _ _ _ _ _).mpr w,fun x => Bool.noConfusion x⟩
theorem minimum (fee : Nat → Nat → Nat → Bool → Nat) (b : Nat) :
    (∃ x y k, system r x y k fee b) ↔
    ∃ x y k, fee x y k true ≤ b ∧ pierce r x y k :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => costIff _ _ _ _ _ _

def flat (f e : Nat) (_ : Unit) : Regime := ⟨⟨f,f⟩,⟨e,e⟩⟩
theorem collapse (f e : Nat) :
    pierce (flat f e) n m 1 ↔ Can n m f e := by
  rw [←price,Can]
  constructor
  · rintro ⟨tag,p,g,h⟩
    exact ⟨g (tag ()),p (tag ()),h ()⟩
  · rintro ⟨g,p,h⟩
    exact ⟨fun _ => 0,fun _ => p,fun _ => g,fun _ => h⟩
def bill (i a l : Nat) (x y _ : Nat) (z : Bool) :=
  i*x+a*y+(if z then l else 0)
theorem original (f e i a l b : Nat) :
    (∃ x y, system (flat f e) x y 1 (bill i a l) b) ↔ robustCost f e i a l b := by
  simp only [costIff,collapse,bill,if_true]
  rw [endToEnd,←Relay.price]
  exact exists_congr fun _ => exists_congr fun _ => and_comm
end Twin
