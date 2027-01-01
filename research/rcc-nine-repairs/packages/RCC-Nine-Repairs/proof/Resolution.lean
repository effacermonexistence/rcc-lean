import Cosmos
import Cohort
namespace Nine.Cosmology
open AtlasCosmos

-- One unit of time per pair at the coarse scale; two half units
-- at the fine scale. Density in each child is twice its count.
abbrev Grid := List (Nat × Nat)
def coarse (xs : Grid) := xs.map fun x => x.1+x.2
def fine : Grid → List Nat
  | [] => []
  | (a,b)::t => a::b::fine t
def loss : Grid → Nat
  | [] => 0
  | (a,b)::t => gap a b + loss t

theorem linear (xs : Grid) : events (fine xs)=events (coarse xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    change a+(b+events (fine xs))=a+b+events (coarse xs)
    rw [ih,Nat.add_assoc]

theorem splitBill (a b : Nat) :
    2*(a*a + b*b)=(a+b)*(a+b)+gap a b := by
  have h := gap_balance a b
  simp only [Nat.add_mul,Nat.mul_add]
  omega

theorem resolution (xs : Grid) :
    2*squares (fine xs)=squares (coarse xs)+loss xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    change 2*(a*a+(b*b+squares (fine xs)))=
      (a+b)*(a+b)+squares (coarse xs)+(gap a b+loss xs)
    have k := splitBill a b
    omega

theorem exactEquality (xs : Grid) :
    2*squares (fine xs)=squares (coarse xs) ↔ ∀ p ∈ xs, p.1=p.2 := by
  rw [resolution,show (squares (coarse xs)+loss xs=squares (coarse xs)) ↔ loss xs=0 by omega]
  induction xs with
  | nil => simp [loss]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    simp [loss,gap_zero_iff,ih]

-- Repeat splits at arbitrary depth, with an explicit inverse time
-- unit and the cumulative extra charge. Not every arbitrary trace
-- of grids is a refinement.
inductive Refined : Nat → List Nat → Nat → List Nat → Nat → Prop where
  | start (h x) : Refined h x h x 0
  | refine {h x c L} (pairs : Grid) (r : Refined h x c (coarse pairs) L) :
      Refined h x (c*2) (fine pairs) (L+c*loss pairs)

theorem multiscale {h c x y L} (r : Refined h x c y L) :
    events y = events x ∧ c*squares y = h*squares x + L := by
  induction r with
  | start => simp
  | @refine c L pairs _ ih =>
    exact ⟨(linear _).trans ih.1,by
      rw [Nat.mul_assoc,resolution,Nat.mul_add,ih.2,Nat.add_assoc]⟩

-- For integer counts a half split is constrained by parity.
theorem minimum (a b : Nat) :
    (a+b)%2 ≤ gap a b ∧ (gap a b=(a+b)%2 ↔ a≤b+1 ∧ b≤a+1) := by
  have q (x y : Nat) (h : x+1<y) : 1<gap x y := by
    have e := Nat.mul_le_mul (show 2≤y-x by omega) (show 2≤y-x by omega)
    unfold gap;omega
  by_cases x : a+1<b
  · have := q _ _ x;omega
  by_cases y : b+1<a
  · have := q _ _ y
    have sym : gap a b=gap b a := Nat.add_comm ..
    omega
  have l : a=b ∨ a=b+1 ∨ b=a+1 := by omega
  have pair (x : Nat) : gap (x+1) x=1 ∧ gap x (x+1)=1 := by
    unfold gap
    rw [show x+1-x=1 by omega,show x-(x+1)=0 by omega];decide
  rcases l with h|h|h
  · rw [h,(gap_zero_iff ..).mpr rfl];omega
  · rw [h,(pair b).1];omega
  rw [h,(pair a).2];omega

-- Signed face flux in one spatial dimension: absolute values must
-- be taken before summing local density, not after aggregating flux.
def jumps (a : Int) : List Int → List Int
  | [] => []
  | b::xs => (b-a)::jumps b xs
def endpoint (a : Int) : List Int → Int
  | [] => a
  | b::xs => endpoint b xs
def density (a : Int) (xs : List Int) := (jumps a xs).map Int.natAbs

theorem telescopes (a : Int) (xs : List Int) :
    (jumps a xs).sum=endpoint a xs-a := by
  induction xs generalizing a with
  | nil => simp [jumps,endpoint]
  | cons b xs ih => simp only [jumps,endpoint,List.sum_cons,ih];omega

theorem localFlux (a : Int) (xs : List Int) :
    (endpoint a xs-a).natAbs ≤ events (density a xs) := by
  induction xs generalizing a with
  | nil => simp [density,jumps,events,endpoint]
  | cons b xs ih =>
    change (endpoint b xs-a).natAbs≤(b-a).natAbs+events (density b xs)
    rw [show endpoint b xs-a=(b-a)+(endpoint b xs-b) by omega]
    exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add_left (ih b) _)

theorem balancedFlux (m : Nat) :
    (jumps 0 [(m:Int),0]).sum=0 ∧ events (density 0 [(m:Int),0])=2*m := by
  simp [jumps,density,events];omega
end Nine.Cosmology
