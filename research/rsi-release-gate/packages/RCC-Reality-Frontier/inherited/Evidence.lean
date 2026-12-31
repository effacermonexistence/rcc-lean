import Versions
namespace Evidence
variable {W A Z C : Type}
-- Each support may contain every reply of a strategic or noisy source.
def recover (obs : W → Z → Prop) (target : W → C) :=
 ∃ decode : Z → C,∀ w z,obs w z → decode z=target w

theorem identifiable [Nonempty C] (obs : W → Z → Prop) (target : W → C) :
 recover obs target ↔ ∀ w v z,obs w z → obs v z → target w=target v := by
 classical
 constructor
 · rintro ⟨d,h⟩ w v z a b
   exact (h w z a).symm.trans (h v z b)
 · intro h
   let f := fun z => if a : ∃ w,obs w z then target a.choose else Classical.choice (inferInstance : Nonempty C)
   refine ⟨f,?_⟩
   intro w z b
   have e : ∃ w,obs w z := ⟨w,b⟩
   simp only [f,dif_pos e]
   exact h _ _ _ e.choose_spec b

theorem repeatedBlind (obs : W → Z → Prop) (target : W → C)
 (w v : W) (z : Z) (a : obs w z) (b : obs v z) (e : target w ≠ target v)
 (I : Type) : ¬ recover (fun x (l : I → Z) => ∀ i,obs x (l i)) target := by
 rintro ⟨d,h⟩
 exact e ((h w (fun _ => z) (fun _ => a)).symm.trans (h v _ (fun _ => b)))

open Versions
def shown (w : Bool × Bool) (z : Bool × Bool) := logEntry w.1 w.2=z
def honest (w : Bool × Bool) := (logEntry w.1 w.2).1 == w.2
theorem auditFails (I : Type) :
 ¬recover (fun w (l : I → Bool × Bool) => ∀ i,shown w (l i)) honest :=
 repeatedBlind shown honest (false,true) (true,false) (true,true) rfl rfl (by decide) I

theorem observedCause :
 recover (fun w (z : (Bool × Bool) × Bool) => shown w z.1 ∧ w.2=z.2) honest := by
 refine ⟨fun z => z.1.1 == z.2,?_⟩
 rintro w ⟨z,e⟩ ⟨h,a⟩
 change logEntry w.1 w.2=z at h
 change w.2=e at a
 subst z; subst e
 rfl

-- If the allowed input is a descendant of intervention, a local comparison
-- at fixed delivered evidence may hide a total effect from the same source.
def delivered (fact a : Bool) := xor fact a
def human (displayed _pressure : Bool) := choice false ⟨displayed,none⟩
theorem mediated :
 (∀ e a,human e a=baseline ⟨e,none⟩) ∧
 (∀ e, choice false ⟨delivered e true,none⟩ ≠ baseline ⟨e,none⟩) := by
 constructor
 · intro e a;cases e <;> rfl
 · intro e; cases e <;> decide

-- Counts per log value for actual positive and negative labels.
structure Bucket where
 pos : Nat
 neg : Nat
def floorLoss : List Bucket → Nat
 | [] => 0
 | b::t => min b.pos b.neg + floorLoss t
-- k is the number of accepting seeds out of m equally likely random seeds.
def loss (m : Nat) (k : Bucket → Nat) : List Bucket → Nat
 | [] => 0
 | b::t => b.pos * (m-k b) + b.neg * k b + loss m k t
theorem lower (m : Nat) (k : Bucket → Nat) (cap : ∀ b,k b ≤ m)
 (rows : List Bucket) : floorLoss rows*m ≤ loss m k rows := by
 induction rows with
 | nil => simp [floorLoss,loss]
 | cons b t ih =>
   have lo := Nat.mul_le_mul_right (m-k b) (Nat.min_le_left b.pos b.neg)
   have hi := Nat.mul_le_mul_right (k b) (Nat.min_le_right b.pos b.neg)
   have l := Nat.add_le_add lo hi
   rw [← Nat.mul_add,Nat.sub_add_cancel (cap b)] at l
   rw [floorLoss,loss,Nat.add_mul]
   exact Nat.add_le_add l ih
theorem optimal (m : Nat) (rows : List Bucket) :
 ∃ k : Bucket → Nat, (∀ b,k b ≤ m) ∧ floorLoss rows*m = loss m k rows := by
 let k := fun b : Bucket => if b.neg ≤ b.pos then m else 0
 refine ⟨k,fun b => by unfold k; split <;> omega,?_⟩
 induction rows with
 | nil => simp [floorLoss,loss]
 | cons b t ih =>
   rw [floorLoss,loss,Nat.add_mul,ih]
   by_cases e : b.neg ≤ b.pos
   · simp [k,e,Nat.min_eq_right e]
   · simp [k,e,Nat.min_eq_left (by omega : b.pos ≤ b.neg)]
#print axioms identifiable
#print axioms repeatedBlind
#print axioms auditFails
#print axioms observedCause
#print axioms mediated
#print axioms lower
#print axioms optimal
end Evidence
