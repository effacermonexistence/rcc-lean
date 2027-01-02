import Design
import Renewal
namespace Arrow.Trains
open Cell Nine.ISEI Nine.Sep

structure Legal (n : Nat) (x : Bits) : Prop where
  cyc : Nine.ISEI.repeats x n
  live : ∃ t, x t=true
  space : ∀ t, x t=true → x (t+1)=false ∧ x (t+2)=false

def color (n : Nat) (x : Bits) (i : Nat) : Cell :=
  if x i then fire else if x (i+(n-1)) then cool else quiet

theorem fires (n : Nat) (x : Bits) (i : Nat) :
    color n x i=fire ↔ x i=true := by
  unfold color
  cases x i <;> cases x (i+(n-1)) <;> decide

variable {n : Nat} {x y : Bits}

theorem advance (g : 3≤n) (v : Legal n x) (l r : Cell) (j : Nat)
    (neighbor : (l=fire ∨ r=fire) ↔ (x (j+1)=true ∨ x (j+(n-1))=true)) :
    rule l (color n x j) r=color n x (j+1) := by
  have after : x (j+1+(n-1))=x j := by
    rw [show j+1+(n-1)=j+n by omega,v.cyc]
  have skip2 (u : x (j+(n-1))=true) : x (j+1)=false := by
    have e := (v.space _ u).2
    rw [show j+(n-1)+2=j+1+n by omega,v.cyc] at e
    exact e
  unfold color
  rw [after]
  cases p : x j with
  | true => simp [rule,(v.space _ p).1]
  | false =>
    cases a : x (j+(n-1)) with
    | true => simp [rule,skip2 a]
    | false => simp [rule,neighbor,a]

-- d=true propagates toward increasing site indices. Use the phase at
-- site 0 as the reference; there is no master clock in the update rule.
def row (n : Nat) (x : Bits) (d : Bool) (t : Nat) : Ring :=
  fun i => color n x (t+schedule n (!d) 0 i)

theorem nextTime (_g : 3≤n) (v : Legal n x) (t : Nat) {i : Nat} (h : i<n) :
    x (t+next n i)=x (t+i+1) := by
  unfold next;split
  · rw [Nat.add_assoc]
  rw [show t+i+1=t+n by omega,v.cyc,Nat.add_zero]

theorem prevTime (_g : 3≤n) (v : Legal n x) (t : Nat) {i : Nat} (_h : i<n) :
    x (t+prev n i)=x (t+i+(n-1)) := by
  unfold prev;split
  · rename_i e;rw [e,Nat.add_zero]
  rw [show t+i+(n-1)=t+(i-1)+n by omega,v.cyc]

theorem localRule (g : 3≤n) (v : Legal n x) (d : Bool) (t i : Nat) (h : i<n) :
    tick n (row n x d t) i=row n x d (t+1) i := by
  have valid (j) : schedule n (!d) 0 j<n := by
    unfold schedule;split <;> exact Nat.mod_lt _ (by omega)
  have a := ordered (neighbors h).1 0
  rw [(inv h).1] at a
  have b := ordered h 0
  unfold tick row
  rw [Nat.add_right_comm t 1]
  apply advance g v
  rw [fires,fires]
  cases d with
  | false =>
    simp only [Bool.not_false] at valid ⊢
    have r : schedule n true 0 (prev n i)=prev n (schedule n true 0 i) := by
      rw [a.1,(inv (valid (prev n i))).2]
    simp only [Bool.not_false,r,b.1,nextTime g v t (valid i),prevTime g v t (valid i),or_comm]
  | true =>
    simp only [Bool.not_true] at valid ⊢
    have r : schedule n false 0 (next n i)=prev n (schedule n false 0 i) := by
      rw [b.2,(inv (valid (next n i))).2]
    simp only [Bool.not_true,r,a.2,nextTime g v t (valid i),prevTime g v t (valid i)]

theorem propagates (g : 3≤n) (v : Legal n x) (d : Bool) (t i : Nat) (h : i<n) :
    atTime n (row n x d 0) t i=row n x d t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change tick n (atTime n _ t) i=_
    rw [←localRule g v _ _ _ h]
    unfold tick
    rw [ih _ h,ih _ (neighbors h).1,ih _ (neighbors h).2]

theorem tap (g : 3≤n) (v : Legal n x) (d : Bool) (t i : Nat) (h : i<n) :
    listen n (row n x d 0) i t = x (t+if d then n-i else i) := by
  have k (j) : x (t+j%n)=x (t+j) := by
    simpa [skip,Nat.add_comm] using modulo (translate v.cyc t) j
  unfold listen
  rw [propagates g v _ _ _ h]
  cases d <;> simp [row,fires,schedule,k]

theorem shifted (pos : 0<n) (v : Legal n x) (k : Nat) : Legal n (skip x k) := by
  refine ⟨translate v.cyc _,?_,?_⟩
  · obtain ⟨i,e⟩ := v.live
    have l : k≤k*n := Nat.le_mul_of_pos_right _ pos
    exact ⟨i+k*n-k,by unfold skip;rw [Nat.sub_add_cancel (by omega : k≤i+k*n),cycles v.cyc,e]⟩
  intro t h
  unfold skip at h ⊢
  rw [Nat.add_right_comm t 1,Nat.add_right_comm t 2]
  exact v.space _ h
end Arrow.Trains
