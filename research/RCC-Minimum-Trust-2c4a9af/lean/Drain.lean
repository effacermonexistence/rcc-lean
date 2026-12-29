import JointTrust
namespace Drain
open Lease
-- v+1 work units for each productive post-expiry tick.
def rounds (v x : Nat) := (x+v)/(v+1)
theorem roundsIff (v x n : Nat) : rounds v x ≤ n ↔ x ≤ n*(v+1) := by
  rw [rounds,Nat.div_le_iff_le_mul (show 0<v+1 by omega)]
  omega
theorem mono {x y} (v : Nat) (h : x≤y) : rounds v x≤rounds v y :=
  (roundsIff _ _ _).mpr (Nat.le_trans h ((roundsIff _ _ _).mp (Nat.le_refl _)))
theorem nil (v : Nat) : rounds v 0=0 := by
  exact Nat.eq_zero_of_le_zero ((roundsIff _ _ _).mpr (Nat.zero_le _))
theorem dec (v x : Nat) (p : 0<x) :
    rounds v x=rounds v (x-(v+1))+1 := by
  by_cases z : v+1≤x
  · have k : x+v=(x-(v+1)+v)+(v+1) := by omega
    unfold rounds
    rw [k,Nat.add_div_right _ (Nat.zero_lt_succ _)]
  · rw [show x-(v+1)=0 by omega,nil]
    have u := (roundsIff v x 1).mpr (by rw [Nat.one_mul];omega)
    have l : ¬ rounds v x≤0 := by rw [roundsIff,Nat.zero_mul];omega
    omega

variable (r v : Nat)
def payload (x : Load) := x.work+x.ttl*r
def cost (x : Load) := x.ttl + rounds v (payload r x)
def slowV (x : Load) : Load :=
    if x.ttl=0 then ⟨0,x.work-(v+1)⟩ else ⟨x.ttl-1,x.work+r⟩
def tick (x y : Load) :=
    if x.ttl=0 then y.ttl=0 ∧ y.work≤x.work-(v+1)
    else y.ttl<x.ttl ∧ y.work≤x.work+r
theorem recover (x : Load) : cost r 0 x=budget r x := by
  simp [cost,budget,payload,rounds,Nat.mul_succ]; omega
theorem collapse (x y : Load) : tick r 0 x y ↔ step r x y := Iff.rfl
theorem smaller {x y} (g : tick r v x y) :
    cost r v y ≤ cost r v x - 1 := by
  unfold cost payload
  unfold tick at g
  split at g
  · rename_i h
    rw [h,g.1,Nat.zero_mul,Nat.add_zero,Nat.add_zero,Nat.zero_add,Nat.zero_add]
    by_cases a : x.work=0
    · have b := g.2;rw [a] at b;rw [show y.work=0 by omega,a,nil];omega
    · rw [dec v _ (Nat.pos_of_ne_zero a),Nat.add_sub_cancel]
      exact mono _ g.2
  · have h := Nat.mul_le_mul_right r (show y.ttl+1≤x.ttl from g.1)
    rw [Nat.succ_mul] at h
    have := mono v (show y.work+y.ttl*r ≤ x.work+x.ttl*r by omega)
    omega
theorem slowLegal (x) : tick r v x (slowV r v x) := by
  unfold tick slowV
  split <;> simp <;> omega
theorem slowCost (x) : cost r v (slowV r v x)=cost r v x-1 := by
  rcases x with ⟨l,q⟩
  cases l with
  | zero =>
    cases q with
    | zero => simp [cost,slowV,payload,nil]
    | succ n =>
      simp only [cost,slowV,payload,if_true,Nat.zero_mul,Nat.add_zero,Nat.zero_add]
      rw [dec v (n+1) (by omega),Nat.add_sub_cancel]
  | succ n =>
    simp [cost,slowV,payload,Nat.succ_mul]
    rw [show q+r+n*r=q+(n*r+r) by omega]
    omega
theorem zero (x) : cost r v x=0 ↔ x.ttl=0 ∧ x.work=0 := by
  have := roundsIff v (payload r x) 0
  rw [Nat.zero_mul] at this
  constructor
  · intro h
    unfold cost at h
    have : payload r x≤0 := this.mp (by omega)
    unfold payload at this;omega
  · rintro ⟨h,j⟩;simp [cost,payload,h,j,nil]

-- At most b pure freezes. A freeze earns no extra lease and creates no work.
abbrev State := Load × Nat
def span (x : State) := if cost r v x.1=0 then 0 else x.2+cost r v x.1
def move (x y : State) := (tick r v x.1 y.1 ∧ y.2≤x.2) ∨ (y.1=x.1 ∧ y.2<x.2)
def worstNext (x : State) : State :=
    if x.2=0 then (slowV r v x.1,0) else (x.1,x.2-1)
theorem decreases {x y} (h : move r v x y) :
    span r v y≤span r v x-1 := by
  unfold span
  rcases h with h|⟨a,b⟩
  · have := smaller r v h.1
    split <;> split <;> omega
  · rw [a]; split <;> omega
theorem attain (x : State) :
    move r v x (worstNext r v x) ∧ span r v (worstNext r v x)=span r v x-1 := by
  unfold worstNext
  split
  · rename_i h
    refine ⟨.inl ⟨slowLegal _ _ _,Nat.zero_le _⟩,?_⟩
    simp only [span,slowCost,h,Nat.zero_add]
    split <;> split <;> omega
  · refine ⟨.inr ⟨rfl,show x.2-1<x.2 by omega⟩,?_⟩
    simp only [span]
    split <;> omega
def path (x : State) : Nat → State
  | 0 => x
  | n+1 => worstNext r v (path x n)
theorem deadline (x : State) (D : Nat) :
    (∀ f : Nat → State, f 0=x → (∀ n,move r v (f n) (f (n+1))) →
      ∀ n, D≤n → (f n).1.ttl=0 ∧ (f n).1.work=0) ↔ span r v x≤D := by
  have z (y : State) : span r v y=0 ↔ y.1.ttl=0 ∧ y.1.work=0 := by
    rw [←zero r v y.1]
    unfold span;split <;> omega
  constructor
  · intro a
    have k := (z _).mpr (a (path r v x) rfl (fun i => (attain r v _).1) D (Nat.le_refl _))
    have e (n) : span r v (path r v x n)=span r v x-n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [path,(attain _ _ _).2,ih];omega
    rw [e] at k;omega
  · intro a f ini m n k
    have p (i) : span r v (f i)≤span r v x-i := by
      induction i with
      | zero => rw [ini,Nat.sub_zero]; exact Nat.le_refl _
      | succ i ih =>
        have := decreases r v (m i)
        omega
    exact (z _).mp (by have := p n; omega)
end Drain
