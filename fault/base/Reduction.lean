import DesignLaw
namespace Endo.Reduce
open Drift
variable (L : Rule) (d : Nat)
-- Envelope synthesis simultaneously for ALL targets, including when
-- some of them have no barrier. Membership need not be upward in k.
def optionAt (t k : Nat) := t≤d*(k+1) ∨
  ∃ s,barrier L d s k ∧ t≤s+1+d*(k+1)
theorem least (pos : 0<d) (t) :
    ∃ k,optionAt L d t k ∧ ∀ j,optionAt L d t j → k≤j := by
  have f (a : Nat) (m : optionAt L d t a) :
      ∃ k,optionAt L d t k ∧ ∀ j,optionAt L d t j → k≤j := by
    induction a using Nat.strongRecOn with
    | ind a ih =>
      by_cases low : ∃ j,j<a ∧ optionAt L d t j
      · obtain ⟨j,l,q⟩ := low
        exact ih j l q
      exact ⟨a,m,fun j z => Nat.le_of_not_lt (fun u => low ⟨j,u,z⟩)⟩
  have a := Nat.mul_le_mul_right (t+1) pos
  rw [Nat.one_mul] at a
  exact f t (.inl (by omega))

variable (pos : 0<d)
noncomputable def profile (pos : 0<d) (t) := (least L d pos t).choose

include pos
theorem rising : Rising (profile L d pos) := by
  intro i j h
  apply (least L d pos i).choose_spec.2
  have k : optionAt L d j (profile L d pos j) := (least L d pos j).choose_spec.1
  rcases k with b|⟨s,u,b⟩
  · exact .inl (Nat.le_trans h b)
  exact .inr ⟨s,u,Nat.le_trans h b⟩

def clock (F : Nat → Nat) (h : Rising F) : Rule where
  cap g m := F (g+m+1)
  mono := fun {_ _ _ _} i j => h _ _ (Nat.add_le_add_right (Nat.add_le_add i j) 1)
omit pos in
theorem clockExact (F) (h : Rising F) (p : Policy d) (x : World d) :
    legal (clock F h) p x ↔ Allowed F x := by
  constructor
  · intro k i
    cases i with
    | zero => exact Nat.zero_le _
    | succ n =>
      have a := k n
      simpa only [budget,clock,total] using a
  intro a i
  simpa only [budget,clock,total] using a (i+1)

noncomputable def shadow (pos : 0<d) := clock (profile L d pos) (rising L d pos)
-- A shadow barrier at k gives an original one at j ≤ k.
theorem lowerEnvelope (g k : Nat) :
    barrier (shadow L d pos) d g k → ∃ j,j≤k ∧ barrier L d g j := by
  let t := g+d*(k+1)+1
  change profile L d pos t≤k → _
  · intro h
    have z : optionAt L d t (profile L d pos t) := (least L d pos t).choose_spec.1
    have gt : d*(profile L d pos t+1)<t := by
      have b := Nat.mul_le_mul_left d (Nat.add_le_add_right h 1)
      unfold t at *;omega
    rcases z with e|⟨s,q,b⟩
    · omega
    have n : g≤s := by
      have a := Nat.mul_le_mul_left d (Nat.add_le_add_right h 1)
      unfold t at *;omega
    exact ⟨_,h,Nat.le_trans (L.mono n (Nat.le_refl _)) q⟩

theorem preserve (g k : Nat) (h : barrier L d g k) :
    barrier (shadow L d pos) d g k :=
  (least L d pos (g+d*(k+1)+1)).choose_spec.2 k (.inr ⟨g,h,by omega⟩)

theorem jointValue {P : Nat → Nat → Prop} (h : down P) :
    (∃ p : Policy d,grows L p ∧ invariant L p P) ↔
    (∃ p : Policy d,progresses (profile L d pos) p ∧
      ∀ x,Allowed (profile L d pos) x → ∀ t,P (wins p x t) (misses p x t)) := by
  have e : ∀ p : Policy d,Allowed (profile L d pos)=legal (shadow L d pos) p :=
    fun p => funext fun x => propext (clockExact _ _ _ _ x).symm
  have eq (p : Policy d) : progresses (profile L d pos) p=grows (shadow L d pos) p := by
    unfold progresses;rw [e p];rfl
  simp only [eq]
  have q : (∃ p : Policy d,grows (shadow L d pos) p ∧
      ∀ x,Allowed (profile L d pos) x → ∀ t,P (wins p x t) (misses p x t)) ↔
      (∃ p : Policy d,grows (shadow L d pos) p ∧ invariant (shadow L d pos) p P) := by
    apply exists_congr;intro p;rw [e p];rfl
  rw [q,Endo.joint L pos h,Endo.joint _ pos h]
  constructor
  · intro o g
    obtain ⟨k,b,a⟩ := o g
    exact ⟨k,preserve _ _ _ _ _ b,a⟩
  intro o g
  obtain ⟨k,b,a⟩ := o g
  obtain ⟨i,j,y⟩ := lowerEnvelope _ _ _ _ _ b
  exact ⟨i,y,h _ _ _ (Nat.mul_le_mul_left d (Nat.add_le_add_right j 1)) a⟩

theorem sameTime (g T) :
    (∃ p : Policy d,achieves L p T (g+1)) ↔
    (∃ p : Policy d,reaches (profile L d pos) p T (g+1)) := by
  have e (p : Policy d) : reaches (profile L d pos) p T (g+1)=
      achieves (shadow L d pos) p T (g+1) := by
    unfold reaches achieves shadow;simp only [clockExact]
  simp only [e]
  rw [deadline _ pos,deadline _ pos]
  constructor
  · rintro ⟨k,b,t⟩
    exact ⟨_,preserve _ _ _ _ _ b,t⟩
  rintro ⟨k,b,t⟩
  obtain ⟨i,j,y⟩ := lowerEnvelope _ _ _ _ _ b
  exact ⟨i,y,Nat.le_trans (Nat.add_le_add_left
     (Nat.mul_le_mul_left d (Nat.add_le_add_right j 1)) _) t⟩

omit pos
def rewards : Rule :=
  ⟨fun g _ => g,fun {_ _ _ _} h _ => h⟩
def jumpOnce : World 1 := fun t => if t=0 then 0 else 1
def guess (b : Mode 1) : Policy 1 := fun _ => b

theorem different :
    legal rewards (guess 0) jumpOnce ∧ ¬legal rewards (guess 1) jumpOnce := by
  constructor
  · intro t
    cases t with
    | zero => simp [switches]
    | succ t =>
      have j : switches jumpOnce (t+1+1)≤1 := by
        induction t with
        | zero => decide
        | succ i ih =>
          rw [switches]
          have b : jumpOnce (i+1+1-1)=jumpOnce (i+1+1) := by simp [jumpOnce]
          rw [if_pos b,Nat.add_zero];exact ih
      exact Nat.le_trans j (Nat.le_trans (by decide : 1≤wins (guess 0) jumpOnce 1)
        (up _ _ _ _ (by omega : 1≤t+1)))
  intro a
  exact (by decide : ¬switches jumpOnce 2≤budget rewards (guess 1) jumpOnce 1) (a 1)

theorem noPathEquality : ¬∃ F,∀ (p : Policy 1) x,legal rewards p x ↔ Allowed F x := by
  rintro ⟨_,w⟩
  exact different.2 ((w _ _).mpr ((w _ _).mp different.1))
end Endo.Reduce
