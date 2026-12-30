import Transcript
namespace Window.Fan
open Meter Meter.Depth Meter.Clock Drain Drain.Machine
variable {n k : Nat}

structure Trial (n k : Nat) where
  S : Type
  A : Type
  O : Type
  M : Device Bool S A O
  x : S
  only : M.unique
  old : ∃ p,M.Safe (eye (pulse n)) p x (n+1) 0 ∧ short M (eye (pulse n)) (k+1) p x (n+1) 0

def test (a : Trial n k) (i : Fin n) := rejects a.M a.x i
def suite (n k m : Nat) :=
  ∃ l : List (Trial n k),l.length≤m ∧ ∀ i : Fin n,∃ a,a∈l ∧ test a i

theorem offset (i : Fin n) (L) :
    indist (pulse n) (n+1) (timer i) L ↔ i.val+1 ∉ L := by
  constructor
  · intro s a
    have e := s _ (List.mem_cons_of_mem _ a) (by omega)
    rw [oldStep (by omega) i.isLt] at e
    exact Bool.false_ne_true (e.trans ((newStep i (by omega) i.isLt).mpr rfl))
  intro b j u h
  by_cases e : j=0
  · subst j;exact (oldCode n).trans (newCode i).symm
  rw [oldStep (by omega) (by omega)]
  have y : j≠i.val+1 := fun z => b (z ▸ ((List.mem_cons.mp u).resolve_left e))
  cases a : pulse n (timer i-j)
  · rfl
  exact False.elim (y ((newStep i (by omega) (by omega)).mp a))

theorem collect (l : List (Trial n k)) :
    ∃ L : List Nat,L.length≤l.length*k ∧
       ∀ i : Fin n,(∃ a,a∈l ∧ test a i) → i.val+1∈L := by
  induction l with
  | nil => exact ⟨[],Nat.zero_le _,by simp⟩
  | cons a l ih =>
    obtain ⟨p,h,v⟩ := a.old
    obtain ⟨L,l₀,z⟩ := transcript _ _ a.only _ _ _ _ _ h v
    obtain ⟨R,r,o⟩ := ih
    refine ⟨L++R,by rw [List.length_append,List.length_cons,Nat.succ_mul];omega,?_⟩
    rintro i ⟨b,x,y⟩
    rw [List.mem_append]
    rcases List.mem_cons.mp x with rfl|x
    · left;apply Classical.byContradiction
      intro u
      exact y ⟨_,z _ _ (Nat.le_of_lt (large i)) (Nat.zero_le _) ((offset _ _).mpr u)⟩
    exact .inr (o _ ⟨_,x,y⟩)

theorem batches (m j : Nat) :
    ∃ l : List (Trial n k),l.length≤m ∧ ∀ i : Fin n,j≤i.val → i.val<j+m*k →
      ∃ a,a∈l ∧ test a i := by
  induction m generalizing j with
  | zero => exact ⟨[],Nat.le_refl _,by simp⟩
  | succ m ih =>
    let L := (List.range k).map (fun t => j+t+1)
    obtain ⟨s,b,h,q⟩ := compiled (pulse n) L (n+1) 0 (by omega)
    have d : L.length=k := by simp [L]
    rw [d] at h
    let a : Trial n k := ⟨_,_,_,_,s,deterministic _,_,b,h⟩
    obtain ⟨l,z,v⟩ := ih (j+k)
    refine ⟨a::l,Nat.succ_le_succ z,?_⟩
    intro i u r
    by_cases w : i.val<j+k
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro fail
      have m := (offset i L).mp (q _ 0 (Nat.le_of_lt (large i)) (Nat.zero_le _) fail)
      exact m (List.mem_map.mpr ⟨i.val-j,List.mem_range.mpr (by omega),by omega⟩)
    rw [Nat.succ_mul] at r
    obtain ⟨x,y,e⟩ := v i (by omega) (by omega)
    exact ⟨x,List.mem_cons_of_mem _ y,e⟩

theorem exactCost (n k m) : suite n k m ↔ n≤m*k := by
  constructor
  · rintro ⟨l,r,u⟩
    obtain ⟨L,b,p⟩ := collect l
    have z : ∀ i,i∈List.range n → i∈L.map (fun t => t-1) := by
      intro i h
      let x : Fin n := ⟨i,List.mem_range.mp h⟩
      exact List.mem_map.mpr ⟨_,p x (u x),Nat.add_sub_cancel _ _⟩
    have := Last.count _ _ List.nodup_range z
    rw [List.length_range,List.length_map] at this
    exact Nat.le_trans this (Nat.le_trans b (Nat.mul_le_mul_right _ r))
  intro h
  obtain ⟨l,x,u⟩ := batches (n:=n) (k:=k) m 0
  exact ⟨l,x,fun i => u i (Nat.zero_le _) (by omega)⟩

theorem concrete : suite 100 4 25 ∧ ¬suite 100 4 24 ∧
    suite 100 1 100 ∧ ¬suite 100 1 99 ∧ suite 100 100 1 := by
  rw [exactCost,exactCost,exactCost,exactCost,exactCost];decide
end Window.Fan
