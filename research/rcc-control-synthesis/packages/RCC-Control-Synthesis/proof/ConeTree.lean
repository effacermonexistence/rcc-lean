import Horizon
namespace ConeTree
open Horizon
variable {A : Type}

-- It suffices that the possible next *positive* readings form a finite
-- set after every given prefix. No finite-state assumption on the plant.
def thin (L : Language A) :=
  ∀ (n : Nat) (x : Stream A), ∃ options : List A, ∀ y,
    L true y → view y n=view x n → y n∈options

def deep (L : Language A) (n : Nat) (x : Stream A) :=
  ∀ k, ∃ m y z, k≤m ∧ L true y ∧ L false z ∧ view y m=view z m ∧ view y n=view x n

theorem pigeon (l : List A) (P : A → Nat → Prop)
    (all : ∀ k, ∃ a m, a∈l ∧ k≤m ∧ P a m) :
    ∃ a, ∀ k, ∃ m, k≤m ∧ P a m := by
  induction l with
  | nil =>
    obtain ⟨_,_,h,_⟩ := all 0;contradiction
  | cons x xs ih =>
    by_cases h : ∀ k, ∃ m, k≤m ∧ P x m
    · exact ⟨x,h⟩
    obtain ⟨j,q⟩ := Classical.not_forall.mp h
    apply ih
    intro k
    obtain ⟨a,m,g,b,c⟩ := all (max j k)
    rcases List.mem_cons.mp g with rfl|u
    · exact False.elim (q ⟨m,by omega,c⟩)
    exact ⟨a,m,u,by omega,c⟩

theorem extend {L : Language A} (fin : thin L) (n : Nat) (x : Stream A)
    (h : deep L n x) : ∃ y, deep L (n+1) y ∧ view y n=view x n := by
  obtain ⟨options,f⟩ := fin n x
  let P := fun (a : A) (m : Nat) => ∃ y z, L true y ∧ L false z ∧
    view y m=view z m ∧ view y n=view x n ∧ y n=a
  have u (k : Nat) : ∃ a m, a∈options ∧ k≤m ∧ P a m := by
    obtain ⟨m,y,z,l,b,c,e,r⟩ := h k
    exact ⟨_,m,f y b r,l,y,z,b,c,e,r,rfl⟩
  obtain ⟨a,s⟩ := pigeon options P u
  obtain ⟨_,_,y,_,_,_,_,p,q⟩ := s 0
  refine ⟨y,?_,p⟩
  intro k
  obtain ⟨m,l,b,c,g,t,r,i,j⟩ := s k
  refine ⟨m,b,c,l,g,t,r,?_⟩
  funext u
  change b u.val=y u.val
  by_cases v : u.val=n
  · rw [v,j,q]
  exact congrFun (i.trans p.symm) ⟨u.val,by omega⟩

theorem diagonal {L : Language A} (fin : thin L) (arbitrary : ∀ n, overlap L n) :
    ∃ x, limit L true x ∧ limit L false x := by
  classical
  obtain ⟨root,_,_⟩ := arbitrary 0
  have base : deep L 0 root := by
    intro k
    obtain ⟨y,z,a,b,e⟩ := arbitrary k
    exact ⟨k,y,z,Nat.le_refl _,a,b,e,by funext i;exact Fin.elim0 i⟩
  let step := fun n (x : {s // deep L n s}) =>
    extend fin n x.val x.property
  let t : (n : Nat) → {s // deep L n s} := Nat.rec
    (motive:=fun n => {s // deep L n s}) ⟨root,base⟩
    (fun n y => ⟨Classical.choose (step n y),(Classical.choose_spec (step n y)).1⟩)
  have agree (n : Nat) : view (t (n+1)).val n=view (t n).val n :=
    by
      have h := (Classical.choose_spec (step n (t n))).2
      unfold t at h ⊢
      exact h
  let x : Stream A := fun n => (t (n+1)).val n
  have eq (n : Nat) : view (t n).val n=view x n := by
    induction n with
    | zero => funext i;exact Fin.elim0 i
    | succ n ih =>
      funext i
      by_cases e : i.val=n
      · change (t (n+1)).val i.val = x i.val
        rw [e]
      exact congrFun ((agree n).trans ih) ⟨i.val,by omega⟩
  have both (n : Nat) : possible L true n (view x n) ∧ possible L false n (view x n) := by
    obtain ⟨m,y,z,h,u,v,e,g⟩ := (t n).property n
    have p := g.trans (eq n)
    exact ⟨⟨y,u,p⟩,⟨z,v,(restrict h e).symm.trans p⟩⟩
  exact ⟨x,fun n => (both n).1,fun n => (both n).2⟩

theorem exact {L : Language A} (fin : thin L) :
    bounded L ↔ ¬∃ x, limit L true x ∧ limit L false x := by
  constructor
  · rintro ⟨n,h⟩ ⟨x,u,v⟩
    obtain ⟨a,j,k⟩ := u n
    obtain ⟨b,l,r⟩ := v n
    exact (common L n).mp h ⟨a,b,j,l,k.trans r.symm⟩
  intro no
  apply Classical.byContradiction
  intro bad
  apply no
  apply diagonal fin
  intro n
  exact Classical.byContradiction (fun z => bad ⟨n,(common ..).mpr z⟩)

theorem collapses {L : Language A} (fin : thin L) (cl : closed L) :
    offline L ↔ bounded L := by
  refine ⟨?_,fun h => onlineOffline (boundedOnline h)⟩
  intro h
  apply (exact fin).mpr
  rintro ⟨x,a,b⟩
  exact (full L).mp h ⟨x,cl _ _ a,cl _ _ b⟩
end ConeTree
