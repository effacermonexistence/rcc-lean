import OneLess
namespace Inverse
open ReadGame Panel
variable {I : Type}
noncomputable def ind (p : I → Prop) (i : I) : Nat := by
  classical
  exact if p i then 1 else 0

noncomputable def count (s : List I) (p : I → Prop) := weight (ind p) s

theorem hit {p : I → Prop} {i : I} (h : p i) : ind p i=1 := if_pos h
theorem fail {p : I → Prop} {i : I} (h : ¬p i) : ind p i=0 := if_neg h

theorem atMost (p : I → Prop) (i : I) : ind p i≤1 := by
  classical
  by_cases e : p i
  · rw [hit e];omega
  rw [fail e];omega

theorem cut {s u : List I} {i : I} (e : s.Perm (i::u)) (p : I → Prop) :
    count s p=ind p i+count u p := by
  unfold count;rw [weightPerm _ e,weight]

theorem obtainSite {s : List I} {p : I → Prop} (v : 0<count s p) :
    ∃ i u, s.Perm (i::u) ∧ p i := by
  classical
  induction s with
  | nil => simp [count,weight] at v
  | cons i u ih =>
    by_cases a : p i
    · exact ⟨i,u,.refl _,a⟩
    have e := cut (List.Perm.refl (i::u)) p
    rw [fail a] at e
    obtain ⟨j,t,o,r⟩ := ih (by omega)
    exact ⟨j,i::t,(o.cons _).trans (.swap ..),r⟩

variable {W Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {i : I} {b h t : Nat} {l : W → Nat}

def nontrivial := ∃ x y, opposed C x y
def clearAt (x : W) (i : I) := ∀ y, opposed C x y → C.read i x≠C.read i y
def fullAt (i : I) := ∀ x, clearAt C x i

-- H erasures can all be spent on mandatory questions, one by one.
theorem many {m r : Nat} (time : t+m=r+2*b+1) (w : win C b (h+m) s l h)
    (pending : ¬close C b l) (p : I → Prop)
    (needs : ∀ i, permitted C l b r t i → p i) : h<count s p := by
  induction h generalizing s with
  | zero =>
    rw [Nat.zero_add] at w
    cases m with
    | zero => exact False.elim (pending w)
    | succ m =>
      rw [win] at w
      obtain ⟨i,u,e,f,_⟩ := w.resolve_left pending
      rw [cut e p,hit (needs i (mandatory C (h:=0) (by omega) f))]
      omega
  | succ h ih =>
    rw [Nat.succ_add,win] at w
    obtain ⟨i,u,e,f,g⟩ := w.resolve_left pending
    have a := ih (g (Nat.succ_pos _))
    have d := needs i (mandatory C (by omega) f)
    rw [cut e p,hit d]
    omega

omit [DecidableEq Y] in
theorem findOther (ne : nontrivial C) (x : W) : ∃ y, opposed C x y := by
  obtain ⟨u,v,k⟩ := ne
  by_cases t : C.value x=C.value u
  · exact ⟨v,fun a => k (t.symm.trans a)⟩
  exact ⟨u,t⟩

theorem fullNecessary (ne : nontrivial C) (w : can C s b h (2*b+h+1)) :
    h<count s (fullAt C) := by
  unfold can at w
  rw [show 2*b+h+1=h+(2*b+1) by omega] at w
  apply many C (t:=0) (r:=0) (by omega) w
  · obtain ⟨x,y,e⟩ := ne
    exact fun k => e (k _ _ (Nat.zero_le _) (Nat.zero_le _))
  intro i k x y a
  exact k x y ⟨a,Nat.zero_le _,Nat.zero_le _,rfl⟩

theorem localNecessary (ne : nontrivial C) (w : can C s 1 h (h+3)) (x : W) :
    h+2≤count s (clearAt C x) := by
  obtain ⟨y,p⟩ := findOther C ne x
  let z : W → Nat := fun _ => 0
  have no : ¬close C 1 z := fun e => p (e x y (Nat.zero_le _) (Nat.zero_le _))
  unfold can at w
  rw [win] at w
  obtain ⟨i,t,e,u,_⟩ := w.resolve_left no
  have first : clearAt C x i := by
    intro a k
    exact mandatory C (r:=0) (t:=0) (by omega) u x a ⟨k,Nat.zero_le _,Nat.zero_le _,rfl⟩
  let l := bump C z i (C.read i x)
  have eq : l x=0 := by simp [l,bump,z,miss]
  have other (a) (k : opposed C x a) : l a=1 := by
    simp [l,bump,z,miss,Ne.symm (first a k)]
  have pend : ¬close C 1 l := fun a => p (a x y (by omega) (by simp [other y p]))
  have bound : h<count t (clearAt C x) := by
    apply many C (m:=2) (t:=1) (r:=0) (by decide) (u (C.read i x)) pend
    intro j q a k
    apply q x a
    change opposed C x a ∧ l x≤1 ∧ l a≤1 ∧ 1=0+l x+l a
    exact ⟨k,by omega,by simp [other a k],by rw [eq,other a k]⟩
  rw [cut e _,hit first];omega
end Inverse
