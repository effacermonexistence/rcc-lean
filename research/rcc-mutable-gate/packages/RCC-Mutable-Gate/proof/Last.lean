import Exposure
namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {i : I} {l l' : W → Nat} {h m b : Nat}

theorem harder (v : win C b m s l h) (e : ∀ x, l x≤l' x) : win C b m s l' h := by
  induction m generalizing l l' s h with
  | zero => exact fun x y p q => v x y (Nat.le_trans (e x) p) (Nat.le_trans (e y) q)
  | succ m ih =>
    rw [win] at v ⊢
    rcases v with a|⟨j,t,g,k,r⟩
    · exact .inl (fun x y p q => a _ _ (Nat.le_trans (e x) p) (Nat.le_trans (e y) q))
    exact .inr ⟨_,_,g,fun z => ih (k z) (fun x => Nat.add_le_add_right (e x) _),
      fun j => ih (r j) e⟩

theorem meet (p : I → Prop) (s : List I) (h : Nat)
    (bound : h<count s p)
    (finish : ∀ j ∈ s, p j → ∀ r, close C b (bump C l j r)) :
    win C b (h+1) s l h := by
  induction h generalizing s with
  | zero =>
    obtain ⟨i,t,e,v⟩ := obtainSite bound
    exact Or.inr ⟨i,t,e,finish i (e.mem_iff.mpr (List.mem_cons_self ..)) v,by simp⟩
  | succ h ih =>
    obtain ⟨i,t,e,v⟩ := obtainSite (Nat.lt_trans (Nat.succ_pos h) bound)
    rw [cut e p,hit v] at bound
    have a := ih t (by omega) (fun j l => finish j (e.mem_iff.mpr (by simp [l])))
    rw [win]
    exact .inr ⟨i,t,e,fun r => Or.inl (finish i (e.mem_iff.mpr (List.mem_cons_self ..)) v r),
      fun _ => a⟩

theorem remDist (x y : W) (p : opposed C x y)
    (v : ready C s l 1 h) (a : l x≤1) (b' : l y≤1) :
    h < count s (fun j => C.read j x≠C.read j y) := by
  have e (t : List I) : count t (fun j => C.read j x≠C.read j y)=dist C x y t := by
    induction t with
    | nil => rfl
    | cons j t k =>
      rw [cut (List.Perm.refl (j::t)),dist,k]
      by_cases q : C.read j x=C.read j y
      · rw [fail (p:=fun j => C.read j x≠C.read j y) (i:=j) (show ¬(C.read j x≠C.read j y) from fun f => f q),miss,if_pos q]
      rw [hit (p:=fun j => C.read j x≠C.read j y) (i:=j) q,miss,if_neg q]
  rw [e]
  have := v x y p;omega

-- At the last stage every live world has spent its lie. If one color
-- has a unique survivor, separate that survivor from all live rivals.
theorem endGame (v : ready C s l 1 h) (x y : W) (p : opposed C x y)
    (a : l x=1) (b' : l y=1)
    (side : ∀ z, l z≤1 → opposed C x z → z=y)
    (spent' : ∀ z, l z≤1 → l z=1)
    (backup : (∃ z, l z≤1 ∧ C.value x=C.value z ∧ x≠z) →
      h<count s (clearAt C y)) : win C 1 (h+1) s l h := by
  classical
  let P : I → Prop := fun i => ∀ z, l z≤1 → C.value x=C.value z → C.read i z≠C.read i y
  have bound : h<count s P := by
    by_cases ex : ∃ z, l z≤1 ∧ C.value x=C.value z ∧ x≠z
    · have small (t : List I) : count t (clearAt C y)≤count t P := by
        induction t with
        | nil => exact Nat.le_refl _
        | cons j u ih =>
          rw [cut (List.Perm.refl (j::u)),cut (List.Perm.refl (j::u)) P]
          by_cases e : clearAt C y j
          · have q : P j := fun z _ f => Ne.symm (e z (fun r => p (f.trans r.symm)))
            rw [hit e,hit q];omega
          rw [fail e];omega
      exact Nat.lt_of_lt_of_le (backup ex) (small s)
    have eq : P=(fun j => C.read j x≠C.read j y) := by
      funext i
      apply propext
      refine ⟨fun q => q x (by omega) rfl,?_⟩
      intro q z hx e
      have k : x=z := Classical.byContradiction fun u => ex ⟨z,hx,e,u⟩
      rwa [←k]
    rw [eq];exact remDist C x y p v (by omega) (by omega)
  apply meet C P s h bound
  intro i _ ok r f g hf hg
  have good (z : W) (e : bump C l i r z≤1) : l z≤1 ∧ C.read i z=r := by
    unfold bump at e
    have := spent' z (by omega)
    unfold miss at e
    split at e
    · exact ⟨by omega,by assumption⟩
    omega
  obtain ⟨u,k⟩ := good f hf
  obtain ⟨w,j⟩ := good g hg
  by_cases a' : C.value x=C.value f <;> by_cases z : C.value x=C.value g
  · exact a'.symm.trans z
  · exact False.elim ((ok f u a') (by rw [k,←j,side g w z]))
  · exact False.elim ((ok g w z) (by rw [j,←k,side f u a']))
  rw [side f u a',side g w z]
end Inverse
