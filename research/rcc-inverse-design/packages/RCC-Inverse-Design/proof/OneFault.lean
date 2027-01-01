import Last
namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s u : List I} {l : W → Nat} {h : Nat}

theorem lastChoice (v : distinctAt C s) (reserve : ready C s l 1 h)
    (x : W) (loss : l x=0) (others : ∀ y, y≠x → l y=1)
    (pool : ∀ y, h<count s (clearAt C y))
    (i : I) (p : s.Perm (i::u)) (q : clearAt C x i) (r : Y) :
    win C 1 (h+1) u (bump C l i r) h := by
  classical
  let f := bump C l i r
  by_cases existsY : ∃ y, f y≤1 ∧ opposed C x y
  · obtain ⟨y,hy,k⟩ := existsY
    have same (z) (e : f z≤1) (ne : z≠x) : C.read i z=r ∧ f z=1 := by
      unfold f bump miss at e ⊢
      rw [others z ne] at e ⊢
      split at e
      · rename_i a
        simp [a]
      omega
    have yFit := same _ hy (fun e => k (congrArg C.value e.symm))
    have xFit : f x=1 := by
      unfold f bump
      rw [loss,miss,if_neg (by rw [←yFit.1];exact q _ k)]
    have mem := p.mem_iff.mpr (List.mem_cons_self ..)
    apply endGame C (shift C p reserve r) x y k xFit yFit.2
    · intro z e o
      by_cases w : z=y
      · exact w
      have fz := same _ e (fun u => o (congrArg C.value u.symm))
      exact False.elim (v z y (otherLabel C o k) w i mem (fz.1.trans yFit.1.symm))
    · intro z e
      by_cases j : z=x
      · subst z;exact xFit
      exact (same z e j).2
    rintro ⟨z,e,a,j⟩
    have b := same z e (Ne.symm j)
    have notClear : ¬clearAt C y i :=
      fun c => c z (fun u => k (a.trans u.symm)) (yFit.1.trans b.1.symm)
    have z := pool y
    rw [cut p _,fail notClear] at z
    simpa using z
  rw [win]
  left
  have sign (z) (e : f z≤1) : C.value x=C.value z :=
    Classical.byContradiction fun n => existsY ⟨z,e,n⟩
  exact fun z y a d => (sign _ a).symm.trans (sign _ d)

theorem secondChoice (v : distinctAt C s) (reserve : ready C s l 1 h)
    (x : W) (loss : l x=0) (others : ∀ y, y≠x → l y=1)
    (pool : ∀ y, h<count s (clearAt C y)) :
    win C 1 (h+2) s l h := by
  induction h generalizing s with
  | zero =>
    obtain ⟨i,u,p,q⟩ := obtainSite (pool x)
    exact Or.inr ⟨i,u,p,lastChoice C v reserve x loss others pool i p q,by simp⟩
  | succ h ih =>
    obtain ⟨i,u,p,q⟩ := obtainSite (Nat.lt_trans (Nat.succ_pos h) (pool x))
    rw [win]
    refine .inr ⟨i,u,p,lastChoice C v reserve x loss others pool i p q,fun _ => ?_⟩
    refine ih (fun a b e k j m => v a b e k j (p.mem_iff.mpr (by simp [m])))
      (discard C p reserve (by omega)) ?_
    intro z
    have := pool z
    rw [cut p _] at this
    have := atMost (clearAt C z) i
    omega

theorem firstReply (v : distinctAt C s) (ne : nontrivial C) (d : enough C s 1 h)
    (pool : ∀ x, h+2≤count s (clearAt C x)) (i : I) (p : s.Perm (i::u))
    (q : fullAt C i) (r : Y) :
    win C 1 (h+2) u (bump C (fun _ => 0) i r) h := by
  classical
  have more : ∀ x y, C.read i x=C.read i y → x=y := by
    intro x y same
    by_cases a : x=y
    · exact a
    by_cases e : C.value x=C.value y
    · exact False.elim (v x y e a i (p.mem_iff.mpr (List.mem_cons_self ..)) same)
    exact False.elim (q x y e same)
  -- A symbol outside the support is dominated by a supported answer.
  have possible : ∃ x, ∀ y, C.read i y=r → C.read i y=C.read i x := by
    by_cases e : ∃ x, C.read i x=r
    · obtain ⟨x,w⟩ := e
      exact ⟨x,fun _ j => j.trans w.symm⟩
    obtain ⟨x,_,_⟩ := ne
    exact ⟨x,fun y j => False.elim (e ⟨y,j⟩)⟩
  obtain ⟨x,w⟩ := possible
  let z : W → Nat := fun _ => 0
  apply harder C (l:=bump C z i (C.read i x))
  · apply secondChoice C (x:=x)
    · exact fun a b e k j m => v a b e k j (p.mem_iff.mpr (by simp [m]))
    · apply shift C p
      simpa [ready,opposed,z] using d
    · simp [bump,miss,z]
    · intro y a
      simp [bump,miss,z,show C.read i y≠C.read i x from fun t => a (more y x t)]
    intro a
    have := pool a
    rw [cut p _] at this
    have := atMost (clearAt C a) i
    omega
  intro y
  simp only [bump,z,Nat.zero_add]
  by_cases e : C.read i y=r
  · simp [miss,e,← w y e]
  simp [miss,e];split <;> omega

theorem firstChoice (v : distinctAt C s) (ne : nontrivial C) (d : enough C s 1 h)
    (global : h<count s (fullAt C)) (pool : ∀ x, h+2≤count s (clearAt C x)) :
    win C 1 (h+3) s (fun _ => 0) h := by
  induction h generalizing s with
  | zero =>
    obtain ⟨i,u,p,q⟩ := obtainSite global
    exact Or.inr ⟨_,_,p,firstReply C v ne d pool i p q,by simp⟩
  | succ h ih =>
    obtain ⟨i,u,p,q⟩ := obtainSite (Nat.lt_trans (Nat.succ_pos h) global)
    rw [win]
    refine Or.inr ⟨_,_,p,firstReply C v ne d pool i p q,fun _ => ?_⟩
    apply ih (fun x y e k j m => v x y e k j (p.mem_iff.mpr (by simp [m])))
    · intro x y f
      have k := d _ _ f
      rw [permutation C x y p,dist] at k
      unfold miss at k;split at k <;> omega
    · rw [cut p _,hit q] at global;omega
    intro x
    have := pool x
    rw [cut p _] at this
    have := atMost (clearAt C x) i
    omega

def opening (s : List I) (h : Nat) :=
  h<count s (fullAt C) ∧ ∀ x, h+2≤count s (clearAt C x)

theorem threeReads (ne : nontrivial C) (v : thin C s 0) (h : Nat) :
    can C s 1 h (h+3) ↔ enough C s 1 h ∧ opening C s h := by
  constructor
  · intro w
    have r : can C s 1 h (2*1+h+1) := by rwa [show 2*1+h+1=h+3 by omega]
    exact ⟨necessity C w,fullNecessary C ne r,localNecessary C ne w⟩
  exact fun e => firstChoice C (unpack C v) ne e.1 e.2.1 e.2.2

theorem allOne (ne : nontrivial C) (v : thin C s 0) (h m : Nat) :
    can C s 1 h m ↔ enough C s 1 h ∧
      ((h+3≤m ∧ opening C s h) ∨ (h+4≤m ∧ escape C s h) ∨ h+5≤m) := by
  have r : can C s 1 h (h+4) ↔ enough C s 1 h ∧ escape C s h := by
    rw [show h+4=3*1+h+1 by omega,oneLess C v (by decide)]
  constructor
  · intro w
    refine ⟨necessity C w,?_⟩
    obtain ⟨x,y,u⟩ := (show ∃ x y, opposed C x y from ne)
    have k := (noConfusion C w x y u (Nat.zero_le _) (Nat.zero_le _)).2
    by_cases a : m=h+3
    · rw [a] at w
      exact .inl ⟨by omega,((threeReads C ne v h).mp w).2⟩
    by_cases b : m=h+4
    · rw [b] at w
      exact .inr (.inl ⟨by omega,(r.mp w).2⟩)
    exact .inr (.inr (by omega))
  rintro ⟨d,⟨a,u⟩|⟨a,u⟩|a⟩
  · exact mono C s 1 h _ _ ((threeReads C ne v h).mpr ⟨d,u⟩) a
  · exact mono C s 1 h _ _ (r.mpr ⟨d,u⟩) a
  exact (budgetIff C v (by omega)).mpr d
end Inverse
