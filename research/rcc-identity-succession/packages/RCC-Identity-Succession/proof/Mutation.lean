import Continuity

/- Two replies, but a different task: the desired bit is the current
   bit, and a mismatch changes it. This does NOT recover the original.
   Zero-error capacity statements are meaningless without fixing which
   time the specification refers to. -/
namespace IW.Mutation
open IW.Shadow
variable {r : Nat}
def flag (x : Witness r) (q : Fin r) :=
  match x.1 with
  | [] => false
  | a::_ => decide (q≠a)
def update (x : Witness r) (q : Fin r) : Witness r :=
  (x.1.tail, if flag x q then false else x.2)
def sys (r : Nat) : Lab (Witness r) (Fin r) Bool Bool where
  step x q z v := z=flag x q ∧ v=update x q
  ok x a := a=x.2

theorem lost (a b : Fin r) (ne : a≠b) :
    (sys r).step ([a],true) b true ([],false) ∧
    (sys r).step ([a],false) b true ([],false) := by
  simp [sys,update,flag,Ne.symm ne]

theorem failAll (d : Nat) (C : Cell (Witness r)) (full : allAt C d) :
    ¬can (sys r) d C := by
  induction d generalizing C with
  | zero =>
    intro good
    obtain ⟨a,h⟩ := (zero ..).mp good
    have x : a=false := h _ (full ([],false) rfl)
    have y : a=true := h _ (full ([],true) rfl)
    exact Bool.false_ne_true (x.symm.trans y)
  | succ d ih =>
    intro good
    obtain ⟨q,_,ok⟩ := (IW.split ..).mp good
    apply ih _ _ (ok false)
    rintro ⟨xs,v⟩ l
    exact ⟨(q::xs,v),full _ (congrArg Nat.succ l), by simp [sys,update,flag]⟩

theorem falsePreserved (hr : 0<r) (d : Nat) (C : Cell (Witness r))
    (f : ∀ w, C w → w.2=false) : can (sys r) d C := by
  induction d generalizing C with
  | zero => exact (zero ..).mpr ⟨false,fun w c => (f w c).symm⟩
  | succ d ih =>
    refine (IW.split ..).mpr ⟨⟨0,hr⟩,fun _ _ => ⟨_,_,rfl,rfl⟩,fun z => ih _ ?_⟩
    rintro _ ⟨w,h,_,rfl⟩
    simp [update,f w h]

theorem dropOne (hr : 0<r) (d : Nat) (C : Cell (Witness r))
    (sub : ∀ w, C w → level d w) (xs : List (Fin r)) (len : xs.length=d)
    (b : Bool) (miss : ¬C (xs,b)) : can (sys r) d C := by
  induction d generalizing C xs with
  | zero =>
    rw [List.length_eq_zero_iff.mp len] at miss
    apply (zero ..).mpr
    refine ⟨!b,?_⟩
    rintro ⟨ys,u⟩ h
    have zs : ys=[] := List.length_eq_zero_iff.mp (sub _ h)
    subst ys
    change (!b)=u
    cases b <;> cases u <;> simp_all
  | succ d ih =>
    cases xs with
    | nil => simp at len
    | cons q rest =>
      refine (IW.split ..).mpr ⟨q,fun _ _ => ⟨_,_,rfl,rfl⟩,?_⟩
      intro z
      cases z with
      | true =>
        apply falsePreserved hr
        rintro _ ⟨w,_,e,rfl⟩
        simp [update,←e]
      | false =>
        apply ih _ _ rest (by simpa using len)
        · rintro ⟨⟨ys,u⟩,h,e,k⟩
          have l : ys.length=d+1 := sub _ h
          cases ys with
          | nil => simp at l
          | cons j js =>
            have same : q=j := by simpa [flag] using e
            subst j
            simp [update,flag] at k
            rw [k.1,k.2] at miss
            exact miss h
        · rintro _ ⟨w,h,_,rfl⟩
          have l : w.1.length=d+1 := sub _ h
          simp [level,update,l]

theorem changedSharp (hr : 0<r) (d : Nat) :
    small (sys r) d (2*r^d) ∧ ∀ m, small (sys r) d m → 2*r^d ≤ m := by
  refine ⟨upper hr (by decide) (leafExact _ Prod.snd (by intros;rfl)) d,?_⟩
  intro m sm
  obtain ⟨e,lev,inj,_⟩ := boolCount hr d
  obtain ⟨f,mem,bad⟩ := sm (level d) (failAll d _ (fun _ h => h))
  have all (i) : image f (e i) := by
    apply Classical.byContradiction
    intro miss
    apply bad
    refine dropOne hr d _ ?_ (e i).1 (lev i) (e i).2 miss
    rintro _ ⟨j,rfl⟩
    exact mem j
  let pick := fun i => Classical.choose (all i)
  have spec (i) : f (pick i)=e i := Classical.choose_spec (all i)
  apply RCC.Battery.injectionSize m _ pick
  intro i j h
  exact inj i j ((spec i).symm.trans ((congrArg f h).trans (spec j)))

theorem strictPrice (hr : 2≤r) (d : Nat) : (r+1)*r^d < 2*r^(d+1) := by
  rw [Nat.pow_succ,Nat.mul_comm (r^d),←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
end IW.Mutation
