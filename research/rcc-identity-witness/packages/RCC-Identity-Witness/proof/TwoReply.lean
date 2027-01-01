import Binary
import Size

namespace IW.TwoReply
open IW
variable {r : Nat}
abbrev Mark (r : Nat) := Option (Fin r)
inductive World (r : Nat) where
  | active (xs : List (Fin r)) (tag : Mark r)
  | publicBit (tag : Mark r)
  | sealed (tag : Mark r)
open World
def name : World r → Mark r
  | .active _ t | .publicBit t | .sealed t => t
def value (w : World r) := (name w).isNone

def test (q : Fin r) : World r → Bool
  | .active [] t => t.isNone || decide (t=some q)
  | .active (a::_) _ => decide (a≠q)
  | .publicBit t => t.isNone
  | .sealed _ => false
def move (q : Fin r) : World r → World r
  | .active [] t => .sealed t
  | .active (a::xs) t => if a=q then .active xs t else .publicBit t
  | .publicBit t => .publicBit t
  | .sealed t => .sealed t
def sys (r : Nat) : Lab (World r) (Fin r) Bool Bool where
  step w q z v := z=test q w ∧ v=move q w
  ok w a := a=value w
theorem law (r : Nat) : Binary.Law (sys r) value := by
  refine ⟨fun _ _ => ⟨_,_,rfl,rfl⟩,fun _ _ => Iff.rfl,?_⟩
  rintro w q _ _ ⟨rfl,rfl⟩
  cases w with
  | active xs t =>
    cases xs with
    | nil => rfl
    | cons a xs => by_cases e : a=q <;> simp [move,value,name,e]
  | _ => rfl

def covers (C : Cell (World r)) (d : Nat) :=
  ∀ xs : List (Fin r), xs.length=d → ∀ t, C (.active xs t)
def cohort (r d : Nat) : Cell (World r) :=
  fun w => ∃ xs t, w=active xs t ∧ xs.length=d

theorem bad (d : Nat) (C : Cell (World r)) (full : covers C d) :
    ¬can (sys r) (d+1) C := by
  induction d generalizing C with
  | zero =>
    intro ok
    obtain ⟨q,p,k⟩ := (Binary.oneIff (law r) C).mp ok
    have a : p true=true := k _ (full [] rfl none) true ⟨_,rfl,rfl⟩
    have b : p true=false := k _ (full [] rfl (some q)) true
      ⟨_,by simp [test],rfl⟩
    exact Bool.false_ne_true (b.symm.trans a)
  | succ d ih =>
    intro ok
    obtain ⟨q,_,k⟩ := (IW.split ..).mp ok
    apply ih _ _ (k false)
    intro xs l t
    exact ⟨_,full (q::xs) (by simp [l]) t,by simp [sys,test,move]⟩

theorem publicWorks (hr : 0<r) (d : Nat) (C : Cell (World r))
    (only : ∀ w, C w → ∃ t, w=publicBit t) :
    can (sys r) (d+1) C := by
  induction d generalizing C with
  | zero =>
    refine (Binary.oneIff (law r) C).mpr ⟨⟨0,hr⟩,id,?_⟩
    rintro w h _ ⟨v,rfl,_⟩
    obtain ⟨t,rfl⟩ := only w h
    rfl
  | succ d ih =>
    refine (IW.split ..).mpr ⟨⟨0,hr⟩,fun w _ => (law _).total w _,fun z => ih _ ?_⟩
    rintro _ ⟨w,h,_,rfl⟩
    obtain ⟨t,rfl⟩ := only w h
    exact ⟨t,rfl⟩

theorem recover (hr : 0<r) (d : Nat) (C : Cell (World r))
    (sub : ∀ w, C w → cohort r d w) (xs : List (Fin r)) (len : xs.length=d)
    (t : Mark r) (miss : ¬C (active xs t)) : can (sys r) (d+1) C := by
  induction d generalizing C xs with
  | zero =>
    rw [List.length_eq_zero_iff.mp len] at miss
    apply (Binary.oneIff (law r) C).mpr
    cases t with
    | none =>
      refine ⟨⟨0,hr⟩,fun _ => false,?_⟩
      intro w h _ _
      obtain ⟨ys,u,rfl,l⟩ := sub _ h
      rw [List.length_eq_zero_iff.mp l] at h
      cases u with
      | none => exact False.elim (miss h)
      | some _ => rfl
    | some q =>
      refine ⟨q,id,?_⟩
      rintro w h _ ⟨v,rfl,_⟩
      obtain ⟨ys,u,rfl,l⟩ := sub _ h
      rw [List.length_eq_zero_iff.mp l] at h ⊢
      have ne : u≠some q := by intro e;rw [e] at h;exact miss h
      simp [test,ne,value,name]
  | succ d ih =>
    cases xs with
    | nil => simp at len
    | cons q rest =>
      refine (IW.split ..).mpr ⟨q,fun w _ => (law _).total w _,?_⟩
      have follow (y : World r) (e : post (sys r) C q false y) :
          ∃ ys u, y=active ys u ∧ ys.length=d ∧ C (active (q::ys) u) := by
        obtain ⟨w,h,j,rfl⟩ := e
        obtain ⟨ys,u,rfl,l⟩ := sub w h
        cases ys with
        | nil => simp at l
        | cons a ys =>
          have eq : a=q := by simpa [test] using j
          subst a
          exact ⟨ys,u,by simp [move],by simpa using l,h⟩
      intro z
      cases z with
      | false =>
        apply ih _ _ rest (by simpa using len)
        · intro e
          obtain ⟨_,_,eq,_,m⟩ := follow _ e
          cases eq
          exact miss m
        · intro y e
          obtain ⟨ys,u,eq,l,_⟩ := follow y e
          exact ⟨ys,u,eq,l⟩
      | true =>
        apply publicWorks hr
        rintro _ ⟨x,h,j,rfl⟩
        obtain ⟨ys,u,rfl,l⟩ := sub x h
        cases ys with
        | nil => simp at l
        | cons a ys =>
          have ne : a≠q := by simpa [test] using j
          exact ⟨u,by simp [move,ne]⟩

theorem classify (hr : 0<r) (d : Nat) (C : Cell (World r))
    (sub : ∀ w, C w → cohort r d w) :
    can (sys r) (d+1) C ↔ ¬covers C d := by
  refine ⟨fun a b => bad _ _ b a,?_⟩
  intro h
  apply Classical.byContradiction
  intro no
  exact h (fun xs len t => Classical.byContradiction
    (fun miss => no (recover hr d C sub xs len t miss)))

def tag (i : Fin (r+1)) : Mark r := Fin.cases none some i
theorem tagBij (r : Nat) :
    (∀ i j : Fin (r+1), tag i=tag j → i=j) ∧
    ∀ t : Mark r, ∃ i, tag i=t := by
  constructor
  · intro i j
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp [tag]
  intro t
  cases t with
  | none => exact ⟨0,rfl⟩
  | some j => exact ⟨j.succ,rfl⟩

theorem sharp (hr : 0<r) (d : Nat) :
    small (sys r) (d+1) ((r+1)*r^d) ∧
    ∀ m, small (sys r) (d+1) m → (r+1)*r^d ≤ m := by
  refine ⟨Binary.upperBits hr (law _) d,?_⟩
  intro m s
  obtain ⟨e,lev,inj,_⟩ := Shadow.enumerate hr tag (tagBij r).1 (tagBij r).2 d
  obtain ⟨f,mem,fail⟩ := s (cohort r d) (bad _ _ (fun xs l t => ⟨xs,t,rfl,l⟩))
  have full : covers (image f) d := by
    apply Classical.byContradiction
    intro no
    apply fail
    apply (classify hr d _ _).mpr no
    rintro _ ⟨i,rfl⟩
    exact mem i
  have all (i) := full _ (lev i) (e i).2
  let pick := fun i => Classical.choose (all i)
  have spec (i) : f (pick i)=active (e i).1 (e i).2 := Classical.choose_spec (all i)
  apply RCC.Battery.injectionSize m _ pick
  intro i j hj
  have eq := (spec i).symm.trans ((congrArg f hj).trans (spec j))
  apply inj
  exact Prod.ext (World.active.inj eq).1 (World.active.inj eq).2
end IW.TwoReply
