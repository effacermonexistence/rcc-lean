import Indefinite
/- A falsifier for replacing a bound on valid commands by the
   terminal intersection number minus one. One coordinate per version. -/
namespace IS.Coordinates
open IW

variable {r : Nat}
abbrev Tag (r : Nat) := Fin r × Bool
abbrev Ctx (r : Nat) := W r (Tag r)
abbrev Program (r : Nat) := Fin r → Bool
def read (x : Ctx r) (q : Fin r) : Bool :=
  match x.1 with
  | .active [] => if q=x.2.1 then false else x.2.2
  | .active (a::_) => decide (q≠a)
  | .reveal => x.2.2
  | .silent => false

def sys (r : Nat) : Lab (Ctx r) (Fin r) Bool (Program r) :=
  ⟨fun w q z y => z=read w q ∧ y=Tile.update w q,fun w a => a w.2.1=w.2.2⟩

theorem fixed (r : Nat) : Frozen (sys r) := by
  refine ⟨fun _ _ => ⟨_,_,rfl,rfl⟩,?_⟩
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  rfl

-- If no two constraints conflict, assign one bit per coordinate.
theorem leaf (r : Nat) : small (sys r) 0 2 := by
  classical
  intro C fail
  have ex : ∃ x y, C x ∧ C y ∧ x.2.1=y.2.1 ∧ x.2.2≠y.2.2 := by
    apply Classical.byContradiction
    intro none
    let f : Program r := fun i => decide (∃ x, C x ∧ x.2.1=i ∧ x.2.2=true)
    apply fail
    refine (IW.zero ..).mpr ⟨f,?_⟩
    intro w m
    change decide (∃ x, C x ∧ x.2.1=w.2.1 ∧ x.2.2=true)=w.2.2
    cases e : w.2.2 with
    | true => exact decide_eq_true ⟨w,m,rfl,e⟩
    | false =>
      simp only [decide_eq_false_iff_not]
      rintro ⟨x,h,k,v⟩
      exact none ⟨x,w,h,m,k,by simp [e,v]⟩
  obtain ⟨x,y,a,b,e,k⟩ := ex
  let pick : Fin 2 → Ctx r := fun i => if i.val=0 then x else y
  refine ⟨pick,?_,?_⟩
  · intro i
    unfold pick
    split <;> assumption
  intro ok
  obtain ⟨f,h⟩ := (IW.zero ..).mp ok
  have one : f x.2.1=x.2.2 := h _ ⟨0,rfl⟩
  have two : f y.2.1=y.2.2 := h _ ⟨1,rfl⟩
  exact k (one.symm.trans ((congrArg f e).trans two))

theorem fail (d : Nat) (C : Cell (Ctx r)) (all : Tile.full C d) :
    ¬can (sys r) (d+1) C := by
  induction d generalizing C with
  | zero =>
    intro ok
    obtain ⟨q,_,k⟩ := (IW.split ..).mp ok
    obtain ⟨a,h⟩ := (IW.zero ..).mp (k false)
    have conflict (v : Bool) : a q=v :=
      h _ ⟨_,all [] rfl (q,v),by simp [sys,read],rfl⟩
    exact Bool.false_ne_true ((conflict false).symm.trans (conflict true))
  | succ d ih =>
    intro ok
    obtain ⟨q,_,k⟩ := (IW.split ..).mp ok
    apply ih _ _ (k false)
    intro xs e i
    exact ⟨_,all (q::xs) (by simp [e]) i,by simp [sys,read,Tile.update]⟩

theorem visible (hr : 0<r) (d : Nat) (C : Cell (Ctx r))
    (pub : ∀ w, C w → w.1=.reveal) : can (sys r) (d+1) C := by
  induction d generalizing C with
  | zero =>
    refine (IW.split ..).mpr ⟨⟨0,hr⟩,fun w _ => (fixed r).total w _,fun z =>
      (IW.zero ..).mpr ⟨fun _ => z,?_⟩⟩
    rintro _ ⟨x,m,rfl,rfl⟩
    change read x _ = x.2.2
    simp only [read,pub _ m]
  | succ d ih =>
    refine (IW.split ..).mpr ⟨⟨0,hr⟩,fun w _ => (fixed r).total w _,fun z => ih _ ?_⟩
    rintro _ ⟨x,m,_,rfl⟩
    simp [Tile.update,pub _ m]

theorem dropCase (hr : 0<r) (d : Nat) (C : Cell (Ctx r))
    (sub : ∀ w, C w → Tile.atLevel r (Tag r) d w) (xs : List (Fin r)) (len : xs.length=d)
    (a : Tag r) (miss : ¬C (.active xs,a)) : can (sys r) (d+1) C := by
  induction d generalizing C xs with
  | zero =>
    rw [List.length_eq_zero_iff.mp len] at miss
    let pick : Bool → Program r := fun z j => if j=a.1 then !a.2 else z
    refine (IW.split ..).mpr ⟨a.1,fun w _ => (fixed r).total w _,fun z => (IW.zero ..).mpr ⟨pick z,?_⟩⟩
    rintro _ ⟨⟨p,i,v⟩,h,rfl,rfl⟩
    obtain ⟨ys,eq,l⟩ := sub _ h
    change p=.active ys at eq
    subst p
    rw [List.length_eq_zero_iff.mp l] at h ⊢
    change pick (read (.active [],i,v) a.1) i=v
    by_cases same : i=a.1
    · have ne : v≠a.2 := fun e => miss (by rw [same,e] at h;exact h)
      simp only [pick,if_pos same]
      cases v <;> cases eq : a.2 <;> simp_all
    simp [pick,read,same,Ne.symm same]
  | succ d ih =>
    cases xs with
    | nil => simp at len
    | cons q rest =>
      refine (IW.split ..).mpr ⟨q,fun w _ => (fixed r).total w _,?_⟩
      intro z
      cases z with
      | true =>
        apply visible hr
        rintro _ ⟨⟨p,i⟩,h,j,rfl⟩
        obtain ⟨ys,eq,l⟩ := sub _ h
        change p=.active ys at eq
        subst p
        cases ys with
        | nil => simp at l
        | cons x ys =>
          have ne : q≠x := by simpa [read] using j
          simp [Tile.update,ne]
      | false =>
        have desc (y) (m : post (sys r) C q false y) :
            ∃ ys i, y=(.active ys,i) ∧ ys.length=d ∧ C (.active (q::ys),i) := by
          obtain ⟨⟨p,i⟩,h,j,rfl⟩ := m
          obtain ⟨ys,eq,l⟩ := sub _ h
          change p=.active ys at eq
          subst p
          cases ys with
          | nil => simp at l
          | cons x ys =>
            have e : q=x := by simpa [read] using j
            subst x
            exact ⟨ys,i,by simp [Tile.update],by simpa using l,h⟩
        apply ih _ _ rest (by simpa using len)
        · intro m
          obtain ⟨_,_,e,_,h⟩ := desc _ m
          cases e
          exact miss h
        intro w m
        obtain ⟨ys,i,e,l,_⟩ := desc w m
        exact ⟨ys,by rw [e],l⟩

def key (hr : 0<r) (i : Fin (2*r)) : Tag r :=
  (headQ hr i,decide ((tailQ hr i).val=1))

theorem sharp (hr : 0<r) (d : Nat) :
    minimum (sys r) (d+1) (2*r^(d+1)) := by
  refine ⟨IW.upper hr (by decide) (leaf r) _,?_⟩
  intro m sm
  have inj (i j : Fin (2*r)) (e : key hr i=key hr j) : i=j := by
    simp only [key,Prod.mk.injEq] at e
    have k : tailQ hr i=tailQ hr j := by
      have z := e.2
      apply Fin.ext
      by_cases a : (tailQ hr i).val=1 <;> by_cases b : (tailQ hr j).val=1 <;> simp [a,b] at z <;> omega
    exact (rebuild hr i).symm.trans (by rw [e.1,k,rebuild])
  have onto (t : Tag r) : ∃ i, key hr i=t := by
    obtain ⟨q,u⟩ := t
    cases u with
    | false => exact ⟨slot q (0 : Fin 2),by simp [key,(slotParts hr q (0 : Fin 2)).1,(slotParts hr q (0 : Fin 2)).2]⟩
    | true => exact ⟨slot q (1 : Fin 2),by simp [key,(slotParts hr q (1 : Fin 2)).1,(slotParts hr q (1 : Fin 2)).2]⟩
  obtain ⟨e,lev,k,_⟩ := Shadow.enumerate hr (key hr) inj onto d
  obtain ⟨f,mem,bad⟩ := sm (Tile.atLevel r (Tag r) d) (fail d _ (fun xs l _ => ⟨xs,rfl,l⟩))
  have hit (i) : image f (.active (e i).1,(e i).2) := by
    apply Classical.byContradiction
    intro no
    apply bad
    refine dropCase hr d _ ?_ (e i).1 (lev i) (e i).2 no
    rintro _ ⟨j,rfl⟩
    exact mem j
  let pick := fun i => Classical.choose (hit i)
  have h (i) : f (pick i)=(.active (e i).1,(e i).2) := Classical.choose_spec (hit i)
  have eq : 2*r*r^d≤m := by
    apply RCC.Battery.injectionSize m _ pick
    intro i j v
    have pair := (h i).symm.trans ((congrArg f v).trans (h j))
    have first := congrArg Prod.fst pair
    have second := congrArg Prod.snd pair
    exact k i j (Prod.ext (Stage.active.inj first) second)
  rw [Nat.pow_succ,Nat.mul_comm (r^d),←Nat.mul_assoc]
  exact eq
end IS.Coordinates
