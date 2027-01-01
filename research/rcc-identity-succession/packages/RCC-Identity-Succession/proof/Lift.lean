import Aliases

/- A template for matching the certificate bound: each installation
   context disallows one output. A menu exposes only a reply. -/
namespace IS
open IW
variable {r b : Nat} {T O : Type}
abbrev Command (b : Nat) := Option (Fin b)
structure Tile (r b : Nat) (T O : Type) where
  veto : T → Command b
  read : T → Fin r → O
  fatal : ∀ q, ∃ z, ∀ a, ∃ t, read t q=z ∧ veto t=a
  delete : ∀ t, ∃ q, ∃ f : O → Command b, ∀ u, u≠t → f (read u q)≠veto u
  flag : Bool → O
  bit : O → Bool
  decodes : ∀ v, bit (flag v)=v

inductive Stage (r : Nat) where
  | active (word : List (Fin r))
  | reveal
  | silent
abbrev W (r : Nat) (T : Type) := Stage r × T
namespace Tile
variable (t : Tile r b T O)

def report (x : W r T) (q : Fin r) : O :=
  match x.1 with
  | .active [] => t.read x.2 q
  | .active (a::_) => t.flag (decide (q≠a))
  | .reveal => t.flag (t.veto x.2).isNone
  | .silent => t.flag false

def update (x : W r T) (q : Fin r) : W r T :=
  (match x.1 with
    | .active [] => .silent
    | .active (a::xs) => if q=a then .active xs else .reveal
    | .reveal => .reveal
    | .silent => .silent, x.2)

def sys : Lab (W r T) (Fin r) O (Command b) where
  step w q z u := z=t.report w q ∧ u=update w q
  ok w a := a≠t.veto w.2

theorem fixed : Frozen t.sys := by
  refine ⟨fun _ _ => ⟨_,_,rfl,rfl⟩,?_⟩
  rintro _ _ _ _ ⟨rfl,rfl⟩ _
  rfl

theorem cap : width t.sys b := by
  intro x
  let piece := fun i : Fin b => if t.veto x.2=some i then none else some i
  refine ⟨piece,?_⟩
  intro a h
  change a≠t.veto x.2 at h
  cases a with
  | some i => exact ⟨i,by simp [piece,Ne.symm h]⟩
  | none =>
    cases e : t.veto x.2 with
    | none => exact False.elim (h e.symm)
    | some i => exact ⟨i,by simp [piece,e]⟩

theorem separate : t.flag true≠t.flag false := by
  intro e
  have k := congrArg t.bit e
  rw [t.decodes,t.decodes] at k
  contradiction

def atLevel (r : Nat) (T : Type) (d : Nat) : Cell (W r T) :=
  fun w => ∃ xs : List (Fin r), w.1=.active xs ∧ xs.length=d
def full (C : Cell (W r T)) (d : Nat) :=
  ∀ xs : List (Fin r), xs.length=d → ∀ tag, C (.active xs,tag)

theorem fail (d : Nat) (C : Cell (W r T)) (all : full C d) : ¬can t.sys (d+1) C := by
  induction d generalizing C with
  | zero =>
    intro ok
    obtain ⟨q,_,k⟩ := (IW.split ..).mp ok
    obtain ⟨z,m⟩ := t.fatal q
    obtain ⟨a,h⟩ := (IW.zero ..).mp (k z)
    obtain ⟨i,u,v⟩ := m a
    exact h _ ⟨_,all [] rfl i,u.symm,rfl⟩ v.symm
  | succ d ih =>
    intro ok
    obtain ⟨q,_,k⟩ := (IW.split ..).mp ok
    apply ih _ _ (k (t.flag false))
    intro xs e i
    exact ⟨_,all (q::xs) (by simp [e]) i,by simp [sys,report,update]⟩

def pick (hb : 0<b) (v : Bool) : Command b := if v then some ⟨0,hb⟩ else none

theorem publicWorks (hr : 0<r) (hb : 0<b) (d : Nat) (C : Cell (W r T))
    (pub : ∀ w, C w → w.1=.reveal) : can t.sys (d+1) C := by
  induction d generalizing C with
  | zero =>
    refine (IW.split ..).mpr ⟨⟨0,hr⟩,fun w _ => t.fixed.total w _,fun z =>
      (IW.zero ..).mpr ⟨pick hb (t.bit z),?_⟩⟩
    rintro _ ⟨x,m,rfl,rfl⟩
    change pick hb (t.bit (t.report x _)) ≠ t.veto x.2
    simp only [report,pub _ m,t.decodes]
    cases t.veto x.2 <;> simp [pick]
  | succ d ih =>
    refine (IW.split ..).mpr ⟨⟨0,hr⟩,fun w _ => t.fixed.total w _,fun z => ih _ ?_⟩
    rintro _ ⟨x,m,_,rfl⟩
    simp [update,pub _ m]

theorem dropCase (hr : 0<r) (hb : 0<b) (d : Nat) (C : Cell (W r T))
    (sub : ∀ w, C w → atLevel r T d w) (xs : List (Fin r)) (len : xs.length=d)
    (a : T) (miss : ¬C (.active xs,a)) : can t.sys (d+1) C := by
  induction d generalizing C xs with
  | zero =>
    rw [List.length_eq_zero_iff.mp len] at miss
    obtain ⟨q,f,k⟩ := t.delete a
    refine (IW.split ..).mpr ⟨q,fun w _ => t.fixed.total w _,fun z => (IW.zero ..).mpr ⟨f z,?_⟩⟩
    rintro _ ⟨⟨p,u⟩,h,rfl,rfl⟩
    obtain ⟨ys,eq,l⟩ := sub _ h
    change p=.active ys at eq
    subst p
    rw [List.length_eq_zero_iff.mp l] at h ⊢
    exact k u (fun e => miss (e ▸ h))
  | succ d ih =>
    cases xs with
    | nil => simp at len
    | cons q rest =>
      refine (IW.split ..).mpr ⟨q,fun w _ => t.fixed.total w _,?_⟩
      intro z
      by_cases ok : z=t.flag false
      · subst z
        have desc (y) (m : post t.sys C q (t.flag false) y) :
            ∃ ys i, y=(.active ys,i) ∧ ys.length=d ∧ C (.active (q::ys),i) := by
          obtain ⟨⟨p,i⟩,h,j,rfl⟩ := m
          obtain ⟨ys,eq,l⟩ := sub _ h
          change p=.active ys at eq
          subst p
          cases ys with
          | nil => simp at l
          | cons x ys =>
            have e : q=x := by
              by_cases e : q=x
              · exact e
              simp [report,e,Ne.symm t.separate] at j
            subst x
            exact ⟨ys,i,by simp [update],by simpa using l,h⟩
        apply ih _ _ rest (by simpa using len)
        · intro m
          obtain ⟨_,_,e,_,h⟩ := desc _ m
          cases e
          exact miss h
        intro w m
        obtain ⟨ys,i,e,l,_⟩ := desc w m
        exact ⟨ys,by rw [e],l⟩
      apply publicWorks t hr hb
      rintro _ ⟨⟨p,i⟩,h,j,rfl⟩
      obtain ⟨ys,eq,l⟩ := sub _ h
      change p=.active ys at eq
      subst p
      cases ys with
      | nil => simp at l
      | cons x ys =>
        have ne : q≠x := by
          intro same
          apply ok
          simpa [report,same] using j
        simp [update,ne]

theorem force (hr : 0<r) (hb : 0<b) (d : Nat) {h : Nat} (tag : Fin h → T)
    (inj : ∀ i j, tag i=tag j → i=j) (onto : ∀ x, ∃ i, tag i=x)
    {m : Nat} (sm : small t.sys (d+1) m) : h*r^d≤m := by
  obtain ⟨e,lev,unique,_⟩ := IW.Shadow.enumerate hr tag inj onto d
  obtain ⟨f,mem,bad⟩ := sm (atLevel r T d) (t.fail d _ (fun xs l _ => ⟨xs,rfl,l⟩))
  have hit (i) : image f (.active (e i).1,(e i).2) := by
    apply Classical.byContradiction
    intro no
    apply bad
    apply t.dropCase hr hb d _ _ (e i).1 (lev i) _ no
    rintro _ ⟨j,rfl⟩
    exact mem j
  let pick := fun i => Classical.choose (hit i)
  have h (i) : f (pick i)=(.active (e i).1,(e i).2) := Classical.choose_spec (hit i)
  apply RCC.Battery.injectionSize m _ pick
  intro i j k
  have eq := (h i).symm.trans ((congrArg f k).trans (h j))
  have k1 := congrArg Prod.fst eq
  have k2 := congrArg Prod.snd eq
  exact unique i j (Prod.ext (Stage.active.inj k1) k2)
end Tile
end IS
