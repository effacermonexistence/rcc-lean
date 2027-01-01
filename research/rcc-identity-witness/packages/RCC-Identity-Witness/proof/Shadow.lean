import Audit

/- Hidden address. A test advances the cursor. A mismatch gives the
   immutable label. Every match gives the SAME observable blank symbol.
   A continuing policy cannot rewind. -/
namespace IW.Shadow
open IW
abbrev State (Q T : Type) := List Q × T
variable {Q T A : Type} [DecidableEq Q]
structure Task (T A : Type) where
  ok : T → A → Prop
  impossible : ∀ a, ∃ t, ¬ok t a
  almost : ∀ t, ∃ a, ∀ u, u≠t → ok u a
  single : ∀ t, ∃ a, ok t a

def answer (q : Q) (x : State Q T) : Option T :=
  match x.1 with
  | [] => none
  | u::_ => if q=u then none else some x.2

def next (x : State Q T) : State Q T := (x.1.tail,x.2)

def lab (Q : Type) [DecidableEq Q] (b : Task T A) : Lab (State Q T) Q (Option T) A where
  step x q z y := z=answer q x ∧ y=next x
  ok x a := b.ok x.2 a

def level (d : Nat) (x : State Q T) := x.1.length=d
def allAt (C : Cell (State Q T)) (d : Nat) :=
  ∀ x, level d x → C x

theorem blanks (b : Task T A) (q : Q) (C : Cell (State Q T))
    (d : Nat) (full : allAt C (d+1)) :
    allAt (post (lab Q b) C q none) d := by
  rintro ⟨xs,t⟩ h
  exact ⟨(q::xs,t),full _ (congrArg Nat.succ h), by simp [lab,answer,next]⟩

theorem impossible (b : Task T A) (d : Nat) (C : Cell (State Q T))
    (full : allAt C d) : ¬can (lab Q b) d C := by
  induction d generalizing C with
  | zero =>
    intro good
    obtain ⟨a,h⟩ := (zero ..).mp good
    obtain ⟨t,ne⟩ := b.impossible a
    exact ne (h ([],t) (full _ rfl))
  | succ d ih =>
    intro good
    obtain ⟨q,_,ok⟩ := (IW.split ..).mp good
    exact ih _ (blanks b q C d full) (ok none)

theorem known [Nonempty Q] (b : Task T A) (d : Nat)
    (C : Cell (State Q T)) (t : T) (same : ∀ x, C x → x.2=t) :
    can (lab Q b) d C := by
  induction d generalizing C with
  | zero =>
    obtain ⟨a,r⟩ := b.single t
    apply (zero ..).mpr
    exact ⟨a,fun x u => show b.ok x.2 a from (same x u).symm ▸ r⟩
  | succ d ih =>
    let q := Classical.choice (inferInstance : Nonempty Q)
    refine (IW.split ..).mpr ⟨q,fun x _ => ⟨_,_,rfl,rfl⟩,fun z => ih _ ?_⟩
    rintro y ⟨x,h,_,rfl⟩
    exact same x h

theorem absent [Nonempty Q] (b : Task T A) (d : Nat)
    (C : Cell (State Q T)) (lev : ∀ x, C x → level d x)
    (xs : List Q) (t : T) (len : xs.length=d) (missing : ¬C (xs,t)) :
    can (lab Q b) d C := by
  induction d generalizing C xs with
  | zero =>
    obtain ⟨a,r⟩ := b.almost t
    apply (zero ..).mpr
    refine ⟨a,?_⟩
    rintro ⟨ys,u⟩ h
    apply r
    intro e
    change u=t at e
    have same : ys.length=0 := lev _ h
    rw [List.length_eq_zero_iff.mp len] at missing
    rw [List.length_eq_zero_iff.mp same,e] at h
    exact missing h
  | succ d ih =>
    cases xs with
    | nil => simp at len
    | cons q rest =>
      refine (IW.split ..).mpr ⟨q,fun x _ => ⟨_,_,rfl,rfl⟩,?_⟩
      intro z
      cases z with
      | none =>
        apply ih _ _ rest (by simpa using len)
        · rintro ⟨⟨ys,u⟩,h,e,k⟩
          have l : ys.length=d+1 := lev _ h
          cases ys with
          | nil => simp at l
          | cons j js =>
            have same : q=j := by
              by_cases a : q=j
              · exact a
              simp [answer,a] at e
            simp [next] at k
            rw [same,k.1,k.2] at missing
            exact missing h
        · rintro y ⟨x,h,_,rfl⟩
          have l : x.1.length=d+1 := lev _ h
          simp [level,next,l]
      | some val =>
        apply known b _ _ val
        rintro y ⟨⟨ys,u⟩,_,e,rfl⟩
        cases ys with
        | nil => simp [answer] at e
        | cons j js =>
          by_cases a : q=j
          · simp [answer,a] at e
          simp [answer,a] at e
          exact e.symm

theorem missingIff [Nonempty Q] (b : Task T A) (d : Nat)
    (C : Cell (State Q T)) (lev : ∀ x, C x → level d x) :
    can (lab Q b) d C ↔ ¬ allAt C d := by
  constructor
  · exact fun h f => impossible b d C f h
  intro h
  apply Classical.byContradiction
  intro no
  apply h
  rintro ⟨xs,t⟩ l
  exact Classical.byContradiction (fun e => no (absent b d C lev xs t l e))

def forbidden (h : Nat) (hh : 2≤h) : Task (Fin h) (Fin h) where
  ok t a := a≠t
  impossible a := ⟨a,fun z => z rfl⟩
  almost t := ⟨t,fun _ ne => Ne.symm ne⟩
  single t := by
    by_cases q : t.val=0
    · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e;dsimp at this;omega⟩
    exact ⟨⟨0,by omega⟩,fun e => by have := congrArg Fin.val e;dsimp at this;omega⟩

def binary : Task Bool Bool where
  ok t a := a=t
  impossible a := ⟨!a,by cases a <;> decide⟩
  almost t := ⟨!t,by intro u e;cases t <;> cases u <;> simp_all⟩
  single t := ⟨t,rfl⟩

end IW.Shadow
