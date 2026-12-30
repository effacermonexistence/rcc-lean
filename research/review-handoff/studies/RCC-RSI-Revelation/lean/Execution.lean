import Debt
namespace Reveal
open Drain.Queue Drain.Code
abbrev Event := Option Bool
abbrev Policy (I : Type) := List Event → Option I

-- Physical path sees tick positions and the bits actually received.
-- In particular the leaf, future path and current balance are not inputs.
namespace Tree
variable {I : Type}
inductive Route : Tree I → I → List Event → Prop where
  | endAt (i) : Route (.tip i) i []
  | step {t i z} : Route t i z → Route (.tick t) i (none::z)
  | left {t u i z} : Route t i z → Route (.fork t u) i (some false::z)
  | right {t u i z} : Route u i z → Route (.fork t u) i (some true::z)
def next (p : Policy I) (e : Event) : Policy I := fun l => p (e::l)
def play (p : Policy I) : List Event → Word I
  | [] => []
  | none::h => p []::play (next p none) h
  | some b::h => play (next p (some b)) h

variable [DecidableEq I]
def protects (t : Tree I) (n : I → Nat) (H) (p : Policy I) :=
  ∀ i z,Route t i z → useful (play p z) (n i) H i

theorem soloPulse (i j : I) (p : Word I) (b h) :
    useful (some j::p) b h i ↔ useful p (if i=j then b-1 else b) h i := by
  constructor
  · rintro ⟨u,v,w,l,r⟩
    cases u with
    | nil =>
      have y : b=0 := by simpa [shared,solo] using r
      exact ⟨[],_,rfl,Nat.zero_le _,by simp [y]⟩
    | cons a u =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj w
      rw [(adds _ _).1] at l r;rw [(adds _ _).2] at r
      refine ⟨u,_,rfl,by simp [cost] at l;exact l,?_⟩
      by_cases e : i=j <;> simp [amount,cost,e,Ne.symm] at r ⊢ <;> omega
  rintro ⟨u,v,rfl,l,r⟩
  refine ⟨some j::u,v,rfl,by rw [(adds _ _).1];simpa [cost],?_⟩
  rw [(adds _ _).1,(adds _ _).2]
  by_cases e : i=j <;> simp [amount,cost,e,Ne.symm] at r ⊢ <;> omega

theorem boost (i : I) (p : Word I) (b h) :
    useful (none::p) b (h+1) i ↔ useful p (b-1) h i := by
  constructor
  · rintro ⟨u,v,w,l,r⟩
    cases u with
    | nil =>
      have y : b=0 := by simpa [shared,solo] using r
      exact ⟨[],_,rfl,Nat.zero_le _,by simp [y]⟩
    | cons a u =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj w
      rw [(adds _ _).1] at l r;rw [(adds _ _).2] at r
      refine ⟨u,_,rfl,by simpa [cost] using l,?_⟩
      simp [cost,amount] at r;omega
  rintro ⟨u,v,rfl,l,r⟩
  refine ⟨none::u,v,rfl,by rw [(adds _ _).1];simpa [cost],?_⟩
  rw [(adds _ _).1,(adds _ _).2]
  simp [amount,cost];omega

theorem emptyLane {i : I} {b} {p : Word I} (w : useful (none::p) b 0 i) :
    b=0 := by
  obtain ⟨u,v,y,l,r⟩ := w
  cases u with
  | nil => simpa [solo,shared] using r
  | cons x u =>
    cases List.cons.inj y |>.1
    simp [(adds _ _).1,cost] at l

theorem physical (t : Tree I) (n : I → Nat) (h : Nat) :
    (∃ p,t.protects n h p) ↔ t.wins n h := by
  induction t generalizing n h with
  | tip i =>
    rw [wins]
    constructor
    · rintro ⟨p,w⟩
      obtain ⟨u,v,a,l,r⟩ := w i [] (.endAt _)
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp (show u++v=[] from a.symm)
      simpa [solo,shared] using r
    intro y
    refine ⟨fun _ => none,?_⟩
    rintro j z a;cases a
    exact ⟨[],[],rfl,Nat.zero_le _,by rw [y];omega⟩
  | fork s t x y =>
    rw [wins,←x,←y]
    constructor
    · rintro ⟨p,v⟩
      exact ⟨⟨next p (some false),fun _ _ a => v _ _ (.left a)⟩,
        ⟨next p (some true),fun _ _ a => v _ _ (.right a)⟩⟩
    rintro ⟨⟨p,l⟩,⟨q,r⟩⟩
    let v : Policy I := fun a => match a with
      | some false::z => p z
      | some true::z => q z
      | _ => none
    refine ⟨v,?_⟩
    intro i z a;cases a with
    | left w => exact l _ _ w
    | right w => exact r _ _ w
  | tick t ih =>
    rw [wins]
    constructor
    · rintro ⟨p,w⟩
      have after (i z) (a : t.Route i z) := w i _ (.step a)
      cases k : p [] with
      | some j =>
        refine .inl ⟨j,(ih _ _).mp ⟨next p none,?_⟩⟩
        intro i z a
        have r := after i z a;rw [play,k,soloPulse] at r;exact r
      | none =>
        cases h with
        | succ h =>
          refine .inr ⟨Nat.zero_lt_succ _,(ih _ _).mp ⟨next p none,?_⟩⟩
          intro i z a
          have r := after i z a;rw [play,k,boost] at r;exact r
        | zero =>
          have ne (s : Tree I) : Nonempty I := by
            induction s with
            | tip j => exact ⟨j⟩
            | tick _ x => exact x
            | fork _ _ x _ => exact x
          obtain ⟨j⟩ := ne t
          refine .inl ⟨j,(ih _ _).mp ⟨next p none,?_⟩⟩
          intro i z a
          have r := after i z a;rw [play,k] at r
          exact ⟨[],_,rfl,Nat.zero_le _,by simp [give,emptyLane r]⟩
    rintro (⟨j,x⟩|⟨a,y⟩)
    · obtain ⟨p,w⟩ := (ih _ _).mpr x
      let q : Policy I := fun z => match z with | [] => some j | _::l => p l
      refine ⟨q,?_⟩
      intro i z r;cases r with
      | step u =>
        rw [play,show q []=some j from rfl,soloPulse]
        exact w _ _ u
    obtain ⟨p,w⟩ := (ih _ _).mpr y
    let q : Policy I := fun z => match z with | [] => none | _::l => p l
    refine ⟨q,?_⟩
    intro i z r;cases r with
    | step u =>
      cases h with
      | zero => omega
      | succ h =>
        rw [play,show q []=none from rfl,boost]
        exact w _ _ u

end Tree
end Reveal
