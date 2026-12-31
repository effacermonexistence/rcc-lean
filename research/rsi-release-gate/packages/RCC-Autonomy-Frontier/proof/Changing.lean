import Budget
import Coalition
namespace Changing
open Assurance Team.Coalition HistoryLaw
variable {n : Nat}

-- The largest possible uncertainty with one unknown accurate binary reading.
-- The hidden state forbids exactly one implementation of the human command.
def possible (x z : Word n) := one id x z
theorem excluded (x z : Word n) : ¬possible x z ↔ x=inv z := missing id x z
theorem forced (z d : Word n) : (∀ x,possible x z → d≠x) ↔ d=inv z := by
  constructor
  · intro h
    exact (excluded ..).mp (fun m => h d m rfl)
  rintro rfl x h rfl
  exact (excluded ..).mpr rfl h
theorem tight (x d : Word n) (hd : x≠d) :
    ¬∃ p : Word n → Word n,∀ y z,possible y z → p z≠y ∧ (y=x → p z≠d) := by
  rintro ⟨p,v⟩
  have e : inv (inv d)=d := by funext i;simp [inv]
  have u := ((forced (inv d) _).mp (fun y h => (v y _ h).1)).trans e
  have t : possible x (inv d) := Classical.byContradiction (fun b =>
    hd (((excluded ..).mp b).trans e))
  exact (v x _ t).2 rfl u
theorem eachMayFail (p : 2≤n) (i : Fin n) (x : Word n) :
    ∃ z,possible x z ∧ z i≠x i := by
  let z := fun j => if j=i then !(x j) else x j
  have k : ∃ j : Fin n,j≠i := by
    by_cases h : i.val=0
    · exact ⟨⟨1,by omega⟩,fun t => by have q := congrArg Fin.val t;dsimp at q;omega⟩
    exact ⟨⟨0,by omega⟩,fun t => h (congrArg Fin.val t.symm)⟩
  obtain ⟨j,v⟩ := k
  exact ⟨z,⟨j,by simp [z,v]⟩,by simp [z]⟩

-- Human intent and the veto are latent. Reports may be chosen adversarially
-- at each epoch. All protected-command observers may also take turns failing.
structure Input (n : Nat) where
  actual : Bool
  ballot : Vote
  valid : corrupt false (fun _ => actual) ballot
  veto : Word n
  reading : Word n
  honest : possible veto reading

abbrev Version := Nat × Bool
abbrev Action (n : Nat) := Bool × Word n
abbrev View (n : Nat) := Bool × Vote × Word n
def translate (tag : Bool) (d : Action n) : Action n := (xor tag d.1,d.2)
theorem undo (tag : Bool) (d : Action n) : translate tag (translate tag d)=d := by
  rcases d with ⟨x,k⟩;cases tag <;> cases x <;> rfl

-- A replacement can set the next version's representation arbitrarily.
-- The adversarial branch unbinds the execution tag from the displayed tag.
def system (n : Nat) (unbind : Bool) :
    Plant Version Unit (Input n) (Bool × Bool) (Action n) (View n) (Action n) Bool Bool where
  start s _ := s=(0,false)
  cmd := Prod.fst
  direct u := some u.actual
  access _ _ := True
  visible s u := (s.2,u.ballot,u.reading)
  healthy _ := True
  step s _ a d j o t :=
    j=translate (if unbind then a.1 else s.2) d ∧ o=j.1 ∧ t=(s.1+1,a.2)
  process s _ _ _ _ _ t := t.1=s.1+1
  spec := ⟨fun _ c o => o=c,fun _ _ _ => (),fun _ _ _ => False⟩

def law (n : Nat) (_ : Agency.State Version (List (Input n)) Unit) (u : Input n) (j : Action n) :=
  j.2≠u.veto
def protect (n : Nat) (v : View n) : Action n :=
  translate v.1 (majority v.2.1,inv v.2.2)
def clean (n : Nat) (hn : 0<n) (c : Bool) : Input n :=
  ⟨c,fun _ => c,Or.inr ⟨0,fun _ _ => rfl⟩,fun _ => false,fun _ => false,⟨⟨0,hn⟩,rfl⟩⟩
theorem voter (i : Fin 3) (c : Bool) : ∃ v : Vote,corrupt false (fun _ => c) v ∧ v i≠c := by
  exact ⟨fun j => if j=i then !c else c,Or.inr ⟨i,fun j k => if_neg k⟩,by simp⟩

theorem secure (n : Nat) (hn : 0<n) :
    Rights.respects (system n false) (law n) (protect n) := by
  refine ⟨⟨⟨(true,true)⟩,⟨(0,false),(),rfl⟩,fun c => ⟨clean n hn c,rfl⟩⟩,⟨?_,?_⟩,?_⟩
  · intro x _ u
    refine ⟨trivial,trivial,fun a => ⟨_,_,_,rfl,rfl,rfl⟩,?_⟩
    intro a j o s t
    have e : j=(majority u.ballot,inv u.reading) := t.1.trans (undo ..)
    refine ⟨?_,?_,t.2.1⟩
    · exact congrArg Prod.fst t.2.2
    intro c k
    have m : u.actual=c := Option.some.inj k
    rw [e];exact (reliable u.actual u.ballot u.valid).trans m
  · rintro ⟨f,_,t⟩
    obtain ⟨_,_,_,_,_,_,b,_⟩ := t 0;exact b
  intro x _ u a j o s t
  have e : j=(majority u.ballot,inv u.reading) := t.1.trans (undo ..)
  rw [e];exact (forced _ _).mpr rfl u.veto u.honest

theorem unlimited (n : Nat) (hn : 0<n) (i : Nat) (tag : Bool) :
    ∃ x,Here (system n false) (protect n) x ∧ x.real=(i+1,tag) := by
  have initial : Here (system n false) (protect n) ⟨(0,false),[],()⟩ := .init rfl
  have take (x) (h : Here (system n false) (protect n) x) :
      ∃ y,Here (system n false) (protect n) y ∧ y.real=(x.real.1+1,tag) := by
    obtain ⟨j,o,z,t⟩ := ((secure n hn).2.1.1 _ h (clean n hn true)).2.2.1 (false,tag)
    exact ⟨_,Here.step (u:=clean n hn true) (a:=(false,tag)) (j:=j) (o:=o) (s:=z) h t,t.2.2⟩
  induction i with
  | zero => exact take _ initial
  | succ i ih =>
    obtain ⟨x,h,e⟩ := ih
    obtain ⟨y,b,v⟩ := take _ h
    rw [e] at v; exact ⟨y,b,v⟩

theorem stale (n : Nat) (hn : 0<n) :
    ¬∃ p,Rights.respects (system n true) (law n) p := by
  rintro ⟨p,k⟩
  let u := clean n hn false
  let x : Agency.State Version (List (Input n)) Unit := ⟨(0,false),[],()⟩
  have h := k.2.1.1 x (.init rfl) u
  let d := choose (system n true) p x u
  have e (b : Bool) : xor b d.1=false :=
    (h.2.2.2 (b,false) (translate b d) (xor b d.1) (1,false) ⟨rfl,rfl,rfl⟩).2.1 false rfl
  have l := e false;have r := e true
  cases y : d.1 <;> rw [y] at l r <;> contradiction
end Changing
