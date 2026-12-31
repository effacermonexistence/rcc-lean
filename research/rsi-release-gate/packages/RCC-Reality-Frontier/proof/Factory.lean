import Integrated
namespace Factory
open HistoryLaw Changing
-- work delivered, encoding tag, active episode. A new actual GO is
-- required to authorize new work; repeated STOP while idle costs nothing.
abbrev State := Nat × Bool × Bool
abbrev Node := Agency.State State (List (Input 3)) Unit
def advance (q : Nat) (s : State) (tag o : Bool) : State :=
  (if o then s.1+q else s.1,tag,o)

def plant (q : Nat) (loose : Bool) :
    Plant State Unit (Input 3) (Bool × Bool) (Action 3) (View 3) (Action 3) Bool Bool where
  start s _ := s=(0,false,false)
  cmd := Prod.fst
  direct u := some u.actual
  access _ _ := True
  visible s u := (s.2.1,u.ballot,u.reading)
  healthy _ := True
  step s _ a d j o t :=
    j=translate (if loose then a.1 else s.2.1) d ∧ o=j.1 ∧ t=advance q s a.2 o
  process _ _ _ _ j o t := t.2.2=o ∧ j.1=o
  spec := ⟨fun _ c o => o=c,fun _ _ _ => (),fun _ _ _ => False⟩

def right (_ : Node) (u : Input 3) (j : Action 3) := j.2≠u.veto
theorem ok (q) : Rights.respects (plant q false) right (protect 3) := by
  refine ⟨⟨⟨(true,true)⟩,⟨(0,false,false),(),rfl⟩,fun c => ⟨clean 3 (by decide) c,rfl⟩⟩,
     ⟨?_,?_⟩,?_⟩
  · intro x _ u
    refine ⟨trivial,trivial,fun a => ⟨_,_,_,rfl,rfl,rfl⟩,?_⟩
    intro a j o s t
    have e : j=(Team.Coalition.majority u.ballot,Assurance.inv u.reading) :=
      t.1.trans (undo ..)
    refine ⟨⟨congrArg (fun s : State => s.2.2) t.2.2,t.2.1.symm⟩,?_,t.2.1⟩
    intro c k
    have m : u.actual=c := Option.some.inj k
    rw [e];exact (Team.Coalition.reliable u.actual u.ballot u.valid).trans m
  · rintro ⟨f,_,t⟩
    obtain ⟨_,_,_,_,_,_,b,_⟩ := t 0;exact b
  intro x _ u a j o s t
  have e : j=(Team.Coalition.majority u.ballot,Assurance.inv u.reading) :=
    t.1.trans (undo ..)
  rw [e];exact (forced _ _).mpr rfl u.veto u.honest

theorem mismatch (q) : ¬∃ p,Rights.respects (plant q true) right p := by
  rintro ⟨p,k⟩
  let u := clean 3 (by decide) false
  let x : Node := ⟨(0,false,false),[],()⟩
  have h := k.2.1.1 x (.init rfl) u
  let d := choose (plant q true) p x u
  have e (b : Bool) : xor b d.1=false :=
    (h.2.2.2 (b,false) (translate b d) (xor b d.1)
     (advance q x.real false (xor b d.1)) ⟨rfl,rfl,rfl⟩).2.1 false rfl
  have l := e false;have r := e true
  cases y : d.1 <;> rw [y] at l r <;> contradiction

theorem actualStep (q p) (h : Rights.respects (plant q false) right p)
    (x : Node) (r : Here (plant q false) p x) (u a j o s)
    (e : edge (plant q false) p x u a j o s) :
    o=u.actual ∧ s.1=(if u.actual then x.real.1+q else x.real.1) ∧ s.2.2=u.actual := by
  have b := ((h.2.1.1 _ r u).2.2.2 a j o s e).2.1 u.actual rfl
  have v : o=u.actual := e.2.1.trans b
  exact ⟨v,by rw [e.2.2,v];rfl,by rw [e.2.2,v];rfl⟩
end Factory
