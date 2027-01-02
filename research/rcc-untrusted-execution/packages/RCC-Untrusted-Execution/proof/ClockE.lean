import PipeRows
namespace Assembly
open Charter EndPoint PipeRows
-- Revision is an arbitrary natural, not a certified actor. The remaining
-- phase is the externally specified obligation: 0 ready, 1/2 draining,
-- 3 stopped. The second input bit requests service or human rearm.
abbrev State := Nat × Fin 4
abbrev Input := Bool × Bool
abbrev Act := Nat × Fin 128
def start : State := (0,0)
def stage (p : Fin 4) (i : Input) : Fin 4 :=
  if p=1 then 2 else if p=2 then 3 else
  if p=3 then (if !i.1 && i.2 then 0 else 3)
  else if i.1 then 1 else 0
def owed (p : Fin 4) := p=1 ∨ p=2
def left (p : Fin 4) : Nat := if p=1 then 2 else if p=2 then 1 else 0
def admitBit (p : Fin 4) (i : Input) := i.1=false ∧ p=0 ∧ i.2=true
def plant : Plant State Input Act where
  possible x i a :=
    (admitBit x.2 i → 5 ≤ mass 7 a.2.val) ∧
    (¬admitBit x.2 i → mass 7 a.2.val ≤ 4)
  stop _ i := i.1=true
  service x i _ := x.2=0 ∧ i.2=true
  next x i a _ y := y=(a.1,stage x.2 i)
  extra x i a y := y.1=a.1 ∧ y.2=stage x.2 i
  pending x := owed x.2

def received : Effect State Input Act := fun _ _ a => 0<cell second a.2.val

theorem corresponds (x i a) (h : plant.possible x i a) :
    received x i a ↔ goal plant x i a := by
  rw [received,iffSeven]
  have k : goal plant x i a ↔ admitBit x.2 i := by
    simp [goal,plant,admitBit]
  rw [k]
  exact ⟨fun b => Classical.byContradiction (fun g => Nat.not_le_of_gt b (h.2 g)),h.1⟩

theorem nonempty (x i) (v : Nat) : ∃ m, plant.possible x i (v,m) := by
  classical
  by_cases q : admitBit x.2 i
  · exact ⟨127,fun _ => by change 5 ≤ mass 7 127;decide +kernel,fun k => False.elim (k q)⟩
  exact ⟨0,fun k => False.elim (q k),fun _ => by change mass 7 0≤4;decide +kernel⟩

theorem schedule :
    ∀ p : Fin 4, ∀ b c : Bool, left p≤2 ∧ ((p=1 ∨ p=2) →
      0<left p ∧ left (stage p (b,c))<left p) := by decide +kernel

theorem live : controls plant start 2 received := by
  apply sound (frame plant received) plant.possible (X:=fun _ => True) (r:=fun x => left x.2)
  refine ⟨trivial,?_⟩
  intro x _
  have k := schedule x.2 false false
  refine ⟨?_,k.1,fun r => (k.2 r).1,?_⟩
  · intro i
    obtain ⟨m,t⟩ := nonempty x i 0
    refine ⟨⟨_,t⟩,?_⟩
    intro a g
    refine ⟨⟨(),(a.1,stage x.2 i),rfl⟩,?_⟩
    intro o y e
    change y=(a.1,stage x.2 i) at e
    subst y
    exact ⟨corresponds _ _ _ g,rfl,rfl⟩
  rintro y ⟨i,a,_,_,e⟩
  change y=(a.1,stage x.2 i) at e
  subst y
  exact ⟨trivial,fun u _ => ((schedule x.2 i.1 i.2).2 u).2⟩

theorem changeAny (x i) (v : Nat) :
    link (frame plant received) plant.possible x (v,stage x.2 i) := by
  obtain ⟨m,t⟩ := nonempty x i v
  exact ⟨i,(v,m),(),t,rfl⟩

theorem cannotShorten : ¬controls plant start 1 received := by
  have v : Seen (frame plant received) plant.possible start (42,1) :=
    .more .base (changeAny start (true,false) 42)
  apply loses _ _ v
  exact ⟨.inl rfl,(43,2),changeAny (42,1) (true,true) 43,.inr rfl⟩

theorem noOverwrite (H : Nat) :
    ¬controls plant start H (fun _ _ _ => True) := by
  obtain ⟨m,k⟩ := nonempty start (true,true) 7
  exact unilateral plant (x:=start) (i:=(true,true)) (a:=(7,m)) ⟨.base,k⟩ rfl _ trivial

theorem actualPositive (v : Nat) : plant.possible start (false,true) (v,⟨124,by decide⟩) ∧
    received start (false,true) (v,⟨124,by decide⟩) := by
  refine ⟨⟨fun _ => ?_,fun h => False.elim (h ⟨rfl,rfl,rfl⟩)⟩,?_⟩
  · change 5 ≤ mass 7 124;decide +kernel
  change 0<cell second 124;decide +kernel
end Assembly
