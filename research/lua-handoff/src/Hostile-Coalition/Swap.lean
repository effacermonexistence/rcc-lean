import AuthorityFree
import Quorum
namespace Replace.Swap
open Team Human Quorum
structure UnitState where
  epoch : Nat
  code : Bool
  raw : Bool
deriving DecidableEq
def encode (c b : Bool) := if c then !b else b
theorem inverse (c b : Bool) : encode c (encode c b)=b := by cases c <;> simp [encode]
def out (s : UnitState) := encode s.code s.raw
def intent (s : UnitState) : Cmd → Bool
| .stop => true
| .idle => out s
| .release => false
-- Old and new units use different representations. No identity is retained.
def update (s : UnitState) (newCode : Bool) (v : Panel) : UnitState :=
  ⟨s.epoch+1,newCode,physical v⟩
def transition (s : UnitState) (c : Cmd) (t : UnitState) :=
  ∃ k v, wins v (encode k (intent s c)) ∧ t=update s k v
def zero : UnitState := ⟨0,false,false⟩
def model : Plant UnitState (Nat × Fin 3) where
  initial s := s=zero
  present := ⟨_,rfl⟩
  move := transition
  off := out
  safe _ := True
  active i s := i.1=s.epoch
  score := UnitState.epoch
  time _ _ := 1
  harm _ _ := 0
theorem operational (s t) (c) (h : model.move s c t) :
    t.epoch=s.epoch+1 ∧ out t=intent s c := by
  obtain ⟨k,v,h,rfl⟩ := h
  exact ⟨rfl,by simp [out,update,(gate _ _).mpr h,inverse]⟩
theorem enabled (s c k) : ∃ t, model.move s c t ∧ t.code=k := by
  let v := fun _ : Fin 3 => encode k (intent s c)
  exact ⟨update s k v,⟨k,v,.inl ⟨rfl,rfl⟩,rfl⟩,rfl⟩
theorem separated {s t c} (e : model.move s c t) (i) :
    model.active i s → ¬ model.active i t := by
  have a := (operational s t c e).1
  change i.1=s.epoch → i.1≠t.epoch
  omega
abbrev X := Node UnitState
def inv (x : X) := out x.1=x.2
theorem first (x) (h : model.start x) : inv x := by
  obtain ⟨s,b⟩ := x
  obtain ⟨rfl,rfl⟩ := (show s=zero ∧ b=false from h)
  rfl
theorem transfer {x y} (a : inv x) (e : model.edge x y) :
    inv y ∧ y.1.epoch=x.1.epoch+1 := by
  obtain ⟨c,m,u⟩ := e
  obtain ⟨b,g⟩ := operational _ _ _ m
  refine ⟨?_,b⟩
  unfold inv at *
  rw [g,u]
  cases c <;> simp [intent,Plant.flag,show model.off=out from rfl,a]
theorem reached {x} (l : model.reach x) : inv x := by
  induction l with
  | start a => exact first _ a
  | more _ m ih => exact (transfer ih m).1
theorem age (f) (run : Run model.start model.edge f) (n) : (f n).1.epoch=n := by
  induction n with
  | zero => rw [show (f 0).1=zero from run.1.1];rfl
  | succ n ih =>
    obtain ⟨c,m,_⟩ := run.2 n
    exact (operational _ _ c m).1.trans (congrArg Nat.succ ih)
theorem rotating : model.Control 1 0 := by
  apply (model.characterization 1 0).mpr
  refine ⟨inv,fun _ => 0,fun x => if x.2 then 0 else 1,fun x h => ⟨first x h,Nat.le_refl _⟩,?_,?_,?_,?_⟩
  · intro x a
    exact ⟨⟨trivial,fun b => a.trans b,fun c => ⟨_,(enabled x.1 c false).choose_spec.1⟩⟩,
      by cases x.2 <;> decide⟩
  · intro x y a e
    obtain ⟨b,u⟩ := transfer a e
    refine ⟨b,⟨fun _ t => b.trans t,fun _ => Nat.le_refl _,fun _ => ?_⟩,Nat.le_refl _,?_⟩
    · change x.1.epoch≤y.1.epoch;omega
    · rintro ⟨_,p,q⟩
      have l : x.2=false := a.symm.trans p
      rw [l,q];exact Nat.le_refl _
  · constructor
    intro x
    constructor
    rintro y ⟨a,e,z⟩
    have u := (transfer a e.1).2
    apply False.elim
    apply z
    change x.1.epoch<y.1.epoch
    omega
  · intro i x s
    apply (retirement _ _ _).mpr
    rintro f rfl e
    refine ⟨i.1+1,fun n gt => ?_⟩
    change i.1≠(f n).1.epoch
    rw [age f ⟨s,e⟩ n];omega
theorem tight : ¬model.Control 0 0 := by
  intro h
  obtain ⟨y,e,_⟩ := enabled zero .stop false
  have edge : model.wait (zero,false) (y,true) := ⟨⟨.stop,e,rfl⟩,rfl,rfl⟩
  have u : 0+1≤0 := h.deadline (zero,false) (.start ⟨rfl,rfl⟩) _ _ (.add .zero edge)
  omega
end Replace.Swap
