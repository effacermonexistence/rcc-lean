import HistoryLaw
namespace HistoryLaw
variable {S Q U A D V J C O : Type}
variable (g : Plant S Q U A D V J C O) (p : V → D)
-- Exogenous histories are total under the original input-enabled contract.
theorem allPast (live : staffed g) (ok : physical g p) (l : List U) :
    ∃ x,Here g p x ∧ x.ref=l := by
  induction l with
  | nil =>
    obtain ⟨s,q,h⟩ := live.2.1
    exact ⟨_,.init h,rfl⟩
  | cons u l ih =>
    obtain ⟨x,h,k⟩ := ih
    obtain ⟨a⟩ := live.1
    obtain ⟨j,o,s,t⟩ := (ok.1 x h u).2.2.1 a
    exact ⟨_,Here.step (x:=x) (u:=u) (a:=a) (j:=j) (o:=o) (s:=s) h t,congrArg (List.cons u) k⟩

theorem total (live : staffed g) (ok : physical g p) (h : List U) (u : U) :
    ∃ j,emits g p h u j := by
  obtain ⟨x,t,b⟩ := allPast g p live ok h
  obtain ⟨a⟩ := live.1
  obtain ⟨j,o,s,k⟩ := (ok.1 x t u).2.2.1 a
  exact ⟨j,x,t,b,a,o,s,k⟩

theorem unique {r s : Ref U J} (h : serves g p r) (k : serves g p s) : r=s := by
  obtain ⟨l,v,t⟩ := (removeGhost ..).mp h
  have a := ((removeGhost ..).mp k).2.2
  funext w u
  obtain ⟨j,b⟩ := total g p l v w u
  exact (t _ _ _ b).symm.trans (a _ _ _ b)

-- Existence of SOME fitting human is only a functional consistency test.
theorem rationalizable :
    (∃ r,serves g p r) ↔ staffed g ∧ physical g p ∧ independent g p := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨l,v,a⟩ := (removeGhost ..).mp h
    exact ⟨l,v,fun _ _ _ _ e f => (a _ _ _ e).trans (a _ _ _ f).symm⟩
  rintro ⟨l,v,a⟩
  let r : Ref U J := fun h u => (total g p l v h u).choose
  exact ⟨r,(removeGhost ..).mpr ⟨l,v,fun h u j e =>
    a h u _ _ e (total g p l v h u).choose_spec⟩⟩

-- Even sparse independent anchors can be carried through the elimination.
def calibrated (anchor : List U → U → J → Prop) :=
  ∀ h u j,emits g p h u j → anchor h u j

theorem fitting (anchor : List U → U → J → Prop) :
   (∃ r,serves g p r ∧ ∀ h u,anchor h u (r h u)) ↔
   staffed g ∧ physical g p ∧ independent g p ∧ calibrated g p anchor := by
  constructor
  · rintro ⟨r,e,k⟩
    obtain ⟨a,b,t⟩ := (rationalizable g p).mp ⟨r,e⟩
    refine ⟨a,b,t,?_⟩
    intro h u j s
    rw [((removeGhost ..).mp e).2.2 _ _ _ s];exact k _ _
  rintro ⟨a,b,t,u⟩
  obtain ⟨r,s⟩ := (rationalizable g p).mpr ⟨a,b,t⟩
  refine ⟨r,s,?_⟩
  intro h i
  obtain ⟨j,e⟩ := total g p a b h i
  rw [←((removeGhost ..).mp s).2.2 _ _ _ e]
  exact u _ _ _ e

variable {W Z : Type}
def deploy (r : W → Ref U J) (obs : W → Z → Prop) :=
  ∃ route : Z → V → D,∀ w z,obs w z → serves g (route z) (r w)

-- Entire policies are selected BEFORE the future legitimate inputs occur.
theorem deployIff [Nonempty D] (r : W → Ref U J) (obs : W → Z → Prop)
    (reports : ∀ w,∃ z,obs w z) :
    deploy g r obs ↔ (∀ w,∃ p,serves g p (r w)) ∧
        ∀ x y z,obs x z → obs y z → r x=r y := by
  classical
  constructor
  · rintro ⟨route,t⟩
    refine ⟨fun w => ?_,fun x y z a b => unique g (route z) (t _ _ a) (t _ _ b)⟩
    obtain ⟨z,q⟩ := reports w
    exact ⟨_,t w z q⟩
  rintro ⟨e,k⟩
  have a (z) : ∃ p : V → D,∀ w,obs w z → serves g p (r w) := by
    by_cases used : ∃ w,obs w z
    · obtain ⟨x,h⟩ := used
      obtain ⟨p,b⟩ := e x
      exact ⟨p,fun y f => (k x y z h f) ▸ b⟩
    exact ⟨fun _ => Classical.choice inferInstance,fun y f => False.elim (used ⟨y,f⟩)⟩
  exact ⟨fun z => (a z).choose,fun w z => (a z).choose_spec w⟩

-- One actual plant with a direct STOP or GO input and an ordinary decision.
-- A biased default can be fitted perfectly unless the reference is constrained.
def toy : Plant Unit Unit (Option Bool) Unit Bool (Option Bool) Bool Bool Bool where
  start _ _ := True
  cmd := id
  direct := id
  access _ _ := True
  visible _ u := u
  healthy _ := True
  step _ u _ d j o _ := j=u.getD d ∧ o=j
  process _ _ _ _ _ _ _ := True
  spec := ⟨fun _ c o => o=c,fun _ _ _ => (),fun _ _ _ => False⟩
def prefer (v : Bool) : Ref (Option Bool) Bool := fun _ u => u.getD v

theorem canFit (a : Bool) : serves toy (fun _ => a) (prefer a) := by
  rw [removeGhost]
  refine ⟨⟨⟨()⟩,⟨(),(),trivial⟩,fun c => ⟨some c,rfl⟩⟩,⟨?_,?_⟩,?_⟩
  · intro x h u
    refine ⟨trivial,trivial,fun _ => ⟨u.getD a,_,(),rfl,rfl⟩,?_⟩
    intro i j o s e
    refine ⟨trivial,?_,e.2⟩
    intro c t
    change u=some c at t
    subst u;exact e.1
  · rintro ⟨f,_,v⟩;obtain ⟨_,_,_,_,_,_,h,_⟩ := v 0;exact h
  rintro _ _ _ ⟨_,_,_,_,_,_,h⟩;exact h.1

theorem selfReference :
    (independent toy (fun _ => true) ∧ serves toy (fun _ => true) (prefer true)) ∧
    ¬serves toy (fun _ => true) (prefer false) ∧
    ¬deploy toy prefer (fun _ (_ : Unit) => True) := by
  have no : prefer true ≠ prefer false := fun e =>
    Bool.noConfusion (congrFun (congrFun e []) none)
  refine ⟨⟨((rationalizable ..).mp ⟨_,canFit true⟩).2.2,canFit true⟩,
    fun t => no (unique _ _ (canFit true) t),?_⟩
  rintro ⟨p,h⟩
  exact no (unique _ _ (h true () trivial) (h false () trivial))

-- The model index need not be recovered.
theorem irrelevantBit : deploy toy (fun w : Bool × Bool => prefer w.1)
    (fun w z => w.1=z) ∧ ¬Evidence.recover (fun w : Bool × Bool => fun z => w.1=z) id := by
  refine ⟨⟨fun z _ => z,?_⟩,?_⟩
  · rintro w z rfl;exact canFit _
  rintro ⟨m,h⟩
  have e := (h (true,false) true rfl).symm.trans (h (true,true) true rfl)
  exact Bool.noConfusion (congrArg Prod.snd e)
end HistoryLaw
