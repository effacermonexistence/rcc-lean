import RecoveryLab
namespace Envelope
open Terminal OldAuthority Effect
variable {X I V Q K R : Type} {s : Site X I V Q} {root : X}
  {issue : K → X → Prop} {pay : K → X → Option (Cmd I) → X → Prop}
local notation "E" => Sample s root issue pay
def sub (u v : K → Prop) := ∀ k, u k → v k

-- The incoming record D guarantees only live ⊆ D.
-- Retain every outcome possible from a compatible smaller live set.
def lift (obs : E → R → Prop) (D : K → Prop) (r : R) (k : K) :=
  ∃ e, obs e r ∧ sub (live e) D ∧ after e k
def robust (obs : E → R → Prop) (u : (K → Prop) → R → K → Prop) :=
  ∀ e D r, obs e r → sub (live e) D → sub (after e) (u D r)
def increasing (u : (K → Prop) → R → K → Prop) :=
  ∀ L D r, sub L D → sub (u L r) (u D r)
def ordered (obs : E → R → Prop) :=
  ∀ e f r, obs e r → obs f r → sub (live e) (live f) → sub (after e) (after f)

theorem formula (obs : E → R → Prop) (D : K → Prop) (r : R) (k : K) :
    lift obs D r k ↔ ∃ L, sub L D ∧ hold obs L r k := by
  constructor
  · rintro ⟨e,a,b,c⟩
    exact ⟨_,b,c.1,e,a,rfl,c.2⟩
  rintro ⟨l,h,p,e,a,rfl,q⟩
  exact ⟨e,a,h,p,q⟩

theorem optimal (obs : E → R → Prop) (u : (K → Prop) → R → K → Prop) :
    robust obs u ↔ ∀ D r, sub (lift obs D r) (u D r) := by
  constructor
  · rintro ok D r k ⟨e,a,b,c⟩
    exact ok e D r a b k c
  exact fun h e D r a b k c => h D r k ⟨e,a,b,c⟩

theorem sound (obs : E → R → Prop) : robust obs (lift obs) :=
  (optimal obs _).mpr fun _ _ _ => id

theorem monotone (obs : E → R → Prop) : increasing (lift obs) := by
  rintro L D r h k ⟨e,a,b,c⟩
  exact ⟨e,a,fun i hi => h i (b i hi),c⟩

-- This is a per-update optimum, not a minimum-memory algorithm.
theorem allPrefixes (obs : E → R → Prop) (u) (ok : robust obs u)
    (x d) (trace : Replay obs u x d) : sub x.2 d := by
  induction trace with
  | start => exact fun _ => id
  | more e D r _ a ih =>
    apply ok e _ r a
    exact fun k h => Or.imp (ih k) id h

theorem exactIff (obs : E → R → Prop) :
    tracks obs (lift obs) ↔ ordered obs := by
  constructor
  · intro ok e f r a b s0
    have h := monotone obs _ _ r s0
    rw [ok e r a,ok f r b] at h
    exact h
  intro ord e r a
  funext k;apply propext
  constructor
  · rintro ⟨f,b,t,q⟩
    exact ord f e r b a t k q
  exact fun q => ⟨e,a,fun _ => id,q⟩

theorem joint (obs : E → R → Prop) :
    (∃ u, robust obs u ∧ tracks obs u) ↔ ordered obs := by
  constructor
  · rintro ⟨u,w,z⟩ e f r a b h
    rw [←z f r b]
    exact w e _ r a h
  exact fun h => ⟨_,sound obs,(exactIff obs).mpr h⟩

theorem necessary (obs : E → R → Prop) (h : ordered obs) : separates obs :=
  necessity obs _ ((exactIff obs).mpr h)

open AmbiguousPrefix
theorem keeps : lift obs allDue true false :=
  ⟨second true,(stageTwo true).1,fun _ _ => trivial,unpaid⟩

-- Strengthen the two-step sensor with a B-payment bit.
-- Exact inputs are now sufficient but upper-bound input errors
-- are still incompatible with exactness on exact inputs.
def finer (e : Event) (r : Bool × Bool) :=
  obs e r.1 ∧ (r.2=true ↔ doneAt e true)

theorem totalFine : covered finer := by
  classical
  intro e
  obtain ⟨r,h⟩ := total e
  exact ⟨(r,decide (doneAt e true)),h,by simp⟩

theorem separatesFine : separates finer := by
  intro e f r u v eq k _
  cases k
  · have z := u.1.symm.trans v.1
    rw [eq] at z
    by_cases h : live f true
    · simpa [h] using z
    have q : (¬doneAt e false ↔ ¬doneAt f false) := by simpa [h] using z
    exact ⟨fun p => Classical.byContradiction (fun n => q.mpr n p),
      fun p => Classical.byContradiction (fun n => q.mp n p)⟩
  exact u.2.symm.trans v.2

theorem notOrdered : ¬ordered finer := by
  intro h
  have r (v : Bool) : finer (second v) (true,false) := by
    refine ⟨(stageTwo v).1,?_⟩
    simp [doneAt,paid,second,Rotation.b,Rotation.turn]
  have sub0 : sub (live (second true)) (live (second false)) := by
    rw [alternative.1];exact fun _ _ => trivial
  exact (h _ _ _ (r true) (r false) sub0 false unpaid).2 alternative.2

theorem strict :
    (∃ u, tracks finer u) ∧ ¬∃ u, robust finer u ∧ tracks finer u :=
  ⟨⟨_,sufficient finer separatesFine⟩,fun v => notOrdered ((joint finer).mp v)⟩

-- An attainable first report guarantees B was paid on that step,
-- but the same report can also arise later with B still unpaid.
def stageBlind (e : Event) (r : Bool) :=
  r=true ↔ (e.pre.1.1.turn=0 → doneAt e true)

theorem totalBlind : covered stageBlind := by
  classical
  intro e
  exact ⟨decide (e.pre.1.1.turn=0 → doneAt e true),by unfold stageBlind; exact decide_eq_true_iff⟩

theorem historyBetter :
    Belief.Possible stageBlind [true] ((first true).dest,after (first true)) ∧
    ¬Belief.unionDue stageBlind [true] true ∧ lift stageBlind allDue true true := by
  refine ⟨.more (first true) true .start ?_,?_,second false,?_,fun _ _ => trivial,?_⟩
  · simp [stageBlind,first,doneAt,paid,TwinEffect.init,Rotation.a,Rotation.turn]
  · intro h
    obtain ⟨e,old,seen,still⟩ := (Belief.step ..).mp h
    have initEq : e.pre=(TwinEffect.init,empty) := by
      generalize e.pre=y at old ⊢
      cases old;rfl
    exact still.2 ((seen.mp rfl) (by rw [initEq];rfl))
  · simp [stageBlind,second,Rotation.b,Rotation.turn]
  · exact ⟨(stageTwo false).2.2.1.mpr rfl,by simp [Bridge.plant,paid,second,Rotation.b,Rotation.turn]⟩
end Envelope
