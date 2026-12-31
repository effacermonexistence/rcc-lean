import EndToEnd

/- Adversarial extension to repeated ambiguous observations. We reuse
   TwinEffect.lifted and its approved first two edges, but give the
   physical outcomes and the evidence relation their own definitions.
   A=false, B=true. Do not attribute this extension to the original. -/
namespace AmbiguousPrefix
open Effect Carousel Rotation TwinEffect
def issued (_ : Bool) (x : Room × Bool) := x.1.turn=0
def paid (k : Bool) (x : Room × Bool) (_ : Action) (y : Room × Bool) :=
  if k then x.1.turn=0 ∧ y.2=true else x.1.turn=1 ∧ x.2=false

abbrev Event := Sample lifted init issued paid
def empty : Bool → Prop := fun _ => False
def allDue : Bool → Prop := fun _ => True

def first (v : Bool) : Event where
  pre := (init,empty)
  op := some (.reserve 0 1)
  dest := (b 0,v)
  reachable := .start ⟨rfl,rfl⟩
  edge := take 0

def second (v : Bool) : Event where
  pre := ((b 0,v),after (first v))
  op := some (.emit 0)
  dest := (c 0,false)
  reachable := .more (a:=(first v).op) (z:=()) (first v).reachable
    ⟨(first v).edge,rfl⟩
  edge := send 0

-- One possible channel: one bit reports whether B was live exactly
-- when A was paid. This relation is total. It is not an actuator log.
def obs (x : Event) (r : Bool) := (r=true ↔ (live x true ↔ doneAt x false))

theorem total : covered obs := by
  classical
  intro e
  exact ⟨decide (live e true ↔ doneAt e false),by simp [obs]⟩

theorem stageOne (v : Bool) :
    live (first v)=allDue ∧ obs (first v) false := by
  constructor
  · funext k; simp [live,first,allDue,issued,init,a,turn]
  simp [obs,live,doneAt,first,issued,paid,init,a,turn]

theorem stageTwo (v : Bool) :
    obs (second v) true ∧ live (second v) false ∧
    (live (second v) true ↔ v=false) ∧ (doneAt (second v) false ↔ v=false) := by
  cases v <;> simp [obs,live,after,doneAt,second,first,Meaning.nextDebt,
    Bridge.plant,issued,paid,init,empty,a,b,turn]

theorem keepAll : hold obs allDue false=allDue := by
  funext k; apply propext
  refine ⟨fun _ => trivial,fun _ => ⟨trivial,first false,(stageOne false).2,
    (stageOne false).1,?_⟩⟩
  cases k <;> simp [doneAt,paid,first,init,a,turn]

theorem alternative : live (second false)=allDue ∧ doneAt (second false) false := by
  have k := stageTwo false
  refine ⟨?_,k.2.2.2.mpr rfl⟩
  funext i;apply propext
  cases i
  · exact iff_of_true k.2.1 trivial
  exact iff_of_true (k.2.2.1.mpr rfl) trivial

theorem erased : ¬hold obs allDue true false := by
  rintro ⟨_,e,v,w,no⟩
  have h : live e true := by rw [w];trivial
  exact no ((v.mp rfl).mp h)

theorem unpaid : after (second true) false := by
  have k := stageTwo true
  exact ⟨k.2.1,fun e => Bool.noConfusion (k.2.2.2.mp e)⟩

-- Formal counterexample to removing separation from the previous
-- prefix theorem, even to get merely conservative repeated tracking.
theorem counterexample :
    ∃ x d, Replay obs (hold obs) x d ∧ x.2 false ∧ ¬d false := by
  have z : Replay obs (hold obs) (init,empty) empty := .start
  have m : Replay obs (hold obs) (second true).pre
      (hold obs (live (first true)) false) :=
    .more (first true) empty false z (stageOne true).2
  rw [(stageOne true).1,keepAll] at m
  have r := Replay.more (u:=hold obs) (second true) allDue true m (stageTwo true).1
  have all : (fun k => allDue k ∨ issued k (second true).pre.1)=allDue := by
    funext k;simp [allDue]
  rw [all] at r
  exact ⟨_,_,r,unpaid,erased⟩

theorem missingPremise : ¬separates obs := by
  obtain ⟨x,d,p,h,n⟩ := counterexample
  intro v;exact n (by rw [everyPrefix obs v x d p];exact h)

theorem stillQualified :
    OldAuthority.Evidence lifted ∧
    Charters.qualified (lifted.installed init) :=
  ⟨evidenceLift,newSeat 0 0 (Perpetual.base 0)⟩
end AmbiguousPrefix
