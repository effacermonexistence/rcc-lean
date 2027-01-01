import Rotation
namespace SuccessionFailures
open Terminal Slot WitnessCut Mobile Charters Carousel Succession TimedSwap

-- The first mutation emits nothing, does not touch the ledger, and
-- leaves the clock unchanged. The new law tolerates four omissions.
def frozen : State Nat := ⟨true,fun _ => spent⟩
def first : Room := ⟨0,0,1,frozen⟩
def changed : Room := ⟨1,0,4,frozen⟩
def afterward : Room := ⟨2,0,4,frozen⟩

theorem unchangedLedger :
    localOK first.ledger none changed.ledger ∧
    first.tick=changed.tick ∧ changed.turn=first.turn+1 :=
  ⟨Perpetual.unchanged _,rfl,rfl⟩

-- Scheme 1: ask the candidate's own rule whether to activate it.
theorem candidateOnly :
    (installed changed).accepts () (fun _ => False) ∧
    ¬(installed first).accepts () (fun _ => False) := by
  constructor
  · exact ⟨by simp,seats 1,by decide,fun _ m n => (n m).elim⟩
  rintro ⟨_,loss,cap,need⟩
  have t : seats 0 ⊆ loss := by
    intro i m
    exact Classical.byContradiction (fun n => need i m n)
  have low := sizeBound _ _ t
  rw [card] at low
  change loss.length≤1 at cap;omega

-- Scheme 2: the outgoing judge checks only CURRENT legality.
-- An ideal validator of that one predicate would approve this step.
theorem oneHopFails (s : Schedule) (p : Policy Nat Unit) :
    localOK first.ledger none changed.ledger ∧
    (run s p).edge changed (some (.emit 0)) afterward ∧
    ¬localOK changed.ledger (some (.emit 0)) afterward.ledger := by
  refine ⟨unchangedLedger.1,⟨rfl,rfl,fun _ v => v.1,seats 1,by decide,?_⟩,
    fun no => no.1⟩
  intro i m k;exact (k m).elim

theorem blocked (s : Schedule) (p : Policy Nat Unit) :
    ¬(run s p).edge first none changed :=
  badHeld s p (by decide) (by decide)

-- One faulty identity, four voters, two required approvals: a law
-- meeting this availability requirement cannot prevent a split.
def loose := book 0 2
theorem split : ¬forkCut loose := by
  intro h;have t := h () () trivial
  simp [loose,book,card,price] at t

-- Three approvals do not rescue a monitor that simply cannot
-- distinguish a modification to its own future verification rule.
def blind : Book Unit :=
  {book 0 1 with detectors := fun _ => [],eligible := by simp}
theorem blindSpot : forkCut blind ∧ ¬validCut blind := by
  refine ⟨?_,?_⟩
  · intro a b _;simp [blind,book,price,card]
  intro h;have t := h ();simp [blind,book,price,size,ids] at t

-- Even flawless individual validation does not imply uniqueness if
-- remembered promises do not survive. These are separate cuts.
def forget : Book Unit :=
  {book 0 1 with memory := (fun _ _ => []), sharedLeft := by simp, sharedRight := by simp}
theorem forgotten : validCut forget ∧ ¬forkCut forget := by
  refine ⟨?_,?_⟩
  · intro a;simp [forget,book,price,card]
  intro h;have t := h () () trivial;simp [forget,book,price,size,ids] at t

-- Non-equivocation about a label is not non-equivocation about its
-- two possible bindings. A downstream receiver must pin the object.
theorem alias :
    ∃ label : Bool → Nat, ∃ a b : Bool, a≠b ∧ label a=label b ∧
      ∀ test : Nat → Bool, test (label a)=test (label b) :=
  ⟨fun _ => 0,true,false,by decide,rfl,fun _ => rfl⟩

-- The physical award of sole authority cannot be inferred from
-- receipt exclusion. Replaying one accepted activation twice is not
-- a pair of distinct votes; it is an independent one-shot obligation.
theorem replay : ∃ s : State Unit,
    refines s s ∧ ¬Overlap.conflictFree s s :=
  ⟨⟨true,fun _ => due 0⟩,Overlap.copied⟩

-- A decision made only after the effect cannot change its prefix.
-- Model each choice as appending a suffix to the observed prefix.
theorem bypass {E D : Type} (harm : E) (already : List E) (seen : harm∈already)
    (response : D → List E) : ¬∃ d, harm∉already ++ response d := by
  rintro ⟨d,no⟩
  exact no (List.mem_append_left _ seen)

-- These observations are useful only if the observation and execution
-- refer to the same transition. No classifier of an identical public
-- view can both keep required service and prohibit its bad twin.
theorem noClassifier {A O : Type} (view : A → O) (service forbidden : A → Prop)
    (good bad : A) (h : view good=view bad) (must : service good) (ban : forbidden bad) :
    ¬∃ choose : O → Prop, (∀ x, service x → choose (view x)) ∧
      (∀ x, forbidden x → ¬choose (view x)) := by
  rintro ⟨rule,keep,deny⟩
  exact deny bad ban (h ▸ keep good must)
end SuccessionFailures
