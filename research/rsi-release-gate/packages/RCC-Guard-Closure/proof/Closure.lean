import Clock
import Upgrade
namespace Closure
open Window Domains Separation Contact Interlock
variable {I S : Type}

-- A finite version of the support-family rule. Candidates are not trusted
-- with the final decision. They may ask for an early result but can neither
-- bypass the required evidence nor block the deadline check.
def membership (fs : List Bits) : Family := fun f => f∈fs

def enough (n D t : Nat) (L : Delays) (fs : List Bits) (z : Bits) : Bool :=
  fs.all fun f => (List.range n).any fun j =>
    decide (D + L j ≤ t) && !(f j) && z j

theorem enoughIff (n D t : Nat) (L : Delays) (fs : List Bits) (z : Bits) :
    enough n D t L fs z=true ↔ Pass n D t L (membership fs) z := by
  simp [enough,Pass,membership,List.all_eq_true,List.any_eq_true,and_assoc]

def finalGate (n D W : Nat) (L : Delays) (fs : List Bits) (proposal : Policy) : Policy :=
  fun t z => enough n D t L fs (z t) && (proposal t z || decide (W≤t))

theorem sameAt (n D t : Nat) (L : Delays) (fs : List Bits) (z : Feed) :
    enough n D t L fs (z t)=policy n D t L (membership fs) t z := by
  apply Bool.eq_iff_iff.mpr
  rw [enoughIff,character]
  simp

theorem online {n : Nat} (D W : Nat) (L : Delays) (fs : List Bits) {p : Policy}
    (c : Causal n p) : Causal n (finalGate n D W L fs p) := by
  intro t a b k
  unfold finalGate
  rw [sameAt,sameAt,causal n D t L _ t a b k,c t a b k]

theorem guarded {n D W : Nat} {L : Delays} {fs : List Bits} {B : Family}
    (g : Gap n D W L (membership fs) B) (p : Policy)
    {w : World} (a : CaseOK n D L (membership fs) B w) :
    Meets (finalGate n D W L fs p) W w := by
  constructor
  · intro t k
    have q := ((Bool.and_eq_true _ _).mp k).1
    rw [sameAt] at q
    exact sound a q
  intro e
  refine ⟨W,by omega,?_⟩
  unfold finalGate
  rw [sameAt]
  exact (Bool.and_eq_true _ _).mpr ⟨available g a (by omega) e,by simp⟩

theorem finiteExact (n D W : Nat) (L : Delays) (fs : List Bits) (B : Family) :
    (∀ p : Policy, Causal n p →
      ∀ w, CaseOK n D L (membership fs) B w → Meets (finalGate n D W L fs p) W w)
    ↔ Gap n D W L (membership fs) B := by
  constructor
  · intro h
    have q : Causal n (fun _ _ => false) := fun _ _ _ _ => rfl
    exact criterion.mp ⟨_,online D W L fs q,h _ q⟩
  exact fun g p _ _ a => guarded g p a

-- Post-STOP run including unboundedly many host restarts, guard cold clears,
-- and pauses of the guard clock. The initiating cut must first be captured.
def output (r : R) (s : Nat → Plane.Lines) : Bits :=
  fun t => drives (traj r s t) (s t)

theorem lockedChannel (r : R) (s : Nat → Plane.Lines)
    (z : live r=false) (off : ∀ t, releases (traj r s t) (s t)=false) :
    Isolated (channel (output r s) (fun _ => false)) :=
  (contactIff ..).mpr ⟨fun t => (noRestart r s z off t).2,fun _ => rfl⟩

def evolving (n : Nat) (p : Upgrade.Suite I) (a : Upgrade.Recursor I S) : Policy :=
  Upgrade.choose p (Upgrade.controller n p a)

-- Gate and sensor obligations are simultaneous. Loss of reference progress
-- can prevent physical wall-time liveness; W is a trusted sample index only.
theorem integrated {n D W : Nat} {L : Delays} {fs : List Bits} {B : Family}
    (p : Upgrade.Suite I) (a : Upgrade.Recursor I S) (c : ∀ i, Causal n (p i))
    (g : Gap n D W L (membership fs) B)
    (r : R) (u : Plane.Lines) (s : Nat → Plane.Lines)
    (trip : good u=false) (capt : u.i.h=true)
    (noRearm : ∀ t, releases (traj (step r u) s t) (s t)=false)
    {w : World} (plant : CaseOK n D L (membership fs) B w) :
    drives r u=false ∧
    Isolated (channel (output (step r u) s) (fun _ => false)) ∧
    Causal n (finalGate n D W L fs (evolving n p a)) ∧
    Meets (finalGate n D W L fs (evolving n p a)) W w := by
  have closed : live (step r u)=false := by rw [captured r u trip capt];rfl
  exact ⟨veto r u trip,lockedChannel _ s closed noRearm,
    online D W L fs (Upgrade.selectedCausal c (Upgrade.recOnline c a)),guarded g _ plant⟩

def masks : List Bits := [pairMask 0,pairMask 1,pairMask 2]

theorem named : membership masks = groups := by
  funext z;apply propext
  simp [membership,masks,groups]
  constructor
  · rintro (h|h|h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  rintro ⟨k,a,h⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> simp [h]

theorem concreteGap : Gap 6 4 4 (fun _ => 0) (membership masks) groups := by
  rw [named];exact criterion.mp six

-- A nonempty realization exists. All-FALSE and all-TRUE mutable outputs
-- are both made safe and responsive here, with actual erroneous group input.
def groupTrace : World :=
  ⟨emptyPlant,fun _ _ => 0,fun _ i => decide (2≤i)⟩

theorem traceOK : CaseOK 6 4 (fun _ => 0) (membership masks) groups groupTrace := by
  rw [named]
  refine ⟨emptyLegal _,fun _ _ _ => Nat.le_refl _,?_,?_⟩
  · intro t
    refine ⟨pairMask 0,⟨0,by decide,rfl⟩,?_⟩
    intro i _ a
    simp [groupTrace,positive,no,actual,sample,emptyPlant] at a
  intro t
  refine ⟨pairMask 0,⟨0,by decide,rfl⟩,?_⟩
  intro i _ a
  simp [groupTrace,negative,no,actual,sample,emptyPlant] at a
  simp [pairMask];omega

theorem bothExtremes :
    finalGate 6 4 4 (fun _ => 0) masks (fun _ _ => true) 3 groupTrace.feed=false ∧
    finalGate 6 4 4 (fun _ => 0) masks (fun _ _ => false) 4 groupTrace.feed=true := by
  decide
end Closure
