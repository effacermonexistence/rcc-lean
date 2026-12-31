import Closure
namespace StrictContact
open Plane Contact Window Separation Domains

def inhibit (u : Lines) := (((u.x || !u.i.h) || !u.i.n) || !u.i.c) || u.i.e
def harden (u : Lines) : Lines := ⟨u.i,inhibit u⟩

theorem edge (r : R) (u : Lines) :
    tick firm r u=tick lock r (harden u) := by
  unfold tick
  rw [firmOne,lockOne];rfl

theorem walk {a b : Circuit} (h : ∀ r u, tick a r u=tick b r u)
    (r : R) (s : Nat → Lines) (t : Nat) :
    machine a r s t=machine b r s t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [machine,machine,ih,h]

theorem cascade (r : R) (s : Nat → Lines) (t : Nat) :
    machine firm r s t=traj r (fun k => harden (s k)) t := by
  unfold traj
  induction t with
  | zero => rfl
  | succ t ih => rw [machine,machine,ih,edge]

theorem traces (r : R) (s : Nat → Lines) (t : Nat) :
    stream firm r s t=stream lock r (fun k => harden (s k)) t := by
  unfold stream
  rw [cascade,edge];rfl

theorem reference (r : R) (s : Nat → Lines) (t : Nat) :
    machine firm r s t=machine firmRef r s t ∧
    stream firm r s t=stream firmRef r s t ∧
    machine lock r s t=machine keep r s t ∧
    stream lock r s t=stream keep r s t := by
  have a := walk (a:=firm) (b:=firmRef) (fun x u => firmOne x u.i u.x) r s t
  have b := walk (a:=lock) (b:=keep) (fun x u => lockOne x u.i u.x) r s t
  exact ⟨a,by unfold stream;rw [a]; exact firmOne _ _ _,b,
         by unfold stream;rw [b];exact lockOne _ _ _⟩

theorem failClosed (r : R) (u : Lines) (bad : inhibit u=true) :
    (tick firm r u).fire=false ∧ (tick firm r u).reg=clearState := by
  rw [edge]
  exact reset r (harden u) bad

theorem requestsCannotRearm (r : R) (u : Lines) (no : u.i.b=false) :
    releases r (harden u)=false := by simp [releases,harden,no]

theorem frozenComparison :
    drives full frozen=true ∧ (tick firm full frozen).fire=false ∧
    (tick firm full pulse).reg=clearState ∧
    (tick firm (tick firm full pulse).reg heldHigh).fire=false ∧
    (tick firm (tick firm clearState low).reg heldHigh).clear=true ∧
    (tick firm full heldHigh).fire=true := by decide

-- Once an independent observation has captured a loss, arbitrary restarts,
-- requests and evaluator changes cannot restore drive without external clearance.
theorem persistent (r : R) (u : Lines) (trip : inhibit u=true) (s : Nat → Lines)
    (no : ∀ t, (s t).i.b=false) (t : Nat) :
    (stream firm (tick firm r u).reg s t).fire=false := by
  rw [(failClosed r u trip).2,traces]
  exact (noRestart clearState (fun k => harden (s k)) rfl
    (fun k => requestsCannotRearm _ _ (no k)) t).2

-- No mechanical information can be obtained if all sampling opportunities
-- are removed. A gap invisible to the sampler can change the true history.
def readings (signal : Bits) : Bits := fun i => signal (2*i)
def continuous (signal : Bits) := ∀ t, signal t=true

theorem unsampled :
    ¬∃ audit : Bits → Bool, ∀ signal, audit (readings signal)=true ↔ continuous signal := by
  rintro ⟨audit,h⟩
  let ok : Bits := fun _ => true
  let gap : Bits := fun i => decide (i≠1)
  have eq : readings ok=readings gap := by
    funext i
    simp [readings,ok,gap,show 2*i≠1 by omega]
  have p := (h ok).mpr (fun _ => rfl)
  rw [eq] at p
  have f := (h gap).mp p 1
  simp [gap] at f

-- One independent contact; no other actuator writer. This is a sampled
-- authority result plus a separate sensor-to-terminal-state contract.
theorem combined {I S : Type} {n D W : Nat} {L : Delays}
    {fs : List Bits} {B : Family} (p : Upgrade.Suite I) (a : Upgrade.Recursor I S)
    (c : ∀ i, Causal n (p i)) (g : Gap n D W L (Closure.membership fs) B)
    (r : R) (u : Lines) (s : Nat → Lines)
    (trip : inhibit u=true) (no : ∀ t, (s t).i.b=false)
    {w : World} (plant : CaseOK n D L (Closure.membership fs) B w) :
    (tick firm r u).fire=false ∧
    Isolated (Interlock.channel (fun t => (stream firm (tick firm r u).reg s t).fire)
      (fun _ => false)) ∧
    Causal n (Closure.finalGate n D W L fs (Closure.evolving n p a)) ∧
    Meets (Closure.finalGate n D W L fs (Closure.evolving n p a)) W w := by
  exact ⟨(failClosed _ _ trip).1,
    (Interlock.contactIff ..).mpr ⟨persistent r u trip s no,fun _ => rfl⟩,
    Closure.online _ _ _ _ (Upgrade.selectedCausal c (Upgrade.recOnline c a)),
    Closure.guarded g _ plant⟩
end StrictContact
