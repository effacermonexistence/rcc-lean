import ActualBridge
/- All times are integer ticks in one external reference time domain.
The lease is half-open. The post-decision budget includes useful operation,
fault detection, command propagation and residual drain, not just startup. -/
namespace GrantTime
structure Lease where
  start : Nat
  expiry : Nat
  skew : Nat
  work : Nat
  detection : Nat
  cut : Nat
  tail : Nat
  deriving Repr, DecidableEq

def span (l : Lease) := l.work + l.detection + l.cut + l.tail

def fits (l : Lease) (now : Nat) : Bool :=
  decide (l.start+l.skew ≤ now ∧ now+l.skew+span l < l.expiry)

def Every (l : Lease) (now : Nat) : Prop :=
  now≥l.skew ∧
  ∀ real offset, real+l.skew≥now → real≤now+l.skew → offset≤span l →
    l.start≤real ∧ real+offset<l.expiry

theorem exactWindow (l : Lease) (now : Nat) : fits l now=true ↔ Every l now := by
  rw [fits,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by omega,fun _ _ _ _ _ => by omega⟩
  rintro ⟨k,h⟩
  have a := h (now-l.skew) 0 (by omega) (by omega) (by omega)
  have b := h (now+l.skew) (span l) (by omega) (by omega) (by omega)
  omega

theorem feasible (l : Lease) :
    (∃ now, fits l now=true) ↔ l.start+2*l.skew+span l<l.expiry := by
  constructor
  · rintro ⟨t,h⟩;unfold fits at h
    have := of_decide_eq_true h
    omega
  intro k
  exact ⟨l.start+l.skew,decide_eq_true (by omega)⟩

theorem emergencyReserve {l : Lease} {t : Nat} (a : fits l t=true)
    (real used detect travel drain : Nat)
    (lo : real+l.skew≥t) (hi : real≤t+l.skew)
    (w : used≤l.work) (d : detect≤l.detection)
    (k : travel≤l.cut) (r : drain≤l.tail) :
    real+used+detect+travel+drain<l.expiry := by
  have b := ((exactWindow ..).mp a).2 real (used+detect+travel+drain) lo hi
    (by unfold span;omega)
  omega

-- One tick matters: valid at the start is insufficient.
def sampleLease : Lease := ⟨100,125,2,10,3,2,5⟩
theorem sharp : fits sampleLease 102=true ∧ fits sampleLease 103=false ∧ 103<sampleLease.expiry := by decide

theorem unboundedSkew (l : Lease) (now : Nat) :
    ¬∀ k, fits {l with skew:=k} now=true := by
  intro h
  have r := ((exactWindow ..).mp (h (now+1))).1
  change now≥now+1 at r
  omega
end GrantTime
