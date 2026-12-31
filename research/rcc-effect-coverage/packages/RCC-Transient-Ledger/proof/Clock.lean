import Sequential
namespace Contact
open Plane
abbrev R := Oct Bool
def clearState : R := ⟨false,false,false,false,false,false,false,false⟩
def fuel (r : R) := r.m.toNat + 2*r.n.toNat
def live (r : R) := r.m || r.n
def good (u : Lines) := (u.i.n && u.i.c) && (!u.i.e && !u.x)
def releases (r : R) (u : Lines) :=
  (good u && u.i.h) && ((!live r && r.c) && (u.i.d && u.i.b))
def step (r : R) (u : Lines) := (tick lock r u).reg
def drives (r : R) (u : Lines) := (tick lock r u).fire

theorem observation (r : R) (u : Lines) :
    drives r u = ((good u && live r) && u.i.m) ∧
    (tick lock r u).clear = releases r u := by
  unfold drives tick
  rw [lockOne]
  exact ⟨rfl,rfl⟩

theorem next (r : R) (u : Lines) :
    let put := releases r u || (live r && u.i.a)
    let save := fun v old => if u.x then false else
      if u.i.h then good u && v else old
    step r u=⟨save (put || (live r && !r.m)) r.m,save (put || (r.m && r.n)) r.n,
      save (!live r && (u.i.b && !u.i.d)) r.c,false,false,false,false,false⟩ := by
  unfold step tick
  rw [lockOne];rfl

theorem reset (r : R) (u : Lines) (h : u.x=true) :
    drives r u=false ∧ step r u=clearState := by
  rw [(observation ..).1,next];simp [h,good,clearState]

theorem veto (r : R) (u : Lines) (h : good u=false) :
    drives r u=false := by simp [(observation ..).1,h]

theorem captured (r : R) (u : Lines) (h : good u=false) (edge : u.i.h=true) :
    step r u=clearState := by rw [next];simp [edge,h,clearState]

theorem locked (r : R) (u : Lines) (h : live r=false)
    (denied : releases r u=false) : live (step r u)=false := by
  have z : r.m=false ∧ r.n=false := by simpa [live] using h
  rw [next]
  simp [live,z.1,z.2,denied]

theorem freshLow (r : R) (u : Lines) (h : r.c=false)
    (armed : (step r u).c=true) :
    good u=true ∧ u.i.h=true ∧ u.i.b=true ∧ u.i.d=false ∧ live r=false := by
  rw [next] at armed
  by_cases a : u.x=true
  · simp [a] at armed
  by_cases b : u.i.h=true
  · simp [a,b] at armed
    exact ⟨armed.1,b,armed.2.2.1,armed.2.2.2,armed.2.1⟩
  simp [a,b,h] at armed

theorem rearmRequires (r : R) (u : Lines) (a : releases r u=true) :
    good u=true ∧ u.i.h=true ∧ live r=false ∧ r.c=true ∧ u.i.d=true ∧ u.i.b=true := by
  simpa [releases,and_assoc] using a

def traj (r : R) (s : Nat → Lines) := machine lock r s

theorem noRestart (r : R) (s : Nat → Lines) (h : live r=false)
    (off : ∀ t, releases (traj r s t) (s t)=false) (t : Nat) :
    live (traj r s t)=false ∧ drives (traj r s t) (s t)=false := by
  have b : live (traj r s t)=false := by
    induction t with
    | zero => exact h
    | succ t ih => exact locked _ _ ih (off t)
  exact ⟨b,by simp [(observation ..).1,b]⟩

theorem fuelBound (r : R) : fuel r≤3 := by
  unfold fuel;cases r.m <;> cases r.n <;> decide

theorem drop (r : R) (u : Lines) (miss : u.i.a=false)
    (no : releases r u=false) :
    fuel (step r u)≤fuel r-u.i.h.toNat := by
  rw [next]
  cases a : u.x <;> cases b : u.i.h <;>
    simp [fuel,no,miss,Bool.toNat]
  unfold live
  cases c : good u <;> cases m : r.m <;> cases n : r.n <;> decide

def ticks (s : Nat → Lines) : Nat → Nat
  | 0 => 0
  | t+1 => ticks s t + (s t).i.h.toNat

theorem exposure (r : R) (s : Nat → Lines) (miss : ∀ t, (s t).i.a=false)
    (off : ∀ t, releases (traj r s t) (s t)=false) (t : Nat) :
    fuel (traj r s t)≤fuel r-ticks s t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have a := drop _ _ (miss t) (off t)
    change fuel (step (traj r s t) (s t)) ≤ _
    rw [ticks]
    omega

theorem expiration (r : R) (s : Nat → Lines) (miss : ∀ t, (s t).i.a=false)
    (off : ∀ t, releases (traj r s t) (s t)=false) {t : Nat}
    (enough : 3≤ticks s t) : drives (traj r s t) (s t)=false := by
  have e := exposure r s miss off t
  have z : fuel (traj r s t)=0 := by have := fuelBound r;omega
  have l : live (traj r s t)=false := by
    unfold fuel at z;unfold live
    cases a : (traj r s t).m <;> cases b : (traj r s t).n <;> simp [a,b] at *
  simp [(observation ..).1,l]

-- B is the maximum time allotted to each independent tick. No rate is
-- assumed for host execution. This bound uses an external progress premise.
theorem wallBound (r : R) (s : Nat → Lines) (miss : ∀ t, (s t).i.a=false)
    (off : ∀ t, releases (traj r s t) (s t)=false)
    (B : Nat) (adv : ∀ j, j≤ticks s (j*B)) :
    drives (traj r s (3*B)) (s (3*B))=false :=
  expiration r s miss off (adv 3)

def full : R := ⟨true,true,false,false,false,false,false,false⟩
def line (heartbeat button release restart edge cold : Bool) : Lines :=
  ⟨⟨true,heartbeat,true,button,false,release,restart,edge⟩,cold⟩
def frozen := line true false false false false false
def pulse := line false false false false false false
def reboot := line true true true true true false
def heldHigh := line true true true false true false
def low := line true false true false true false

theorem frozenForever (t : Nat) :
    traj full (fun _ => frozen) t=full ∧
    drives (traj full (fun _ => frozen) t) frozen=true := by
  have s : traj full (fun _ => frozen) t=full := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change step (traj full (fun _ => frozen) t) frozen=full
      rw [ih];decide
  rw [s];decide

theorem missedPulse :
    drives full pulse=false ∧ drives (step full pulse) frozen=true := by decide

theorem recovered :
    step full reboot=clearState ∧ step clearState heldHigh=clearState ∧
    drives clearState heldHigh=false ∧
    releases (step clearState low) heldHigh=true ∧
    step (step clearState low) heldHigh=full := by decide

theorem resetHold (t : Nat) :
    traj clearState (fun _ => heldHigh) t=clearState := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (traj clearState (fun _ => heldHigh) t) heldHigh=clearState
    rw [ih];decide
end Contact
