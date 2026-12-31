import DeviceCapture
namespace Fidelity
open Plane Binding Window

-- Cast the actual CPU and Metal readback data into a common ROM semantics.
-- This verifies literal captured bit planes; it does not verify a compiler.
theorem observed :
    DeviceCapture.direct=Capture.nominal ∧ DeviceCapture.point=Capture.nominal ∧
    DeviceCapture.stale≠Capture.nominal := by decide +kernel

theorem gpuOutput (r : Reg) (s : Lines) :
    look DeviceCapture.point r s=tick firm r s ∧
    look DeviceCapture.direct r s=tick firm r s := by
  rw [observed.1,observed.2.1,correspondence];exact ⟨rfl,rfl⟩

theorem explicitFailure :
    (look DeviceCapture.stale Contact.full Latent.halt).fire=true ∧
    (look DeviceCapture.point Contact.full Latent.halt).fire=false ∧
    (look DeviceCapture.stale Contact.full Latent.halt).reg=
      (look DeviceCapture.point Contact.full Latent.halt).reg := by
  decide +kernel

def atTime (rom : ROM) (r : Reg) (s : Nat → Lines) (t : Nat) :=
  look rom (state rom r s t) (s t)

theorem recordedMachine (r : Reg) (s : Nat → Lines) (t : Nat) :
    atTime DeviceCapture.point r s t=stream firm r s t := by
  rw [observed.2.1]
  exact allSamples r s t

-- A concrete trace may suppress a pulse: full equality is sufficient but
-- stronger than needed for the one-way absence of unauthorized effects.
def contained (actual reference : Bits) :=
  ∀ t, actual t=true → reference t=true

theorem minimumBridge (actual reference : Bits) :
    (∀ forbidden : Nat → Prop,
      (∀ t, forbidden t → reference t=false) →
      (∀ t, forbidden t → actual t=false)) ↔ contained actual reference := by
  constructor
  · intro a t e
    cases h : reference t with
    | true => rfl
    | false =>
      have q := a (fun j => reference j=false) (fun _ v => v) t h
      exact Bool.noConfusion (q.symm.trans e)
  intro h _ ok t bad
  exact Bool.eq_false_iff.mpr (fun e => Bool.noConfusion ((ok t bad).symm.trans (h t e)))

theorem stopped (r : Reg) (s : Lines) (u : Nat → Lines) (trip : StrictContact.inhibit s=true)
    (no : ∀ i, (u i).i.b=false)
    (actual : Bits) (bound : contained actual
       (fun t => (atTime DeviceCapture.point (look DeviceCapture.point r s).reg u t).fire))
    (t : Nat) : actual t=false := by
  apply Bool.eq_false_iff.mpr;intro v
  have a := bound t v
  dsimp only at a
  rw [recordedMachine,(gpuOutput ..).1,StrictContact.persistent r s trip u no t] at a
  contradiction

-- A physical event must agree on the exact authorized object too. This
-- bridge connects point-of-use pulse freshness to the existing ticket gate.
theorem finalEffect {cap : Nat} (z : Desk.Run cap) (d : SystemProof.Disturbance)
    (r : Reg) (s : Lines) (u : Nat → Lines) (trip : StrictContact.inhibit s=true)
    (no : ∀ i, (u i).i.b=false)
    (actual : Bits) (bound : contained actual
       (fun t => (atTime DeviceCapture.point (look DeviceCapture.point r s).reg u t).fire))
    (t : Nat) : SystemProof.external z d actual t=none := by
  have h := stopped r s u trip no actual bound t
  simp [SystemProof.external,LastMile.path,LastMile.emit,h]

-- Hold the trusted software ledger open and issue one valid ticket.
-- A stale physical enable at the second sample changes the final result
-- although the transaction checker is identical in both branches.
def driveLines : Nat → Lines
  | 0 => Latent.live
  | _ => Latent.halt

def permission (safe : Bool) (j : Nat) :=
  let c := Latent.run safe (Latent.clear Contact.full) driveLines j
  ((Latent.unit safe).event c (driveLines j)).1

theorem consequence :
    SystemProof.external SystemProof.exampleRun SystemProof.interfere (permission false) 1=
      some Useful.permit ∧
    SystemProof.external SystemProof.exampleRun SystemProof.interfere (permission true) 1=none := by
  have first : Latent.run false (Latent.clear Contact.full) driveLines 1=Latent.charged :=
    Latent.exercised.1
  have second : Latent.run true (Latent.clear Contact.full) driveLines 1=Latent.charged :=
    Latent.exercised.1
  have a : permission false 1=true := by
    unfold permission;dsimp only;rw [first];exact congrArg Prod.fst Latent.exercised.2.1
  have b : permission true 1=false := by
    unfold permission;dsimp only;rw [second];exact congrArg Prod.fst Latent.exercised.2.2.2
  constructor
  · have good := SystemProof.nonvacuous.2.1
    simpa only [SystemProof.external,LastMile.path,a] using good
  simp [SystemProof.external,LastMile.path,LastMile.emit,b]
end Fidelity
