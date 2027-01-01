import Adaptive

namespace Arrow.Trains
open Nine.Sep
variable {n : Nat} {S : Mask}
-- Fix one direction for the entire run. Only an initial rotation may
-- change at circuit boundaries. The train has one pulse, never vanishes.
abbrev Policy (n : Nat) (S : Mask) :=
  (t : Nat) → (Fin t → Frame n) → Site S

def encounter (n : Nat) (S : Mask) (q : Policy n S) (d : Bool)
    (phase : Nat → Fin n) (o : Nat → Frame n) :=
  ∀ t, view n S (skip (regular n) (phase t).val) d
      (q t (fun i => o i.val)) = o t

theorem possibleRotation (g : 3≤n) (u : Fin n) :
    Legal n (skip (regular n) u.val) :=
  shifted (by omega : 0<n) (legalRegular g (Nat.dvd_refl _)) _

def zeroFrame (n : Nat) : Frame n := fun i => regular n i.val

theorem center (g : 3≤n) (valid : ∀ i, S i → i<n) (d : Bool) (j : Site S) :
    ∃ u : Fin n, view n S (skip (regular n) u.val) d j = zeroFrame n := by
  let c := if d then j.val else n-j.val
  have h := valid j.val j.property
  have pos : 0<n := by omega
  let u : Fin n := ⟨c%n,Nat.mod_lt _ pos⟩
  refine ⟨u,?_⟩
  funext i
  unfold view zeroFrame
  rw [tap g (possibleRotation g u) d i.val j.val h]
  let z := i.val+(if d then n-j.val else j.val)
  change regular n (z+c%n)=regular n i.val
  have eq := modulo (translate (regularPeriod n) z) c
  change regular n (c%n+z)=regular n (c+z) at eq
  rw [Nat.add_comm z,eq,show c+z=i.val+n by unfold c z;cases d <;> simp <;> omega,
      regularPeriod]

-- For a known policy, the phase sequence can be fixed from a common
-- transcript, not chosen by an oracle after seeing the actual run.
theorem resetTrap (g : 3≤n) (valid : ∀ i, S i → i<n) (q : Policy n S) :
    ∃ o, ∀ d, ∃ phase, encounter n S q d phase o := by
  refine ⟨fun _ => zeroFrame n,?_⟩
  intro d
  have k (t : Nat) := center g valid d (q t (fun _ => zeroFrame n))
  exact ⟨fun t => Classical.choose (k t),fun t => Classical.choose_spec (k t)⟩

theorem noSerial (g : 3≤n) (valid : ∀ i, S i → i<n) :
    ¬∃ (q : Policy n S) (f : (Nat → Frame n) → Bool),
       ∀ d phase o, encounter n S q d phase o → f o=d := by
  rintro ⟨q,f,w⟩
  obtain ⟨o,h⟩ := resetTrap g valid q
  obtain ⟨a,b⟩ := h true
  obtain ⟨c,e⟩ := h false
  exact (by decide : true≠false) ((w _ a o b).symm.trans (w _ c o e))

theorem concurrent (g : 3≤n) :
    ∃ f : Record n (duo 1) → Bool, ∀ d (phase : Nat → Fin n) t,
       f (view n (duo 1) (skip (regular n) (phase t).val) d)=d := by
  obtain ⟨f,h⟩ := adjacent g
  exact ⟨f,fun d p t => h _ d (possibleRotation g (p t))⟩
end Arrow.Trains
