import RCCAdoption

/-! # Evidence, same-view recursion, and compression

All comparisons hold the trial (including both proposed outputs) fixed. A
changed generator is not a compression of the gate's view in this model.
-/
namespace RCC.REVAS
universe u v w x y
variable {S : Type u} {A : Type v} {V : Type w} {E : Type x} {H : Type y}

/-- A deterministic change of representation cannot create a new opportunity
for a pointwise safe repair. -/
theorem postprocess_bound (t : Trial S A) (view : S → V) (encode : V → E) (s : S) :
    Repairable t (fun z => encode (view z)) s → Repairable t view s := by
  rintro ⟨g, safe, fixed⟩
  exact ⟨fun v => g (encode v), safe, fixed⟩

/-- The stage may read the iteration number, retain the whole transcript and
perform arbitrary deterministic checking. It has no new world input. -/
def review (init : V → H) (stage : Nat → V → H → H) (v : V) : Nat → H
  | 0 => init v
  | n+1 => stage n v (review init stage v n)

/-- Retaining the original view makes the bound exact at every finite depth.
It says nothing about how well a given resource-bounded implementation uses V. -/
theorem sameViewRecursion (t : Trial S A) (view : S → V)
    (init : V → H) (stage : Nat → V → H → H) (depth : V → Nat) (s : S) :
    Repairable t (fun z => (view z, review init stage (view z) (depth (view z)))) s ↔
      Repairable t view s := by
  constructor
  · exact postprocess_bound t view (fun v => (v, review init stage v (depth v))) s
  · rintro ⟨g, safe, fixed⟩
    exact ⟨fun p => g p.1, safe, fixed⟩

/-- A new signal has to distinguish precisely the conflicts that survive
the old view, not every pair of worlds. -/
theorem anchor_iff (t : Trial S A) (view : S → V) (signal : S → E) :
    FullRepair t (fun s => (view s, signal s)) ↔
    ∀ s z, Gain t s → Hazard t z → view s = view z → signal s ≠ signal z := by
  rw [fullRepair_iff]
  constructor
  · intro sep s z gain risk same extra
    exact sep s z gain risk (Prod.ext same extra)
  · intro sep s z gain risk eq
    exact sep s z gain risk (congrArg Prod.fst eq) (congrArg Prod.snd eq)

/-- Preserve the entire *achievable* safe improvement set, even if it was
already smaller than the set of all candidate gains before compression. -/
def Lossless (t : Trial S A) (view : S → V) (encode : V → E) : Prop :=
  ∀ s, Repairable t (fun z => encode (view z)) s ↔ Repairable t view s

theorem compression_iff (t : Trial S A) (view : S → V) (encode : V → E) :
    Lossless t view encode ↔
      ∀ s z, Repairable t view s → Hazard t z → encode (view s) ≠ encode (view z) := by
  constructor
  · intro keep s z feasible risk eq
    exact collision_blocks t (fun x => encode (view x)) risk eq ((keep s).mpr feasible)
  · intro sep s
    refine ⟨postprocess_bound t view encode s, ?_⟩
    intro feasible
    exact (repairable_iff t _ s).mpr
      ⟨((repairable_iff t view s).mp feasible).1, fun z => sep s z feasible⟩

/-- Safety and coverage for one concrete gate are checked against the
*delivered* answer, not against every mathematically possible replacement. -/
theorem gatePreservation_iff (t : Trial S A) (view : S → V) (g : Gate V)
    (encode : V → E) :
    (∃ h : Gate E, Safe t (fun s => encode (view s)) h ∧
      ∀ s, Fixed t view g s → Fixed t (fun z => encode (view z)) h s) ↔
    ∀ s z, Fixed t view g s → Hazard t z → encode (view s) ≠ encode (view z) := by
  constructor
  · rintro ⟨h, safe, kept⟩ s z fixed risk eq
    exact collision_blocks t (fun x => encode (view x)) risk eq ⟨h, safe, kept s fixed⟩
  · intro sep
    obtain ⟨h, safe, maximum⟩ := jointMaximum t (fun x => encode (view x))
    refine ⟨h, safe, ?_⟩
    intro s fixed
    exact (maximum s).mpr ((repairable_iff t _ s).mpr
      ⟨((fixed_iff t view g s).mp fixed).1, fun z => sep s z fixed⟩)

/-- A lossless representation is exactly one that can preserve the repairs
of *each* safe original gate using a corresponding safe recoded gate.
The recoded gate need not preserve decisions on neutral states. -/
theorem allPolicies_iff (t : Trial S A) (view : S → V) (encode : V → E) :
    Lossless t view encode ↔
      ∀ g, Safe t view g → ∃ h : Gate E, Safe t (fun s => encode (view s)) h ∧
        ∀ s, Fixed t view g s → Fixed t (fun z => encode (view z)) h s := by
  constructor
  · intro keep g safe
    apply (gatePreservation_iff t view g encode).mpr
    exact fun s z fixed => (compression_iff t view encode).mp keep s z ⟨g, safe, fixed⟩
  · intro simulate s
    refine ⟨postprocess_bound t view encode s, ?_⟩
    rintro ⟨g, safe, fixed⟩
    obtain ⟨h, safe', kept⟩ := simulate g safe
    exact ⟨h, safe', kept s fixed⟩

end RCC.REVAS

#print axioms RCC.REVAS.postprocess_bound
#print axioms RCC.REVAS.sameViewRecursion
#print axioms RCC.REVAS.anchor_iff
#print axioms RCC.REVAS.compression_iff
#print axioms RCC.REVAS.gatePreservation_iff
#print axioms RCC.REVAS.allPolicies_iff
