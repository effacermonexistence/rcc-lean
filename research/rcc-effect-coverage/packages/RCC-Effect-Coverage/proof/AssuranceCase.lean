import ToyLab
namespace AssuranceCase
open Anchor Ingredients Admission RecheckMap CoverageFaults
variable {m n l : Nat} {I H : Type}

-- Failures are of WHOLE records, with the allowed masks provided by
-- the site. A clean explanation of the trace is also required.
theorem endToEnd (c : Contract n l) (p : Extension.Map m n) (rs : Book m)
    (x : Sites m) (z : Labels m l) (base : harmless c.base c.bound c.effects)
    (old : accept c p rs x z=true)
    (a : ProbeBasis.Map (Sites m) (Key m n l))
    (r : Rig (Sites m) (Key m n l) I)
    (adequate : covers (order m) (report p rs z) r)
    (up : ProbeBasis.mono (order m) a) (log : I → Prop)
    (quiet : explainClean r log)
    (evidence : explainBad (report p rs z) r a log)
    (events : List H)
    (boundary : ∀ e, e∈events → a x .outside ∨ ∃ i j, a x (.outlet i j)) :
    events=[] ∧ (∀ b, a x (.right b) → close c.base c.bound b=true) := by
  have f := (certificate ..).mpr adequate a up log quiet evidence
  have q := RecheckMap.transfer c p rs z x base old a f
  exact ⟨rawAbsent a x events boundary q.1,q.2⟩

-- Closed model: a scoped program is just a list of positive guarded emits.
-- Repeated emissions are intentionally projected to presence. A guard
-- cannot perform arbitrary I/O. This is the representation trusted by THIS proof.
structure Instruction (m : Nat) (Y : Type) where
  needs : List (Fin m)
  destination : Y

def exec {Y : Type} (code : List (Instruction m Y)) (x : Sites m) :=
  (code.filter (fun i => i.needs.all x)).map Instruction.destination

def actual {Y : Type} (code : List (Instruction m Y)) (x : Sites m) (y : Y) :=
  y ∈ exec code x

theorem programMono {Y : Type} (code : List (Instruction m Y)) :
    ProbeBasis.mono (order m) (actual code) := by
  intro x z e le h
  obtain ⟨i,a,b⟩ := List.mem_map.mp h
  obtain ⟨iIn,ready⟩ := List.mem_filter.mp a
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨iIn,List.all_eq_true.mpr
    (fun j p => le j (List.all_eq_true.mp ready j p))⟩,b⟩

def hazard (e : Key m n l) :=
  match e with
  | .right _ => false
  | _ => true

-- No site inventory axiom for the closed instruction list: every
-- effect in this semantics comes from the operational list itself.
theorem compiled (c : Contract n l) (p : Extension.Map m n) (rs : Book m)
    (x : Sites m) (z : Labels m l) (base : harmless c.base c.bound c.effects)
    (old : accept c p rs x z=true)
    (code : List (Instruction m (Key m n l)))
    (tests : ∀ s,
      s∈Checkable.selected (AuditGate.space m n l) (AuditGate.declared p rs z) →
      ∀ k, k ∈ exec code s → report p rs z s k) :
    (exec code x).filter hazard=[] ∧
    (∀ i, Key.right i∈exec code x → close c.base c.bound i=true) := by
  have probe := Checkable.universal (AuditGate.space m n l) (AuditGate.declared p rs z)
  rw [AuditGate.decode] at probe
  have h := missingFromTable c p rs z x base old _ _ (programMono code) probe tests
  refine ⟨?_,h.2⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k b
  obtain ⟨active,v⟩ := List.mem_filter.mp b
  cases k with
  | right i => contradiction
  | outlet i j => exact h.1.1 i j active
  | outside => exact h.1.2 active

theorem duplicate :
    let v : Instruction 1 Unit := ⟨[],()⟩
    let x : Sites 1 := fun _ => true
    (∀ e, actual [v] x e ↔ actual [v,v] x e) ∧
    (exec [v] x).length≠(exec [v,v] x).length := by
  simp [actual,exec]

-- When arbitrary declarations are compared against themselves the
-- test carries no independent information.
theorem selfApproval {X Y : Type} (d : ProbeBasis.Map X Y) (q : X → Prop) :
    ProbeBasis.agrees q d d := fun _ _ _ => Iff.rfl
end AssuranceCase
