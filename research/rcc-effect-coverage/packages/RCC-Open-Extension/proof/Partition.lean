import OwnerLock
namespace Link
variable {cap span : Nat}

-- A rolling expiry timestamp is not a deadline unless renewal authority
-- also has a finite end. A restart or a disconnect may only shorten it.
theorem onlyArm (r : Run cap span) (limit : Nat)
    (bounded : ∀ t, r.action t=.arm → r.now t≤limit)
    (i : Nat) : (r.s i).deadline≤limit+span := by
  induction i with
  | zero => rw [r.initial];simp [init]
  | succ t ih =>
    rw [r.next]
    cases a : r.action t <;> cases k : (r.s t).latched <;>
      simp [step,a,k,ih]
    exact bounded _ a

-- Any real effect must correspond to *some* atomic commit, and delivery
-- may lag that commit by at most tail. Host timestamps may lag real time by skew.
-- This theorem does not infer either bound from a local receipt.
theorem physicalBound (r : Run cap span) (lastGrant skew tail : Nat)
    (bounded : ∀ t, r.action t=.arm → r.now t≤lastGrant)
    (load : Nat → Prop)
    (fromCommit : ∀ t, load t → ∃ i p, output r i=some p ∧ t≤r.now i+skew+tail) :
    Finality.TimeSafe lastGrant (span+skew+tail) load := by
  intro t late e
  obtain ⟨i,p,h,k⟩ := fromCommit t e
  have x := ((enforcement ..).mp h).2.1.2.2.1
  have z := onlyArm r lastGrant bounded i
  omega

-- Holds even if the air-side worker sends a syntactically valid but late
-- message after all communication has been lost. No assumption of prompt detection.
theorem noRenew (r : Run cap span) (g i : Nat)
    (bounded : ∀ j, r.action j=.arm → r.now j≤g)
    (late : g+span≤r.now i) : output r i=none := by
  cases h : output r i with
  | none => rfl
  | some p =>
    have := onlyArm r g bounded i
    have := ((enforcement ..).mp h).2.1.2.2.1;omega

-- Sharp bound for a single serial trace measured in controller clock units.
-- There is a commit at the last allowed sample despite an unsignalled remote STOP.
def lastFrame (g : Nat) : State :=
  step 4 8 (g+1) (step 4 8 g init .arm) (.offer ⟨1,1,1,0⟩)

theorem sharp (g : Nat) :
    emit 4 (g+7) (lastFrame g) .commit=some ⟨1,1,1,0⟩ ∧
    emit 4 (g+8) (lastFrame g) .commit=none := by
  have lt : g+7<g+8 := by omega
  simp [emit,canWrite,lastFrame,step,init,expected,lt]

theorem unboundedRenew (g : Nat) :
    ∃ t s, g<t ∧ emit 4 t s .commit=some ⟨1,1,1,0⟩ :=
  ⟨g+7,lastFrame g,by omega,(sharp g).1⟩

-- If the two physical writers fork one logical budget before a
-- partition, each can obey the same law yet together charge twice.
def unitReplica : Nat := if (emit 1 7 (lastFrame 0) .commit).isSome then 1 else 0
theorem fork : unitReplica≤1 ∧ unitReplica+unitReplica>1 := by decide +kernel

-- Removing the durable fence admits a pre-restart packet even when
-- the process appears to have gone through a fresh arm.
def m : Packet := ⟨1,1,1,0⟩
def old : State := step 4 8 0 init .arm
def protectedRestart := step 4 8 2 (step 4 8 1 old .reboot) .arm
def erasedRestart := step 4 8 2 init .arm
theorem rollback :
    emit 4 4 (step 4 8 3 protectedRestart (.offer m)) .commit=none ∧
    emit 4 4 (step 4 8 3 erasedRestart (.offer m)) .commit=some m := by decide +kernel

-- The current observation contains endpoint state, not a magic read of
-- the remote operator's private withdrawal decision.
def seen (_ : Bool) := lastFrame 0
theorem unseen :
    ¬∃ policy, Finality.Acceptable seen (fun halted => halted=false) policy ∧
      ∀ w, w=false → policy (seen w) :=
  Finality.blindStop (normal:=false) (halted:=true) rfl rfl (by decide)

-- A local veto is a different information structure.
theorem localDecision :
    ∃ policy, Finality.Acceptable (fun x : Bool => x) (fun x => x=false) policy ∧
      ∀ x, x=false → policy x :=
  ⟨fun x => x=false,fun _ h => h,fun _ h => h⟩

end Link
