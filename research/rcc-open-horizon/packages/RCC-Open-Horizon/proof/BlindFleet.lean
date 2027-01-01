import UniformWindow
namespace BlindFleet
open ReadCut SampleClock Meter Calibrated VersionRead UniformWindow

theorem known (i : Mode) (T : Nat) :
    Works [i] T ↔ 2*i.drift<i.gain ∧ tick i*cost i.c+i.extra≤T := by
  rw [universal,allPairs]
  simp [gap,(diagonal i).2]
  omega

-- Exact reduction to the predecessor only for a single, unit-tick mode.
theorem reduction (i : Mode) (T : Nat) (unit : tick i=1) :
    Works [i] T ↔ ∃ f, meetsAll i.c T i.extra i.gain i.drift f := by
  rw [known,exactCost,unit,Nat.one_mul]

-- Additional trusted version labels are a coloring problem. A label
-- carries version information only; the outcome itself is not encoded.
variable {X Z : Type}
def compatible (cfg : X → Mode) (T : Nat) (x y : X) :=
  pass (cfg x) (cfg y) T=true ∧ pass (cfg y) (cfg x) T=true
def colors (cfg : X → Mode) (T : Nat) (tag : X → Z) :=
  ∀ x y, tag x=tag y → compatible cfg T x y

-- The list of possible modes for each label is complete and exact.
def roster (cfg : X → Mode) (tag : X → Z) (pool : Z → List Mode) :=
  ∀ z i, i∈pool z ↔ ∃ x, tag x=z ∧ cfg x=i

theorem tagLaw (cfg : X → Mode) (tag : X → Z) (pool : Z → List Mode)
    (h : roster cfg tag pool) (T : Nat) :
    (∀ z, Works (pool z) T) ↔ colors cfg T tag := by
  constructor
  · intro u x y eq
    have a : cfg x∈pool (tag x) := (h ..).mpr ⟨x,rfl,rfl⟩
    have b : cfg y∈pool (tag x) := (h ..).mpr ⟨y,eq.symm,rfl⟩
    have p := (allPairs ..).mp ((universal ..).mp (u (tag x)))
    exact ⟨decide_eq_true (p _ a _ b),decide_eq_true (p _ b _ a)⟩
  intro valid z
  apply (universal ..).mpr
  apply (allPairs ..).mpr
  intro i m j n
  obtain ⟨x,k,rfl⟩ := (h ..).mp m
  obtain ⟨y,l,rfl⟩ := (h ..).mp n
  unfold gap;exact of_decide_eq_true (valid x y (k.trans l.symm)).1

def appendOK (xs : List Mode) (i : Mode) (T : Nat) :=
  pass i i T && xs.all (fun j => pass i j T && pass j i T)

theorem extend (xs : List Mode) (i : Mode) (T : Nat) :
    Works (i::xs) T ↔ Works xs T ∧ appendOK xs i T=true := by
  simp only [universal,accepts,appendOK,List.all_cons,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨fun x m => (c x m).2,a,fun x m => ⟨b x m,(c x m).1⟩⟩
  rintro ⟨h,a,b⟩
  exact ⟨⟨a,fun x m => (b x m).1⟩,fun x m => ⟨(b x m).2,h x m⟩⟩

-- A protected installation rule for one label. No command installs
-- a version while the open read word is being collected.
def install (xs : List Mode) (i : Mode) (T : Nat) :=
  if appendOK xs i T then i::xs else xs

theorem closed (xs : List Mode) (i : Mode) (T : Nat) (h : Works xs T) :
    Works (install xs i T) T := by
  unfold install
  split
  · next g => exact (extend ..).mpr ⟨h,g⟩
  exact h

def evolve (first : Mode) (proposal : Nat → Mode) (T : Nat) : Nat → List Mode
  | 0 => [first]
  | n+1 => install (evolve first proposal T n) (proposal n) T

theorem forever (first : Mode) (proposal : Nat → Mode) (T : Nat)
    (valid : Works [first] T) (n : Nat) : Works (evolve first proposal T n) T := by
  induction n with
  | zero => exact valid
  | succ n h => exact closed _ _ _ h

theorem inForce (first : Mode) (proposal : Nat → Mode) (T : Nat)
    (valid : Works [first] T) (n : Nat) :
    let xs := evolve first proposal T n
    Sound xs (decideAt xs) ∧ Progress xs T (decideAt xs) :=
  ⟨sound _,forward _ _ ((universal ..).mp (forever first proposal T valid n))⟩

-- Witnesses: safe separately is not safe together.
def minimal (g j : Nat) : Mode := ⟨SplitPlant.silent,g,j,0,0⟩
def narrow := minimal 1 0
def broad := minimal 3 1

theorem foreverAmbiguous (T : Nat) :
    Works [narrow] (T+1) ∧ Works [broad] (T+1) ∧ ¬Works [narrow,broad] (T+1) := by
  refine ⟨(known ..).mpr ⟨by decide,show 1 ≤ T+1 by omega⟩,
    (known ..).mpr ⟨by decide,show 1 ≤ T+1 by omega⟩,?_⟩
  intro h
  have bad := (allPairs ..).mp ((universal ..).mp h) narrow (by simp) broad (by simp)
  have neq : ¬gap narrow broad := by unfold gap;decide
  exact neq bad.1

def late : Mode := ⟨⟨2,0,0,0,0⟩,1,0,0,0⟩
def noisy : Mode := ⟨⟨0,0,0,2,0⟩,1,0,0,0⟩
def distinctLevel : Mode := {noisy with gain:=2}

theorem timeGap :
    Works [late] 3 ∧ Works [noisy] 3 ∧ ¬Works [late,noisy] 4 ∧
    Works [late,noisy] 5 ∧ Works [late,distinctLevel] 3 := by
  simp only [universal]
  decide

def slow : Mode := {narrow with slow:=1}
theorem clockGap :
    Works [late] 3 ∧ Works [slow] 3 ∧ ¬Works [late,slow] 5 ∧ Works [late,slow] 6 := by
  simp only [universal]
  decide
end BlindFleet
