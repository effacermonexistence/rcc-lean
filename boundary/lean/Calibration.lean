import BinaryWork

/-!
The target bit is reported in a frame that changes with observer mode.
An allowed channel supplies either its calibration bit or a fixed default;
the public availability mask is fixed before any state is selected.
The view contains the report AND ALL permitted calibration bits.
The task is not to recover the whole infinite mode stream.
-/
namespace RCC.Observer.Calibration
open RCC.Observer RCC.Observer.Work RCC.Audit

def parity : Nat → Modes → Bool
  | 0, _ => false
  | n+1, m => Bool.xor (parity n m) (m n)

def report (n : Nat) (x : Input) := Bool.xor x.1 (parity n x.2)

def seen (mask : Modes) (m : Modes) : Modes := fun i => if mask i then m i else false

def view (n : Nat) (mask : Modes) (x : Input) : Input := (report n x, seen mask x.2)
def target (x : Input) := x.1
def complete (n : Nat) (mask : Modes) := ∀ i, i < n → mask i = true

def off : Modes := fun _ => false
def full : Modes := fun _ => true
def single (i : Nat) : Modes := fun j => decide (j = i)

theorem parityOff (n : Nat) : parity n off = false := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [parity,ih,off]

theorem paritySingle (n i : Nat) : parity n (single i) = decide (i < n) := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    simp only [parity,ih,single]
    by_cases eq : n = i
    · subst i
      simp
    · have h : i < n + 1 ↔ i < n := by omega
      simp [h,eq]

theorem paritySeen (n : Nat) (mask m : Modes) (ready : complete n mask) :
    parity n (seen mask m) = parity n m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity,ih (fun i h => ready i (Nat.lt_succ_of_lt h))]
    rw [show seen mask m n = m n by simp [seen,ready n (Nat.lt_succ_self n)]]

theorem xorCancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem missingPair (n : Nat) (mask : Modes) (i : Nat) (lt : i < n)
    (absent : mask i ≠ true) :
    view n mask (false,off) = view n mask (true,single i) := by
  apply Prod.ext
  · simp [view,report,parityOff,paritySingle,lt]
  · funext j
    by_cases e : j = i
    · subst j
      simp [view,seen,absent]
    · simp [view,seen,off,single,e]

theorem decode (n : Nat) (mask : Modes) (ready : complete n mask) (x : Input) :
    report n (view n mask x) = target x := by
  change Bool.xor (Bool.xor x.1 (parity n x.2)) (parity n (seen mask x.2)) = x.1
  rw [paritySeen n mask _ ready,xorCancel]

theorem separateIff (n : Nat) (mask : Modes) :
    Separates (view n mask) target ↔ complete n mask := by
  constructor
  · intro sep i hi
    apply Classical.byContradiction
    intro absent
    have h : false = true := sep _ _ (missingPair n mask i hi absent)
    contradiction
  · intro ready x y eq
    exact (decode n mask ready x).symm.trans
      ((congrArg (report n) eq).trans (decode n mask ready y))

/-- Full access: the raw transcript has a mathematical inverse even on
the entire input, not just on the bit of interest. -/
theorem invertible (n : Nat) (x : Input) :
    view n full (view n full x) = x := by
  apply Prod.ext
  · exact decode n full (fun _ _ => rfl) x
  · funext i
    rfl

/-- A syntactic program, constructed without the state's hidden values. -/
def adjust : Nat → Formula
  | 0 => .wire none
  | n+1 => .join Bool.xor (adjust n) (.wire (some n))

theorem adjustCost (n : Nat) : cost (adjust n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [adjust,cost,ih]

theorem adjustValue (n : Nat) (x : Input) : eval (adjust n) x = report n x := by
  induction n with
  | zero => simp [adjust,eval,coord,report,parity]
  | succ n ih => simp only [adjust,eval,ih,report,coord,parity,Bool.xor_assoc]

/-- Lower bound for EVERY formula, independent of its chosen binary gates.
Flipping the target alone forces use of the report. Flipping the target and
one relevant mode bit together fixes the report and forces that mode wire. -/
theorem adjustLower (n : Nat) (mask : Modes) (p : Formula)
    (ok : ∀ x, eval p (view n mask x) = target x) : n ≤ cost p := by
  have first : none ∈ wires p := by
    apply essential p none (view n mask (false,off)) (view n mask (true,off))
    · intro j ne
      cases j with
      | none => exact False.elim (ne rfl)
      | some _ => rfl
    · rw [ok,ok]
      exact Bool.false_ne_true
  have rest : ∀ i, i < n → some i ∈ wires p := by
    intro i lt
    apply essential p (some i) (view n mask (false,off)) (view n mask (true,single i))
    · intro j ne
      cases j with
      | none => simp [coord,view,report,parityOff,paritySingle,lt]
      | some k =>
        have diff : k ≠ i := fun e => ne (congrArg some e)
        simp [coord,view,seen,off,single,diff]
    · rw [ok,ok]
      exact Bool.false_ne_true
  exact Nat.le_of_succ_le_succ (Nat.le_trans (covers n (wires p) first rest) (fanInBound p))

/-- Sharp threshold for the bit itself, including n = 0 and arbitrary
availability of coordinates outside the active prefix. -/
theorem exactThreshold (n b : Nat) (mask : Modes) :
    Exact (view n mask) target (budget b) ↔ complete n mask ∧ n ≤ b := by
  constructor
  · rintro ⟨p,ok⟩
    exact ⟨(separateIff n mask).mp ((RCC.exactCriterion _ _).mp ⟨_,ok⟩),
      Nat.le_trans (adjustLower n mask p.val ok) p.property⟩
  · rintro ⟨ready,bound⟩
    refine ⟨⟨adjust n,by rw [adjustCost]; exact bound⟩,?_⟩
    intro x
    exact (adjustValue n _).trans (decode n mask ready x)

/-- Same threshold for ALL Boolean questions about the target bit.
Unary relabeling is free. The program is explicit for each question. -/
theorem sharp (n b : Nat) (mask : Modes) :
    Universal (view n mask) target (budget b) ↔ complete n mask ∧ n ≤ b := by
  constructor
  · rintro ⟨c,ok⟩
    exact (exactThreshold n b mask).mp ⟨c id,ok id⟩
  · rintro ⟨ready,bound⟩
    refine ⟨fun q => ⟨.post q (adjust n),?_⟩,?_⟩
    · change cost (adjust n) ≤ b
      rw [adjustCost]
      exact bound
    · intro q s
      exact congrArg q ((adjustValue n _).trans (decode n mask ready s))

/-- The information test passes but the compute test fails. -/
theorem pureWork (n b : Nat) (small : b < n) :
    Separates (view n full) target ∧ ¬ Capacity (view n full) target (budget b) := by
  have sep := (separateIff n full).mpr (fun _ _ => rfl)
  exact ⟨sep,fun cap => (Nat.not_le_of_lt small)
    (((sharp n b full).mp ((universalIff _ _ _).mpr ⟨sep,cap⟩)).2)⟩

/-- No bound on postprocessing (even outside the formula class) helps
when a single active bit is missing. -/
theorem noComputeRepair (n : Nat) (mask : Modes) (i : Nat) (hi : i < n)
    (missing : mask i = false) :
    ¬ RCC.Fidelity.Reconstruct (view n mask) target := by
  intro recov
  have h := (separateIff n mask).mp ((RCC.exactCriterion _ _).mp recov) i hi
  rw [missing] at h
  contradiction

/-- Instability occurs even with zero ambiguity after full calibration. -/
theorem changeWithoutBlindness (n : Nat) (pos : 0 < n) :
    report n (false,off) ≠ report n (false,single 0) ∧
      Universal (view n full) target (budget n) := by
  refine ⟨?_,(sharp n n full).mpr ⟨fun _ _ => rfl,Nat.le_refl _⟩⟩
  simp [report,parityOff,paritySingle,pos]

/-- A separate zero-cost program can be hardwired for each fixed mode.
Uniformity requires picking one program BEFORE the hidden mode is known. -/
theorem modeSplit (n : Nat) (mask : Modes) (b : Nat) (small : b < n) :
    (∀ m : Modes, ∃ p : Program 0, ∀ y : Bool,
      budget 0 p (view n mask (y,m)) = y) ∧
    ¬ Exact (view n mask) target (budget b) := by
  refine ⟨?_,fun yes => (Nat.not_le_of_lt small) (((exactThreshold n b mask).mp yes).2)⟩
  intro m
  exact ⟨⟨.post (fun y => Bool.xor y (parity n m)) (.wire none),Nat.le_refl 0⟩,
    fun y => xorCancel y (parity n m)⟩

end RCC.Observer.Calibration

#print axioms RCC.Observer.Calibration.parityOff
#print axioms RCC.Observer.Calibration.paritySingle
#print axioms RCC.Observer.Calibration.paritySeen
#print axioms RCC.Observer.Calibration.xorCancel
#print axioms RCC.Observer.Calibration.missingPair
#print axioms RCC.Observer.Calibration.decode
#print axioms RCC.Observer.Calibration.separateIff
#print axioms RCC.Observer.Calibration.invertible
#print axioms RCC.Observer.Calibration.adjustCost
#print axioms RCC.Observer.Calibration.adjustValue
#print axioms RCC.Observer.Calibration.adjustLower
#print axioms RCC.Observer.Calibration.exactThreshold
#print axioms RCC.Observer.Calibration.sharp
#print axioms RCC.Observer.Calibration.pureWork
#print axioms RCC.Observer.Calibration.noComputeRepair
#print axioms RCC.Observer.Calibration.changeWithoutBlindness
#print axioms RCC.Observer.Calibration.modeSplit
