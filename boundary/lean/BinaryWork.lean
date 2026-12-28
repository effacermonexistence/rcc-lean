import FourBridge

/-!
Explicit computational model. The input is supplied jointly, not by
sequential queries. Charge one for every two-input Boolean combination;
any input, constant, or unary postprocessing costs zero. Programs are
formula trees, not arbitrary RAM machines, circuits with sharing or LLMs.
-/
namespace RCC.Observer.Work
open RCC.Observer

abbrev Modes := Nat → Bool
abbrev Input := Bool × Modes
abbrev Wire := Option Nat

def coord (x : Input) : Wire → Bool
  | none => x.1
  | some i => x.2 i

inductive Formula where
  | const (b : Bool)
  | wire (i : Wire)
  | post (f : Bool → Bool) (p : Formula)
  | join (f : Bool → Bool → Bool) (p q : Formula)

def eval : Formula → Input → Bool
  | .const b, _ => b
  | .wire i, x => coord x i
  | .post f p, x => f (eval p x)
  | .join f p q, x => f (eval p x) (eval q x)

def cost : Formula → Nat
  | .const _ | .wire _ => 0
  | .post _ p => cost p
  | .join _ p q => cost p + cost q + 1

def wires : Formula → List Wire
  | .const _ => []
  | .wire i => [i]
  | .post _ p => wires p
  | .join _ p q => wires p ++ wires q

abbrev Program (b : Nat) := {p : Formula // cost p ≤ b}
def budget (b : Nat) (p : Program b) := eval p.val

theorem fanInBound (p : Formula) : (wires p).length ≤ cost p + 1 := by
  induction p with
  | const _ => exact Nat.zero_le _
  | wire _ => exact Nat.le_refl _
  | post _ _ ih => exact ih
  | join _ _ _ l r =>
    simp only [wires,List.length_append,cost]
    omega

theorem depends (p : Formula) (x y : Input)
    (agree : ∀ i, i ∈ wires p → coord x i = coord y i) :
    eval p x = eval p y := by
  induction p with
  | const _ => rfl
  | wire i => exact agree i (by simp [wires])
  | post f _ ih => exact congrArg f (ih agree)
  | join f _ _ l r =>
    simp only [eval]
    rw [l (fun i h => agree i (List.mem_append.mpr (Or.inl h))),
        r (fun i h => agree i (List.mem_append.mpr (Or.inr h)))]

theorem essential (p : Formula) (i : Wire) (x y : Input)
    (agree : ∀ j, j ≠ i → coord x j = coord y j)
    (diff : eval p x ≠ eval p y) : i ∈ wires p := by
  apply Classical.byContradiction
  intro h
  exact diff (depends p x y (fun j used => agree j (fun e => h (e ▸ used))))

/-- Count the distinct listed inputs; no hypothesis of read-once syntax. -/
theorem covers (n : Nat) (l : List Wire) (present : none ∈ l)
    (allBits : ∀ i, i < n → some i ∈ l) : n + 1 ≤ l.length := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => contradiction
    | cons _ _ => simp
  | succ n ih =>
    have h := allBits n (Nat.lt_succ_self n)
    have kept : none ∈ l.erase (some n) := by
      rw [List.mem_erase_of_ne (by simp : (none : Wire) ≠ some n)]
      exact present
    have smaller := ih (l.erase (some n)) kept (by
      intro i hi
      rw [List.mem_erase_of_ne (by simp [Nat.ne_of_lt hi] : (some i : Wire) ≠ some n)]
      exact allBits i (Nat.lt_succ_of_lt hi))
    have len := List.length_erase_of_mem h
    have pos : 0 < l.length := List.length_pos_of_mem h
    omega

end RCC.Observer.Work

#print axioms RCC.Observer.Work.fanInBound
#print axioms RCC.Observer.Work.depends
#print axioms RCC.Observer.Work.essential
#print axioms RCC.Observer.Work.covers
