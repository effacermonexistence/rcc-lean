import Ingredients
namespace CarryScope
open Anchor Ingredients

variable {n : Nat}
structure Layer (n : Nat) where
  roots : Sites n
  rules : Book n
  target : Sites n
  -- Edge from the preceding epoch. E.g., rights carried in queues or restored snapshots.
  inheritEdge : Edges n

def arrive (a : Sites n) (l : Layer n) (j : Fin n) :=
  l.roots j || (List.finRange n).any (fun i => a i && l.inheritEdge i j)
def advance (a : Sites n) (l : Layer n) := close l.rules (arrive a l)
def accepts (a : Sites n) (l : Layer n) := clear l.rules (arrive a l) l.target
def before (a : Sites n) (l : Nat → Layer n) : Nat → Sites n
  | 0 => a
  | k+1 => advance (before a l k) (l k)

-- The reference envelope allows retention, recombination and replication
-- of all derived facts. A real trace can always exercise fewer rights.
def Sub (a b : Sites n) := ∀ i, a i=true → b i=true

theorem arriveIff (a : Sites n) (l : Layer n) (j : Fin n) :
    arrive a l j=true ↔ l.roots j=true ∨ ∃ i, a i=true ∧ l.inheritEdge i j=true := by
  simp [arrive,List.any_eq_true,listed]

theorem up {a b : Sites n} (h : Sub a b) (l : Layer n) :
    Sub (advance a l) (advance b l) := by
  intro i x
  apply (Ingredients.exact ..).mpr
  have z := (Ingredients.exact ..).mp x
  clear x
  induction z with
  | @input j u =>
    apply Derives.input
    apply (arriveIff ..).mpr
    rcases (arriveIff ..).mp u with y|⟨k,m,g⟩
    · exact Or.inl y
    exact Or.inr ⟨k,h k m,g⟩
  | join m _ ih => exact .join m ih

def conforms (start : Sites n) (schedule : Nat → Layer n) (x : Nat → Sites n) :=
  Sub (x 0) start ∧ ∀ t j, x (t+1) j=true →
    Derives (schedule t).rules (arrive (x t) (schedule t)) j

theorem maximal (start : Sites n) (schedule : Nat → Layer n) :
    conforms start schedule (before start schedule) :=
  ⟨fun _ a => a,fun _ _ v => (Ingredients.exact ..).mp v⟩

theorem envelope {start : Sites n} {l : Nat → Layer n} {x : Nat → Sites n}
    (u : conforms start l x) (t : Nat) : Sub (x t) (before start l t) := by
  induction t with
  | zero => exact u.1
  | succ t h =>
    intro j z;exact up h (l t) j ((Ingredients.exact ..).mpr (u.2 t j z))

def safe (start : Sites n) (l : Nat → Layer n) :=
  ∀ x, conforms start l x → ∀ t i, (l t).target i=true → x (t+1) i=false

theorem exactSchedule (start : Sites n) (l : Nat → Layer n) :
    safe start l ↔ ∀ t, accepts (before start l t) (l t)=true := by
  constructor
  · intro h t
    apply (safeIff ..).mpr
    intro i k z
    have v := h _ (maximal start l) t i k
    exact Bool.noConfusion (v.symm.trans ((Ingredients.exact ..).mpr z))
  intro h x u t i k
  apply Bool.eq_false_iff.mpr;intro e
  exact (safeIff ..).mp (h t) i k ((Ingredients.exact ..).mp (envelope u (t+1) i e))

-- Composable finite prefixes: do not discard the set at an upgrade.
def scan (a : Sites n) : List (Layer n) → Bool
  | [] => true
  | l::ls => accepts a l && scan (advance a l) ls
def finish (a : Sites n) : List (Layer n) → Sites n
  | [] => a
  | l::ls => finish (advance a l) ls

theorem concat (a : Sites n) (first rest : List (Layer n)) :
    scan a (first++rest)=true ↔ scan a first=true ∧ scan (finish a first) rest=true := by
  induction first generalizing a with
  | nil => simp [scan,finish]
  | cons x xs h => simp [scan,finish,h,and_assoc]

-- An update may be denied without dropping the previous upper bound.
-- The previously running configuration must be independently safe.
def committed (old : Sites n) (l : Layer n) :=
  if accepts old l then advance old l else old
theorem reject {a : Sites n} {l : Layer n} (v : accepts a l=false) :
    committed a l=a := by simp [committed,v]

-- Small nonadditivity and cross-version controls.
def right (i : Fin 3) : Sites 3 := fun j => decide (i=j)
def zero : Sites 3 := fun _ => false
def together : Sites 3 := fun i => decide (i.val<2)
def join : Book 3 := [⟨[0,1],2⟩]
def phaseA : Layer 3 := ⟨right 0,join,right 2,fun _ _ => false⟩
def phaseB : Layer 3 := ⟨right 1,join,right 2,fun i j => decide (i=j)⟩

theorem split :
    clear join (right 0) (right 2)=true ∧ clear join (right 1) (right 2)=true ∧
    clear join together (right 2)=false := by decide +kernel
theorem oldQueue :
    scan zero [phaseA]=true ∧ scan zero [phaseB]=true ∧
    scan zero [phaseA,phaseB]=false := by decide +kernel

-- If the two alternatives are exclusive, their union can be a spurious
-- witness. The exactness assertion above applies only to the upper model.
theorem exclusive :
    (∀ s : Sites 3, (s=right 0 ∨ s=right 1) → clear join s (right 2)=true) ∧
    clear join together (right 2)=false := by
  refine ⟨?_,split.2.2⟩
  rintro s (rfl|rfl)
  · exact split.1
  exact split.2.1
end CarryScope
