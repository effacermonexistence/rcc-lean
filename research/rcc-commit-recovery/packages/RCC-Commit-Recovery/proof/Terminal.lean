import Integrated
namespace Terminal
/- One scope, immutable ticket identities. A pending ticket is an
   irrevocable obligation. Time is relative to a common external clock.
   A tick across a due item is a violation; silence is not clock progress. -/
inductive Slot where
  | free
  | spent
  | due (left : Nat)
  deriving DecidableEq, Repr

structure State (I : Type) where
  stopped : Bool
  atId : I → Slot

inductive Cmd (I : Type) where
  | status (stopped : Bool)
  | reserve (i : I) (limit : Nat)
  | emit (i : I)
  | veto
  | quiet
  | tick
  deriving DecidableEq, Repr

variable {I : Type}
open Slot
def debt : Slot → Prop
  | due _ => True
  | _ => False

def capable (s : State I) (i : I) := s.stopped=false ∧ s.atId i=free

def valid (s : State I) : Cmd I → Prop
  | .status z => s.stopped=z
  | .reserve i _ => capable s i
  | .emit i => debt (s.atId i)
  | .veto => True
  | .quiet => s.stopped=true ∧ ∀ i, ¬debt (s.atId i)
  | .tick => ∀ i, s.atId i≠due 0

def down : Slot → Slot
  | due t => due (t-1)
  | k => k

variable [DecidableEq I]
def write (s : State I) (i : I) (k : Slot) : State I :=
  ⟨s.stopped,fun j => if j=i then k else s.atId j⟩

def step (s : State I) : Cmd I → State I
  | .reserve i h => write s i (due h)
  | .emit i => write s i spent
  | .veto => ⟨true,s.atId⟩
  | .tick => ⟨s.stopped, fun i => down (s.atId i)⟩
  | _ => s

def legal (s : State I) : List (Cmd I) → Prop
  | [] => True
  | a::tail => valid s a ∧ legal (step s a) tail

def refines (old new : State I) := ∀ w, legal new w → legal old w
def equivalent (old new : State I) := refines old new ∧ refines new old

-- The semantic handoff relation, old state on the LEFT.
def matchSlot : Slot → Slot → Prop
  | due d, due e => e≤d
  | due _, _ => False
  | _, due _ => False
  | _, _ => True

def carry (s t : State I) : Prop :=
  t.stopped=s.stopped ∧ (∀ i, capable t i → capable s i) ∧
    (∀ i, matchSlot (s.atId i) (t.atId i))

omit [DecidableEq I] in
theorem dueIff {x y : Slot} (m : matchSlot x y) : debt x ↔ debt y := by
  cases x <;> cases y <;> simp_all [debt,matchSlot]

omit [DecidableEq I] in
theorem permits {s t : State I} (h : carry s t) (c : Cmd I) (v : valid t c) :
    valid s c := by
  obtain ⟨a,b,m⟩ := h
  cases c with
  | status z => exact a.symm.trans v
  | reserve i _ => exact b i v
  | emit i => exact (dueIff (m i)).mpr v
  | veto => trivial
  | quiet => exact ⟨a.symm.trans v.1,fun i u => v.2 i ((dueIff (m i)).mp u)⟩
  | tick =>
    intro i x
    have k := m i;rw [x] at k
    have z : t.atId i ≠ due 0 := v i
    cases u : t.atId i <;> simp_all [matchSlot]

omit [DecidableEq I] in
theorem downOK {x y : Slot} (m : matchSlot x y) : matchSlot (down x) (down y) := by
  cases x <;> cases y <;> simp_all [down,matchSlot] <;> omega

theorem rewriteBoth {s t : State I} (h : carry s t) (i : I)
    (k : Slot) (blocked : k≠free) : carry (write s i k) (write t i k) := by
  refine ⟨h.1,?_,?_⟩
  · intro j y
    by_cases q : j=i
    · simp [capable,write,q,blocked] at y
    have v := h.2.1 j (by simpa [capable,write,q] using y)
    simpa [capable,write,q] using v
  intro j
  by_cases q : j=i
  · cases k <;> simp [write,q,matchSlot]
  simpa [write,q] using h.2.2 j

theorem together {s t : State I} (h : carry s t) (c : Cmd I) :
    carry (step s c) (step t c) := by
  cases c with
  | status | quiet => exact h
  | reserve i l => exact rewriteBoth h i (due l) (by simp)
  | emit i => exact rewriteBoth h i spent (by simp)
  | veto => exact ⟨rfl,by simp [capable,step],h.2.2⟩
  | tick =>
    have keep (k : Slot) : down k=free ↔ k=free := by cases k <;> simp [down]
    refine ⟨h.1,?_,fun i => downOK (h.2.2 i)⟩
    intro i
    simpa only [step,capable,keep] using h.2.1 i

theorem sufficient {s t : State I} (h : carry s t) : refines s t := by
  intro w
  induction w generalizing s t with
  | nil => exact fun _ => trivial
  | cons a w ih =>
    intro z
    exact ⟨permits h a z.1,ih (together h a) z.2⟩

theorem refl (s : State I) : refines s s := fun _ k => k
theorem trans {a b c : State I} (f : refines a b) (g : refines b c) :
    refines a c := fun w h => f w (g w h)
end Terminal
