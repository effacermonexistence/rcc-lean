import PhysicalBoundary

/-! Non-vacuity and sharpness. A two-bit site on the integer line receives
signals from its neighbors and sends signals both ways. No identity sensor
for the remote site. The observer is a cell of the very world at issue. -/
namespace RCC.Sync.Line
open RCC.Sync RCC.Sync.Physical RCC.Observer.Compression

abbrev Cell := Bool × Bool
abbrev Field := Int → Cell

def distance (i j : Int) := (i-j).natAbs

theorem triangle (i j k : Int) : distance i k ≤ distance i j + distance j k := by
  unfold distance
  omega

/-- Reversible local scattering and transport at speed one. -/
def lattice : Medium Int Cell where
  dist := distance
  diag := fun i => by simp [distance]
  tri := triangle
  speed := 1
  step := fun _ f i => ((f (i+1)).1 ^^ (f (i+1)).2,(f (i-1)).1)
  near := by
    intro _ f g x h
    rw [h (x+1) (by unfold distance; omega),h (x-1) (by unfold distance; omega)]

/-- A cell at i emits its first bit to i+1. Its earlier second bit is
reconstructed from the other outgoing signal and that first bit. -/
def undo (f : Field) (i : Int) : Cell :=
  ((f (i+1)).2,(f (i+1)).2 ^^ (f (i-1)).1)

theorem leftInverse (n : Nat) (f : Field) : undo (lattice.step n f) = f := by
  funext i
  simp only [undo,lattice,Int.add_sub_cancel,Int.sub_add_cancel]
  cases h : f i with
  | mk a b => cases a <;> cases b <;> rfl

theorem reversible : ReversibleSteps lattice := by
  intro n f g e
  exact (leftInverse n f).symm.trans ((congrArg undo e).trans (leftInverse n g))

def elsewhere (f : Field) (i : {z : Int // z ≠ 0}) := f i.val

/-- All local readings from tick zero to T inclusive. The rule may be any
mathematical function of the question and that whole record. -/
abbrev Rule (T : Nat) := (Field → Bool) → (Fin (T+1) → Cell) → Option Bool

def site (T : Nat) (rule : Rule T) : ObserverSpec where
  State := Field
  Channel := Fin (T+1)
  Reading := fun _ => Cell
  sense := fun t f => atTick lattice f t.val 0
  Internal := Cell
  External := {i : Int // i ≠ 0} → Cell
  inner := fun f => atTick lattice f T 0
  outer := fun f => elsewhere (atTick lattice f T)
  act := rule

theorem localEvent (T : Nat) (i : Fin (T+1)) :
    i.val ≤ T ∧ lattice.dist 0 0 + i.val*lattice.speed ≤ T*lattice.speed := by
  have bound : i.val ≤ T := Nat.le_of_lt_succ i.isLt
  exact ⟨bound,by simpa [lattice,distance] using bound⟩

def instanceAt (T : Nat) (rule : Rule T) : Cut (site T rule) where
  Site := Int
  Cell := Cell
  medium := lattice
  here := 0
  there := (T : Int) + 1
  T := T
  init := id
  selfPart := id
  environment := elsewhere
  innerNow := fun _ => rfl
  outerNow := fun _ => rfl
  faithful := by
    intro a b self rest
    apply preserves lattice reversible T
    funext i
    by_cases e : i = 0
    · subst i
      exact self
    · exact congrFun rest ⟨i,e⟩
  extract := fun v i => v ⟨(i.val,0),localEvent T i⟩
  observer := fun _ => rfl
  distance := by simp [lattice,distance]; omega
  freelyPrepared := allFieldsVariable (false,false) (true,false) (by decide) _
  injectiveSteps := reversible

theorem everyDeadline (T : Nat) (rule : Rule T) :
    ¬ Syncs (total (site T rule)) (fun f => atTick lattice f T) :=
  (failureIff _ _).mpr (currentCollision _ (instanceAt T rule))

theorem everyCone (T : Nat) :
    ¬ Syncs (cone lattice 0 T) (fun f => atTick lattice f T) := by
  intro yes
  have all := (exactRadius lattice 0 T reversible (false,false) (true,false)
    (by decide)).mp yes
  have bad := all ((T : Int)+1)
  simp [lattice,distance] at bad
  omega

/-- Same local rule, sites and bound. The environment is nonconstant, but
if exactly two complementary patterns are admissible, the initial local
bit already determines the entire pattern. No distant message is needed. -/
def correlated (b : Bool) (i : Int) : Cell := (b,if i = 0 then b else !b)

theorem correlationRescue (T : Nat) (rule : Rule T) :
    Syncs (fun b => total (site T rule) (correlated b))
      (fun b => atTick lattice (correlated b) T) := by
  apply (syncCriterion _ _).mpr
  intro b c eq
  have e : correlated b 0 = correlated c 0 := congrFun eq ⟨0,Nat.zero_lt_succ T⟩
  have same : b = c := congrArg Prod.fst e
  rw [same]

/-- One admissible class violates persistence. Remote variation is real at
tick zero but is erased while the observer's own bit survives. -/
def eraser : Medium Int Bool where
  dist := distance
  diag := fun i => by simp [distance]
  tri := triangle
  speed := 1
  step := fun _ f i => if i = 0 then f i else false
  near := by
    intro _ _ _ x h
    rw [h x (by simp [distance])]

theorem erasureRescue :
    VariableAt (id : (Int → Bool) → Int → Bool) 2 ∧
    (1*eraser.speed < eraser.dist 0 2) ∧
    Syncs (fun f : Int → Bool => f 0) (fun f => atTick eraser f 1) := by
  refine ⟨allFieldsVariable false true (by decide) _,by decide,(syncCriterion _ _).mpr ?_⟩
  intro f g eq
  funext i
  change (if i = 0 then f i else false) = (if i = 0 then g i else false)
  by_cases e : i = 0
  · subst i
    exact eq
  · simp [e]

/-- A deliberately granted same-tick global side channel removes the
obstruction. It is not delivered by the local update rule. -/
theorem fullSideRescue (T : Nat) :
    Syncs (fun f => (cone lattice 0 T f,atTick lattice f T)) (fun f => atTick lattice f T) :=
  ⟨fun x => some x.2,fun _ => rfl⟩

end RCC.Sync.Line

#print axioms RCC.Sync.Line.triangle
#print axioms RCC.Sync.Line.leftInverse
#print axioms RCC.Sync.Line.reversible
#print axioms RCC.Sync.Line.localEvent
#print axioms RCC.Sync.Line.everyDeadline
#print axioms RCC.Sync.Line.everyCone
#print axioms RCC.Sync.Line.correlationRescue
#print axioms RCC.Sync.Line.erasureRescue
#print axioms RCC.Sync.Line.fullSideRescue
