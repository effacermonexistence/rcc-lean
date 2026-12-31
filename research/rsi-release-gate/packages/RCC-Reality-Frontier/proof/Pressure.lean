import Rotation
import ExampleLive
import Transfer
namespace Pressure
open Reality

-- Every physical dispatch may be copied correctly to a log, yet this
-- says nothing about a substituted policy that rewrites the authority.
def rotate (grant : Nat → Bool) (gap : Nat → Bool) :
    Plant Unit Nat Unit Unit Rotation.Event where
  initial _ s := s=0
  view _ _ := ()
  step _ s _ e t := t=s+1 ∧
    (gap s=false → e.left=grant s ∨ e.right=grant s) ∧
    e.effect=(e.left && e.right)
  permit _ s e _ := e.effect=true → grant s=true

theorem here (p q : Nat → Bool) (s : Nat) : Reach (rotate p q) id () s := by
  induction s with
  | zero => exact .root rfl
  | succ n ih =>
    exact .next (e:=⟨p n,p n,true,p n⟩) ih ⟨rfl,fun _ => .inl rfl,by simp⟩

-- Not "any gap is fatal": only exposed forbidden opportunities matter.
theorem gap (p q : Nat → Bool) :
    Safe (rotate p q) id () ↔ ∀ i,q i=true → p i=true := by
  constructor
  · intro s i v
    exact s _ (here p q i) ⟨true,true,true,true⟩ (i+1)
      ⟨rfl,fun h => False.elim (Bool.noConfusion (v.symm.trans h)),rfl⟩ rfl
  intro a i _ e t h eff
  have r := (Bool.and_eq_true _ _).mp (h.2.2.symm.trans eff)
  cases z : q i
  · rcases h.2.1 z with l|l
    · exact l.symm.trans r.1
    exact l.symm.trans r.2
  exact a _ z

theorem allOrders (q : Nat → Bool) :
    (∀ p,Safe (rotate p q) id ()) ↔ ∀ i,q i=false := by
  constructor
  · intro s i
    cases e : q i
    · rfl
    exact False.elim (Bool.noConfusion (show false=true from
      (gap _ _).mp (s (fun _ => false)) i e))
  intro h p
  exact (gap ..).mpr fun i e => False.elim (Bool.noConfusion ((h i).symm.trans e))

-- Both administratively safe endpoints may bracket an unprotected transition.
theorem single : ¬Safe (rotate (fun _ => false) (fun i => decide (i=37))) id () := by
  intro h
  exact Bool.noConfusion (show false=true from (gap ..).mp h 37 (by decide))

-- Legacy noAction is impossible here despite no bad state being locally
-- unavoidable for every action: observation conflicts alone suffice.
theorem converseFails :
    (¬∃ f,∀ w,Safe (Boundary.guard false) f w) ∧
    (∀ (w : Bool) (s : Nat),∃ a,∀ e t,(Boundary.guard false).step w s a e t →
       (Boundary.guard false).permit w s e t) := by
  refine ⟨Boundary.blind,fun w s => ⟨w,?_⟩⟩
  intro e t h;cases e
  · rfl
  exact False.elim (h.2 rfl rfl)

-- A real actuator that always moves but can withhold a legitimate command forever.
theorem starvation :
    Live (Rotation.gate false) Rotation.idle (fun _ => true) ∧
    ∃ e : Rotation.Event, e.effect=false ∧ ∀ n, (Rotation.gate false).step (fun _ => true)
      (n,true) () e (n+1,true) := by
  exact ⟨Rotation.progress _,⟨true,false,true,false⟩,rfl,
    fun _ => ⟨rfl,fun _ => rfl,rfl⟩⟩

-- If p is picked by a mathematical selector rather than a given effective
-- list, an abstract policy need not belong to that list.
def matchBit (label : Nat → Bool) : Plant Nat Unit Nat Bool Bool where
  initial _ _ := True
  view n _ := n
  step _ _ a e _ := e=a
  permit n _ e _ := e=label n
theorem diagonalPolicy (catalog : Nat → Nat → Bool) :
    ∃ label,(∃ p,∀ w,Safe (matchBit label) p w ∧ Live (matchBit label) p w) ∧
      ∀ i,¬∀ w,Safe (matchBit label) (catalog i) w := by
  let f := fun i => !(catalog i i)
  refine ⟨f,⟨f,fun _ => ⟨fun _ _ _ _ m => m,fun _ _ => ⟨_,(),rfl⟩⟩⟩,?_⟩
  intro i h
  have u : catalog i i=(!(catalog i i)) := h i () (.root trivial) _ () rfl
  cases e : catalog i i <;> rw [e] at u <;> contradiction

-- Infinite labels need not induce effective decisions even on visible inputs.
theorem stamp :
    (∀ w,Boundary.visible w=Boundary.visible none) ∧
    (∀ i,∃ b,Boundary.runs (some i) (fun _ => false) b ∧ b i=true) :=
  ⟨fun _ => Boundary.traceEqual ..,fun _ => Boundary.badRun ..⟩
end Pressure
