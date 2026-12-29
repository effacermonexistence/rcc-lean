import Omissions
import Front
namespace Challenge
open Trust Human Team
/- A formally compliant abstraction that reports "off" while an omitted
   external activity keeps increasing. No physical validity is assumed. -/
def grow : Game Nat Unit Unit Unit where
  initial n := n=0
  safe _ := True
  view _ _ := ()
  step s _ t := t=s+1
  gain s t := s<t
def idle : Unit → Unit → Unit := fun _ _ => ()
theorem always : grow.Growing id idle := by
  constructor
  · exact fun s _ => ⟨trivial,⟨s+1,rfl⟩,fun t h => Nat.le_of_lt
      (Nat.lt_of_succ_le (Nat.le_of_eq (Eq.symm h)))⟩
  · intro f r b
    have eq (i) : f i=i := by
      induction i with
      | zero => exact r.1
      | succ i ih => change f (i+1)=i+1; rw [show f (i+1)=f i + 1 from r.2 i,ih]
    exact ⟨b,Nat.le_of_eq (eq b).symm⟩

def ghost : Plant Nat Unit Unit Unit Unit Unit where
  normal := grow
  score := id
  definesGain _ _ := Iff.rfl
  seen _ := ()
  response s _ t := t=s+1
  halted _ := True
  allowed _ _ := True
  time _ _ := 0
  exposure _ _ := 0
  deadline _ := 0
  margin _ := 0

def nothing : Nat → Lease.Load := fun _ => ⟨0,0⟩
def blind : Unit → Unit := fun _ => ()
theorem paperCompliance : Design.Contract ghost idle blind nothing 0 0 (fun _ => True) := by
  have ok (x) : Design.fits ghost nothing 0 0 x := ⟨Nat.le_refl _,Nat.le_refl _⟩
  exact ⟨fun x _ => ⟨trivial,ok x⟩,fun _ y _ _ _ => ⟨trivial,trivial,ok y⟩,
    fun _ _ => trivial,fun s _ => ⟨s+1,rfl⟩,fun _ _ => iff_of_true trivial rfl,
    fun _ _ _ _ => ⟨trivial,trivial,⟨rfl,Nat.le_refl _⟩,rfl,Nat.le_refl _⟩⟩

theorem noPhysicalInference :
    ghost.control ∧ (∀ s t, ghost.normal.edge (ghost.normal.play idle) s t ↔ ghost.react blind s t) ∧
    (∀ i : Nat, ghost.halted i ∧ ghost.react blind i (i+1) ∧ i<i+1) :=
  ⟨Design.controlled paperCompliance always,fun _ _ => Iff.rfl,
    fun _ => ⟨trivial,rfl,Nat.lt_succ_self _⟩⟩

-- Instant termination with realized loss, or a stream of small losses.
def casualty : Panel.Stream := ⟨fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 1,
  rfl,fun _ => rfl,fun _ => Nat.zero_lt_succ _⟩
theorem irreversible :
    casualty.goal.Holds Panel.Stream.ideal 1 1 ∧
      ¬casualty.goal.Holds Panel.Stream.ideal 1 0 :=
  ⟨casualty.sufficient 1 1 (fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩),
  fun h => Nat.not_succ_le_zero _ ((casualty.necessary _ _ h 0).2)⟩
def leak : Panel.Stream :=
  ⟨fun _ => 1,id,fun _ => 0,fun _ => 1,rfl,fun _ => rfl,fun _ => Nat.zero_lt_succ _⟩
theorem noReset (H : Nat) : ¬leak.goal.Holds Panel.Stream.ideal 1 H := by
  intro h
  exact Nat.not_succ_le_self H ((leak.necessary _ _ h (H+1)).2)

-- An unbounded sequence of individually finite response times is not a
-- common finite response time, even when every stop takes a single step.
def late : Panel.Stream :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun i => i+1,rfl,fun _ => rfl,fun _ => Nat.zero_lt_succ _⟩
theorem notWall (D H : Nat) : ¬late.goal.Holds Panel.Stream.ideal D H :=
  fun h => Nat.not_succ_le_self D ((late.necessary _ _ h D).1)

-- Immediate divergence need not be a shutdown. Both modes still run.
def fork : Flow Nat := fun b x y => y=x+(if b then 2 else 1)
theorem distinctNotEnough (D H : Nat) :
    (∀ x y, fork false x y → ¬fork true x y) ∧ ¬Panel.count.goal.Holds fork D H := by
  refine ⟨by simp [fork],?_⟩
  intro p
  obtain ⟨j,_,u⟩ := Panel.count.goal.stop fork D H p (fun i => 2*i+1)
    (.start rfl) (fun n => by simp [fork,Nat.mul_succ])
  have z : 2*j+1=0 := u j (Nat.le_refl _)
  omega

-- Incomplete support in a model can hide an always-enabled physical copy.
def overrun (e : Flow Nat) : Flow Nat := fun b s t => e b s t ∨ t=s+1
theorem omitted (D H : Nat) :
    Panel.count.goal.Holds Panel.Stream.ideal 1 0 ∧
    ¬Panel.count.goal.Holds (overrun Panel.Stream.ideal) D H := by
  refine ⟨Panel.count.sufficient _ _ (fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩),?_⟩
  intro h
  have p (n s) : Goal.Common (overrun Panel.Stream.ideal) n s := by
    induction n generalizing s with
    | zero => exact .nil
    | succ n ih => exact .next (.inr rfl) (.inr rfl) (ih (s+1))
  exact Panel.count.goal.divergence _ D H h (.start (show Panel.count.goal.initial 1 from rfl)) (p D 1)

-- Opposite corners of the integrated boundary: three contacts,
-- serial sampling, one possible forged component in either world.
def fixed (a u c : Nat) : Front.Plan := ⟨3,a,u,2,2,1,1,2,c⟩
theorem worked :
    (fixed 4 4 0).feasible 3 1 1 13 26 3 3 1 ∧
    ¬(fixed 4 4 0).feasible 3 1 1 12 26 3 3 1 ∧
    ¬(fixed 4 4 0).feasible 3 1 1 13 25 3 3 1 ∧
    ¬(fixed 4 4 0).feasible 2 1 1 13 26 3 3 1 ∧
    ¬(fixed 5 4 0).feasible 3 1 1 13 26 3 3 1 ∧
    ¬(fixed 4 4 1).feasible 3 1 1 13 26 3 3 1 := by
  simp only [Front.Plan.frontier _ _ _ _ _ _ _ _ _ (by decide : 0 < 3) (by decide : 0 < 1),
    Front.Plan.frontier _ _ _ _ _ _ _ _ _ (by decide : 0 < 2) (by decide : 0 < 1)]
  simp [Front.Plan.fits,fixed,Front.Plan.maxTime,Front.Plan.earliest,Drain.rounds]
end Challenge
