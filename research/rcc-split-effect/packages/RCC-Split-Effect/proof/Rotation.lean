import Carousel
namespace Rotation
open WitnessCut Charters FaultCuts Succession Terminal TimedSwap Carousel OldAuthority

-- A canonical healthy path. Different sets and thresholds actually
-- take office. Service is a witness, not a liveness guarantee under
-- arbitrary withholding, compromise or unbounded scheduling failure.
def turn (g t : Nat) (k : State Nat) : Room := ⟨g,t,tolerance g,k⟩
def a (j : Nat) := turn (3*j) j (Perpetual.base j)
def b (j : Nat) := turn (3*j+1) j (Perpetual.pending j 1)
def c (j : Nat) := turn (3*j+2) j (Perpetual.base (j+1))
def next (x : Room) : Action × Room :=
  if x.turn%3=0 then (some (.reserve x.tick 1),b x.tick)
  else if x.turn%3=1 then (some (.emit x.tick),c x.tick)
  else (some .tick,a (x.tick+1))
def normal : Schedule :=
  ⟨fun x _ => next x,fun x => 4*x.turn,fun _ _ _ _ => False⟩
def actual := run normal Perpetual.ordinary

theorem newSeat (g t : Nat) (s : State Nat) :
    qualified (Carousel.installed (turn g t s)) :=
  (criterion ..).mpr (by simp [turn,tolerance];omega)

theorem honest {x y : Room} {op : Action} (choice : next x=(op,y))
    (time : y.tick=x.tick+cost op) (advance : y.turn=x.turn+1)
    (action : localOK x.ledger op y.ledger)
    (ok : issued Perpetual.ordinary x.tick op) (newOK : y.omissions≤1) :
    actual.edge x op y := by
  obtain ⟨f,r⟩ := (splitDuty ..).mp action
  refine ⟨time,advance,?_,[],by simp,?_⟩
  · exact fun _ v => v.1
  intro i active _
  exact ⟨active,.inr ⟨choice,.inr f,.inr ok,.inr newOK,.inr r⟩⟩

theorem take (j : Nat) : actual.edge (a j) (some (.reserve j 1)) (b j) := by
  apply honest
  · simp [next,a,turn,show 3*j%3=0 by omega,b]
  · rfl
  · rfl
  · exact ⟨⟨rfl,by simp [a,turn,Perpetual.base]⟩,Perpetual.unchanged _⟩
  · exact ⟨by decide,Perpetual.fresh _ _⟩
  exact (criterion ..).mp (newSeat ..)

theorem send (j : Nat) : actual.edge (b j) (some (.emit j)) (c j) := by
  apply honest
  · simp [next,b,turn,show (3*j+1)%3=1 by omega,c]
  · rfl
  · rfl
  · refine ⟨by simp [b,turn,valid,Perpetual.pending,write,debt],?_⟩
    change carry (step (Perpetual.pending j 1) (.emit j)) (Perpetual.base (j+1))
    rw [Perpetual.completed];apply Perpetual.unchanged
  · trivial
  exact (criterion ..).mp (newSeat ..)

theorem advance (j : Nat) : actual.edge (c j) (some .tick) (a (j+1)) := by
  apply honest
  · simp [next,c,turn,show (3*j+2)%3=2 by omega,a]
  · rfl
  · simp only [c,a,turn];omega
  · exact Perpetual.conforms _ _ _ (Perpetual.Move.clock j)
  · trivial
  exact (criterion ..).mp (newSeat ..)

theorem cycle (j : Nat) : RawReach actual (a 0) j (a j) := by
  induction j with
  | zero => exact .first
  | succ j ih =>
    have u : RawReach actual (a 0) j (b j) :=
      RawReach.next (a:=some (.reserve j 1)) ih (take j)
    have v : RawReach actual (a 0) j (c j) :=
      RawReach.next (a:=some (.emit j)) u (send j)
    exact RawReach.next (a:=some .tick) v (advance j)

theorem productive (j : Nat) : ∃ x y, RawReach actual (a 0) j x ∧
    actual.edge x (some (.emit j)) y :=
  ⟨b j,c j,RawReach.next (a:=some (.reserve j 1)) (cycle j) (take j),send j⟩

theorem replaces {s : Schedule} {p : Policy Nat Unit} {x y : Room} {op : Action}
    (edge : (run s p).edge x op y) :
    ∀ i, i∈seats x.turn → i∉seats y.turn :=
  fun i => disjoint _ _ i (by rw [edge.2.1];omega)

theorem nonePermanent (i : Nat) :
    ∃ j, RawReach actual (a 0) j (a j) ∧ i∉seats (a j).turn := by
  exact ⟨i+1,cycle _,by simp [seats,a,turn];omega⟩

theorem noFork {s : Schedule} {p : Policy Nat Unit} {x y z root : Room}
    {op alt : Action} {t : Nat} (init : root.omissions≤1) (start : root.tick=0)
    (reachable : RawReach (run s p) root t x)
    (l : (run s p).edge x op y) (r : (run s p).edge x alt z) :
    (op,y)=(alt,z) := by
  have u := allVersions _ (evidence s p) ((criterion root).mpr init) start reachable
  exact exclusive s p u.1 l r

theorem terminal {s : Schedule} {p : Policy Nat Unit} {x y root : Room} {t : Nat}
    (init : root.omissions≤1) (start : root.tick=0)
    (seed : origin p 0 root.ledger)
    (R B : Nat) (issuers : ∀ i, Switching.recorded (p.src i) (R+B) p.b p.f)
    (i : Nat) (late : R+B+(p.w+p.skew)-1+p.lag≤t)
    (reachable : RawReach (run s p) root t x) :
    ¬(run s p).edge x (some (.emit i)) y :=
  noLate _ (evidence s p) ((criterion root).mpr init) start seed R B issuers i late reachable
end Rotation
