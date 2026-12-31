import Geometric
import PairLab

namespace DischargeBridge
open Drain Arrival
variable {P B F : Type}

-- Independent supply and any unmodeled recharge must be covered by
-- the boundary hypothesis. A zero report is not such a hypothesis.
def fedBy (board : Trip.Board P B F) (feed : Nat → Nat) :=
  ∀ t, 0<feed t → ∃ f p, Trip.openPath board f p t

theorem isolated {board : Trip.Board P B F} {feed : Nat → Nat} {cut : Nat}
    (cover : Trip.covered board cut) (site : fedBy board feed) :
    ∀ t, cut≤t → feed t=0 := by
  intro t on
  by_cases b : 0<feed t
  · obtain ⟨f,p,openAt⟩ := site t b
    exact ((Trip.deadline ..).mpr cover (fun _ _ => True) f p t on trivial openAt).elim
  omega

def system (initial cap rate burn : Nat) (feed : Nat → Nat) :=
  Tail.stockLaw initial cap (fun _ => rate) (fun _ => burn) feed

variable {initial cap rate burn cut : Nat} {feed : Nat → Nat}
theorem capped (r : Run (system initial cap rate burn feed)) (fits : initial ≤ cap)
    (t : Nat) : r.stock t≤cap := by
  cases t with
  | zero => exact Nat.le_trans r.init fits
  | succ t => exact Nat.le_trans (r.move t) (Nat.min_le_left ..)

-- Feed t enters the NEXT stock; the last pre-cut feed may still
-- be present at the cut. Starting the post-cut model with zero is unsound.
def rebase (r : Run (system initial cap rate burn feed))
    (fits : initial≤cap) (off : ∀ t, cut≤t → feed t=0) :
    Run (Tail.passive cap rate burn) where
  stock i := r.stock (cut+i)
  use i := r.use (cut+i)
  init := capped r fits cut
  localCap i := r.localCap (cut+i)
  funded i := r.funded (cut+i)
  move := by
    intro t
    have a := r.move (cut+t)
    simp only [system,Tail.stockLaw,off _ (Nat.le_add_right ..),Nat.add_zero] at a
    exact Nat.le_trans a (Nat.min_le_right ..)

theorem sustained {board : Trip.Board P B F}
    (cover : Trip.covered board cut) (site : fedBy board feed)
    (r : Run (system initial cap rate burn feed)) (fits : initial≤cap)
    (drain lag : Nat) (empties : cap ≤ drain*burn)
    (outcome : Nat → Prop)
    (related : ∀ t, outcome t → ∃ i, 0<r.use i ∧ i≤t ∧ t≤i+lag) :
    Finality.TimeSafe 0 (cut+drain+lag) outcome := by
  have off := isolated cover site
  let q := rebase r fits off
  have idle : Finality.TimeSafe (0+cut) drain (fun i => 0<r.use i) := by
    intro i h active
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show cut≤i by omega)
    have y := (Tail.pulse cap rate burn drain 1).mpr
      (show min rate (cap-drain*burn)<1 by omega) q j (by omega)
    change r.use (cut+j)<1 at y;omega
  apply Finality.delay (req:=0) (sense:=cut) (cut:=drain) (delivery:=lag) idle
  intro t e;obtain ⟨i,h,_,u⟩ := related t e;exact ⟨i,h,u⟩

-- A debit and a delivered effect are different variables. Every
-- microstep below has enough stored energy or an explicit inflow.
-- With zero post-cut inflow the cumulative bound may still be positive.
def edge (loss : Nat) : Transient.Graph Nat :=
  fun x a b y => a≤x ∧ y≤x-a-loss+b

theorem pays (loss start : Nat) :
    Transient.Bounded (edge loss) start start := by
  apply (Transient.potential ..).mpr
  refine ⟨id,Nat.le_refl _,?_⟩
  intro x y a b _ p
  unfold edge at p;dsimp;omega

theorem immediate (loss start : Nat) :
    CountTransfer.postStop (edge loss) start ↔ start=0 := by
  constructor
  · intro b
    have w : edge loss start start 0 0 := ⟨Nat.le_refl _,Nat.zero_le _⟩
    exact b _ _ _ _ (Transient.one w) rfl
  rintro rfl x a b n run z
  have h := pays loss 0 x a b n run
  omega

-- Concrete nonzero work before clearance. A visible request at t=0
-- does not imply that stock after the trip was empty.
theorem nontrivial :
    (∃ r : Run (Tail.passive 6 2 2), r.use 2=2) ∧
    (∀ r : Run (Tail.passive 6 2 2), ∀ i, 3≤i → r.use i<1) := by
  exact ⟨⟨greedy _ 2,by decide +kernel⟩,
    (Tail.pulse ..).mpr (by decide +kernel)⟩
end DischargeBridge
