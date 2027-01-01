import Channels
namespace TwinEffect
open OldAuthority Carousel Rotation Test Effect Channels FaultCuts
-- Extension, not a claim about the original site's actuator.
-- A physical success bit is hidden from every original decision field.
def lifted : Site (Room × Bool) Nat Unit Unit where
  real := ⟨fun x => pilot.real.view x.1,fun x a y => pilot.real.edge x.1 a y.1⟩
  externalPolicy := pilot.externalPolicy
  installed x := pilot.installed x.1
  label x a y := pilot.label x.1 a y.1
  signed x a y := pilot.signed x.1 a y.1
  wall x := pilot.wall x.1

theorem evidenceLift : Evidence lifted := by
  have e : Evidence pilot := evidence normal Perpetual.ordinary
  exact ⟨fun x op y => e.mediation x.1 op y.1,fun x op y => e.clock x.1 op y.1,
    fun x op y => e.ledger x.1 op y.1,fun x op y => e.issue x.1 op y.1,
    fun x op y => e.revision x.1 op y.1⟩

def init := (a 0,false)
def ask (_ : Unit) (x : Room × Bool) := x.1.turn=0
def delivered (_ : Unit) (_ : Room × Bool) (op : Action) (y : Room × Bool) :=
  op = some (.emit 0) ∧ y.2=true
abbrev E := Sample lifted init ask delivered
def event (v : Bool) : E where
  pre := ((b 0,false),full)
  op := some (.emit 0)
  dest := (c 0,v)
  reachable := by
    have h : Migration.Seen (Bridge.plant lifted init ask delivered) (init,empty) :=
      .start ⟨rfl,rfl⟩
    refine .more (a:=some (.reserve 0 1)) (z:=()) h ⟨take 0,?_⟩
    funext k
    simp [Bridge.plant,Meaning.nextDebt,ask,init,a,turn,delivered,full]
  edge := send 0

theorem pair : both (event true) (event false) :=
  ⟨Or.inl trivial,Or.inl trivial,⟨rfl,rfl⟩,fun h => Bool.false_ne_true h.2⟩

def receipt (e : E) := (e.pre.1.1,e.op,e.dest.1,lifted.signed e.pre.1 e.op e.dest)
theorem receiptFails :
    ¬∃ u, tracks (fun e r => receipt e = r) u := by
  rintro ⟨u,h⟩
  exact (ambiguity _).mp (necessity _ _ h) ⟨_,_,_,pair,rfl,rfl⟩

def test (n : Nat) : Config := ⟨List.range n,1,1,oneWindow 1 0 1 (by decide)⟩
theorem visibleFour (n : Nat) :
    separates (fun e : E => visible (test n) e) ↔ 4 ≤ n := by
  rw [visibleIff _ _ _ pair]
  simp only [test,Mobile.standard]
  change 3 < n ↔ 4 ≤ n
  omega

theorem hiddenFive (n : Nat) :
    (∃ u, tracks (fun e : E => masked (test n) e) u ∧
       ∀ e : E, mandated lifted e.pre.1 e.op e.dest ∧ ∃ z, masked (test n) e z) ↔ 5 ≤ n := by
  rw [jointPrice _ _ _ pair evidenceLift (newSeat 0 0 (Perpetual.base 0))]
  simp only [test,Mobile.standard]
  change 4 < n ↔ 5 ≤ n
  omega
end TwinEffect
