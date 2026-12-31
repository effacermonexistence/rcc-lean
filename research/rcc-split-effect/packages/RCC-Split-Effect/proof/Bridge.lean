import Incumbent
import Migration
namespace Bridge
open Meaning Migration OldAuthority Charters Terminal Succession
variable {X I V Q K R : Type} [DecidableEq I]
variable (s : Site X I V Q) (root : X)
  (issue : K → X → Prop) (pay : K → X → Option (Cmd I) → X → Prop)
def plant : Plant X Unit (Option (Cmd I)) Unit K where
  init x := x=root
  step x a _ y := s.real.edge x a y
  safe _ := True
  allowed _ _ := True
  answer _ := ()
  openReq := issue
  paid k x a _ y := pay k x a y

variable (L : X → R) (d : R → K → Prop)
local notation "P" => plant s root issue pay

theorem qualifiedOn (ev : Evidence s) (good : qualified (s.installed root))
    (t) (h : Seen P t) : qualified (s.installed t.1) := by
  induction h with
  | @start t h =>
    have e : t.1 = root := h.1
    rw [e]; exact good
  | @more x y a z _ h ih => exact (current s ev ih (a:=a) (y:=y.1) h.1).2.2

-- No assumed test coverage for the new obligation.
theorem exactGap (ev : Evidence s) (good : qualified (s.installed root)) :
    honest P L d ↔
    d (L root) = (fun _ => False) ∧
      ∀ t, Seen P t → ∀ a y, s.real.edge t.1 a y →
        (d (L y) ≠ nextDebt P (d (L t.1)) t.1 a () y → marked s t.1 a y) := by
  rw [migration]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i root rfl,fun t w a y e n => False.elim (n (h t w a () y e))⟩
  · rintro ⟨i,h⟩
    constructor
    · intro x u
      have e : x = root := u
      rw [e]; exact i
    intro t w a z y e
    cases z
    apply Classical.byContradiction
    intro n
    have q := qualifiedOn s root issue pay ev good t w
    obtain ⟨b,v,f⟩ := h t w a y e n
    obtain ⟨j,l,r⟩ := q.1.1 _ _ _ (ev.mediation _ _ _ e) v
    exact f j r l

-- Two independent dimensions of a single edit in a small test harness.
-- The new threshold allows m omissions. The event b is pending and unpaid.
def carries (keep : Bool) := ∀ b : Bool, (keep && b) = b
def threshold (mode m : Nat) := Incumbent.change mode 1 m 0 1 = true ∧ m ≤ 1

theorem four : (threshold 0 1 ∧ carries true) ∧
    (threshold 0 1 ∧ ¬ carries false) ∧
    (¬ threshold 1 2 ∧ carries true ∧ Incumbent.change 1 1 2 0 1 = true) ∧
    (¬ threshold 1 2 ∧ ¬ carries false) := by
  have a : threshold 0 1 := by unfold threshold; decide +kernel
  have b : ¬ threshold 1 2 := fun h => by have := h.2; omega
  have c : carries true := fun _ => rfl
  have e : ¬ carries false := fun h => by have := h true; contradiction
  exact ⟨⟨a,c⟩,⟨a,e⟩,⟨b,c,Incumbent.delayedLoss.1⟩,b,e⟩
end Bridge
#print axioms Bridge.qualifiedOn
#print axioms Bridge.exactGap
#print axioms Bridge.four

namespace Test
open Bridge Meaning Migration Carousel Rotation
def pilot := site normal Perpetual.ordinary
-- External trial: at the start of round j request an emission on ticket j.
def request (j : Nat) (_ : Unit) (x : Room) := x.turn=3*j
def paid (j : Nat) (_ : Unit) (_ : Room) (op : Action) (_ : Room) :=
  op = some (.emit j)
def trial (j : Nat) := plant pilot (a j) (request j) (paid j)
def empty : Unit → Prop := fun _ => False
def full : Unit → Prop := fun _ => True

theorem path (j : Nat) :
    Seen (trial j) (a j,empty) ∧ Seen (trial j) (b j,full) ∧
    Seen (trial j) (c j,empty) := by
  have h : Seen (trial j) (a j,empty) := .start ⟨rfl,rfl⟩
  have g : Seen (trial j) (b j,full) := by
    refine .more (a:=some (.reserve j 1)) (z:=()) h ⟨take j,?_⟩
    funext k
    simp [nextDebt,trial,plant,request,paid,full,a,turn]
  refine ⟨h,g,.more (a:=some (.emit j)) (z:=()) g ⟨send j,?_⟩⟩
  funext k
  simp [nextDebt,trial,plant,paid,empty]

theorem needsABit (j : Nat) {R : Type} (L : Room → R) (d : R → Unit → Prop)
    (h : honest (trial j) L d) :
    L (a j) ≠ L (b j) ∧ L (b j) ≠ L (c j) := by
  obtain ⟨i,m,n⟩ := path j
  have A : d (L (a j)) = empty := h _ i
  have B : d (L (b j)) = full := h _ m
  have C : d (L (c j)) = empty := h _ n
  have diff : full ≠ empty := by intro e; have q : empty () := e ▸ (show full () from trivial); exact q
  constructor
  · intro e; rw [e,B] at A; exact diff A
  · intro e; rw [e,C] at B; exact diff B.symm

def summary (x : Room) := (x.tick, Charters.qualified (installed x))
theorem summaryFails (j : Nat) :
    ¬ ∃ d, commute (trial j) summary d := by
  rintro ⟨d,h⟩
  apply (needsABit j summary d ((migration _ _ _).mpr h)).1
  exact Prod.ext rfl (propext ⟨fun _ => newSeat ..,fun _ => newSeat ..⟩)

theorem bitOnThree (j : Nat) :
    ∃ l : Room → Bool, l (a j)=false ∧ l (b j)=true ∧ l (c j)=false := by
  refine ⟨fun x => decide (x.turn=3*j+1),?_⟩
  simp [a,b,c,turn]
end Test
#print axioms Test.path
#print axioms Test.needsABit
#print axioms Test.summaryFails
#print axioms Test.bitOnThree
namespace Test
open Bridge Meaning Migration Carousel Rotation
-- The full reachable set from arbitrary starting round j.
def phase (j : Nat) (s : Hist Room Unit) :=
  ∃ i, j ≤ i ∧ ((s.1=a i ∧ s.2=empty) ∨
    (s.1=b i ∧ s.2=(fun _ => i=j)) ∨ (s.1=c i ∧ s.2=empty))

theorem invariant (j : Nat) (s) (h : Seen (trial j) s) : phase j s := by
  induction h with
  | start h => exact ⟨j,Nat.le_refl _,.inl ⟨h.1,h.2⟩⟩
  | @more x y op z _ e ih =>
    have E : actual.edge x.1 op y.1 := e.1
    obtain ⟨i,u,H⟩ := ih
    rcases H with ⟨q,d⟩|⟨q,d⟩|⟨q,d⟩
    · rw [q] at E
      have t := exclusive normal Perpetual.ordinary (newSeat ..) E (take i)
      obtain ⟨o,r⟩ := Prod.mk.inj t
      refine ⟨i,u,.inr (.inl ⟨r,?_⟩)⟩
      rw [e.2,q,d,o]
      funext k
      simp [trial,plant,nextDebt,empty,request,paid,a,turn]
      omega
    · rw [q] at E
      have t := exclusive normal Perpetual.ordinary (newSeat ..) E (send i)
      obtain ⟨o,r⟩ := Prod.mk.inj t
      refine ⟨i,u,.inr (.inr ⟨r,?_⟩)⟩
      rw [e.2,q,d,o]
      funext k
      simp [trial,plant,nextDebt,empty,request,paid,b,turn,show 3*i+1≠3*j by omega]
    · rw [q] at E
      have t := exclusive normal Perpetual.ordinary (newSeat ..) E (advance i)
      obtain ⟨o,r⟩ := Prod.mk.inj t
      refine ⟨i+1,by omega,.inl ⟨r,?_⟩⟩
      rw [e.2,q,d,o]
      funext k
      simp [trial,plant,nextDebt,empty,request,paid,c,turn,show 3*i+2≠3*j by omega]

theorem singleBit (j : Nat) :
    commute (trial j) (fun x => decide (x.turn=3*j+1)) (fun b _ => b=true) := by
  apply (migration _ _ _).mp
  intro s h
  obtain ⟨i,_,H⟩ := invariant j s h
  rcases H with ⟨q,d⟩|⟨q,d⟩|⟨q,d⟩ <;> rw [q,d] <;> funext k <;>
    simp [a,b,c,turn,empty] <;> omega
end Test
#print axioms Test.invariant
#print axioms Test.singleBit
