import Retention
namespace Incumbent
open QuorumLab
-- Each replacement chooses how many approvals the next slot can omit.
-- One synthetic fault position; its vote may be withheld or supplied.
-- mode 0: incumbent checks the entire edit.
-- mode 1: incumbent checks the present transition only.
-- mode 2: incoming threshold is used for its own installation.
def change (mode old next faulty arbitrary : Nat) :=
  let flags := if mode=1 ∨ next≤1 then 15 else 11
  pass (if mode=2 then next else old) flags faulty arbitrary

theorem forward (old next faulty arbitrary : Nat)
    (ok : old≤1) (f : faulty<4) (t : arbitrary<2)
    (y : change 0 old next faulty arbitrary=true) : next≤1 := by
  by_cases q : next≤1
  · exact q
  have v := failBad old 11 faulty arbitrary ok (by decide) f t
  simp [change,q,v] at y

inductive History : Nat → Prop where
  | start : History 1
  | edit {x y f t} : History x → f<4 → t<2 → change 0 x y f t=true → History y

theorem closure {x} (h : History x) : x≤1 := by
  induction h with
  | start => decide
  | edit _ m n yes ih => exact forward _ _ _ _ ih m n yes

theorem alternative : History 0 := History.edit (f:=0) (t:=0) .start
  (by decide) (by decide) (by decide +kernel)

theorem delayedLoss :
    change 1 1 2 0 1=true ∧ change 0 1 2 0 1=false ∧
    pass 2 14 1 1=true ∧ pass 1 14 1 1=false := by decide +kernel

theorem selfLoss :
    change 2 1 4 0 0=true ∧ change 0 1 4 0 0=false := by decide +kernel

-- A fresh quartet of role names is needed per logical slot in
-- Carousel. Two sets of four reusable positions can host these roles
-- under slot isolation. This proves a labeling fact, not erasure or
-- retirement of old authority.
def station (g j : Nat) := 4*(g%2)+j

theorem bounded (g j : Nat) (h : j<4) : station g j<8 := by unfold station;omega
theorem injective (g i j : Nat) (e : station g i=station g j) : i=j := by
  unfold station at e;omega
theorem separated (g i j : Nat) (a : i<4) (b : j<4) :
    station g i≠station (g+1) j := by unfold station;omega
theorem reuse (g i : Nat) : station g i=station (g+2) i := by unfold station;omega
end Incumbent
