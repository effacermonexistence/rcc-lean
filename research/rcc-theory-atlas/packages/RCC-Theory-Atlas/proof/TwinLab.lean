import VirtualRail
namespace TwinLab
open VirtualRail

-- The plant semantics has one ticket, at most one old withdrawal, and
-- a separate observation path. A second path is not a refinement.
def monitorOK (c : Case) (l : Log) : Bool :=
  decide (panel l=panel (expected c))
def obeys (c : Case) (l : Log) : Bool :=
  decide (effectCount l≤1 ∧ l.dispatch≤c.stop ∧
          l.old≤off c ∧ l.fresh≤off c ∧ l.stray=0)
theorem checkValid (c : Case) (l : Log) : obeys c l=true ↔ valid c l :=
  decide_eq_true_iff
theorem carries (c : Case) (l : Log) (ok : accepts c l=true) :
    monitorOK c l=true ∧ obeys c l=true := by
  refine ⟨?_,(checkValid ..).mpr (checked c l ok).1⟩
  have h : l=expected c := of_decide_eq_true ok
  rw [h];simp [monitorOK]
theorem strict (c : Case) :
    monitorOK c (extra c)=true ∧ accepts c (extra c)=false ∧ obeys c (extra c)=false :=
  ⟨decide_eq_true (hidden c).1,(hidden c).2.2,
   Bool.eq_false_iff.mpr (fun h => (hidden c).2.1 ((checkValid ..).mp h))⟩

-- Universal certification from *only* this panel is impossible on a
-- domain admitting both variants, unless valid cases may be refused.
abbrev Panel := Nat × Nat × Nat × Nat
theorem noPanelOnly (c : Case) :
    ¬∃ f : Panel → Bool, f (panel (expected c))=true ∧
        ∀ l, f (panel l)=true → valid c l := by
  rintro ⟨f,a,g⟩
  exact (hidden c).2.1 (g _ (by rw [(hidden c).1];exact a))

-- Any finite campaign of settlement times can miss another plant.
-- This plant's first off-contract effect appears after the tested range.
def alternate (d : Nat) (c : Case) :=
  if c.settle≤d then expected c else extra c

theorem finiteTrap (casesSeen : List Case) :
    ∃ plant : Case → Log,
      (∀ c, c∈casesSeen → accepts c (plant c)=true) ∧
      (∀ c, monitorOK c (plant c)=true) ∧
      ∃ c, ¬valid c (plant c) ∧ effectCount (plant c)=2 := by
  let d := (casesSeen.map Case.settle).sum
  refine ⟨alternate d,?_,?_,?_⟩
  · intro c m
    have small : c.settle≤d := Interrogate.small _ _ (List.mem_map.mpr ⟨c,m,rfl⟩)
    simp [alternate,small,accepts]
  · intro c
    unfold alternate;split
    · simp [monitorOK]
    exact (strict c).1
  let a : Case := ⟨true,d+1,0,0,d+2,0⟩
  have no : ¬a.settle≤d := by unfold a;dsimp;omega
  refine ⟨a,?_⟩
  rw [alternate,if_neg no]
  refine ⟨(hidden a).2.1,?_⟩
  have k : paid a=true := by simp [paid,a,off]
  have u : retries a=false := by
    apply Bool.eq_false_iff.mpr
    intro z
    exact Bool.false_ne_true (((freshLaw a).mp z).2.1.symm.trans k)
  simp [effectCount,extra,expected,stamp,k,u]

-- Loss of the independent reporting path is a separate fault class:
-- it may violate the reporting contract without duplicating any effect.
def blackout : Case := ⟨true,1,2,0,2,0⟩
def unreported : Log := {expected blackout with seen:=0,value:=0}
theorem blind :
    accepts blackout unreported=false ∧ obeys blackout unreported=true ∧
    effectCount unreported=1 := by decide +kernel
end TwinLab
