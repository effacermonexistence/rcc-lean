import Switching
namespace Counterviews
open Mobile Turnover WindowBudget OnlineWindow

def yesRows : Log := [[0,1],[1,2],[0,2]]
def noRows : Log := [[0,1],[1,2],[0,1]]
def view (x : Log) :=
  (x.map size, (List.range 3).map (fun i => decide (i∈x.flatten)))

theorem information :
    view yesRows=view noRows ∧
    allow 1 1 yesRows=true ∧ allow 1 1 noRows=false := by decide +kernel

theorem cannotCompress :
    ¬ ∃ f : (List Nat × List Bool) → Bool, ∀ t, f (view t)=allow 1 1 t := by
  rintro ⟨f,h⟩
  have z := h yesRows
  rw [information.1,h,information.2.1,information.2.2] at z;contradiction

theorem notOne : ¬∃ r, r∈yesRows ∧ 1+1<size r := by
  simp [yesRows]
  decide +kernel

-- Even the pair [[0,1],[2,3]] gives opposite decisions under
-- one fixed exception group and two different exception groups.
theorem swap :
    grant 1 1 [[[0,1],[2,3]]]=true ∧
    grant 1 1 [[[0,1]],[[2,3]]]=false := by decide +kernel

theorem hidden : ¬robust 1 1 yesRows := by
  rw [hiddenReset]
  exact notOne

theorem copying : allow 0 1 [[0,0,0],[0,0]]=false ∧
    allow 0 1 [[0],[1]]=false ∧ allow 0 1 [[0,1]]=true := by decide +kernel

-- Splitting a sound grant can make it unavailable. Conversely,
-- combining two true epochs into an untruthful single row can
-- turn two legal fault sets into a fabricated grant.
theorem samePool :
    size ([[0],[1]] : Log).flatten = size ([[0,1]] : Log).flatten ∧
    possible 0 1 [[0],[1]] ∧ ¬possible 0 1 [[0,1]] := by
  refine ⟨rfl,(executable ..).mp (by decide +kernel),(Mobile.exact ..).mp (by decide +kernel)⟩

theorem serviceGap :
    (∃ policy, burst 3 1 0 1 2 policy) ∧ ¬∃ policy, solves 3 1 0 1 2 policy := by
  rw [burstIff _ _ _ _ _ (by decide),serviceIff _ _ _ _ _ (by decide)]
  decide

theorem turnoverGap :
    (∃ policy, objective 4 0 1 1 [2] policy) ∧
    ¬∃ policy, objective 4 0 1 1 [1,1] policy := by
  rw [frontier _ _ _ _ _ (by simp),frontier _ _ _ _ _ (by simp)]
  decide

-- Delay illustration: R=10, B=2, W=3, J=1, L=2.
theorem exampleTime :
    (∀ src : Unit → Source, ∀ v out,
      Switching.recorded src (10+2) 1 1 →
      Switching.judgedBy src 1 1 3 1 2 v out → ∀ u, 17≤u → ¬out u) ∧
    (∃ src : Unit → Source, ∃ v out,
      Switching.recorded src (10+2) 1 1 ∧
      Switching.judgedBy src 1 1 3 1 2 v out ∧ out 16) :=
  ⟨fun _ _ _ h c => Switching.endToEnd (R:=10) (B:=2) h c,
    Switching.sharp 10 2 1 1 3 1 2 (by decide) (by decide)⟩
end Counterviews
