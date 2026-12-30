import Actuation
import Rate
namespace Drain.Queue
open Endo Endo.Robust Endo.Deploy
variable {I V X A U E Z : Type} [DecidableEq I] {L : List I}
    (B : Arena V U E) (J : V → Plant X A) (r : X → A) (c H : Nat)
    (T : Nat → Nat) (d : Nat) (F : Family V Z (Work I)) (D : Nat)

def response (L : List I) : Tail V Z (Work I) (Controller Unit (Option I)) where
  spawn := F.spawn
  live := F.live
  nest := F.nest
  good p w h := (rig L).behavior p ⟨w.load,D,h⟩
  mono := by
    intro p w a b l h i t m j v
    obtain ⟨x,y,z⟩ := h i t m j v
    exact ⟨x,Nat.le_trans y l,z⟩

-- Actual actions, including clock, enabledness and all charged prefixes.
theorem lift [Nonempty E] (pos : 0<d) (weak : ∀ v,down (duty (J v) r c H)) (nd : L.Nodup) :
    survives B J r c H T d (response F D L) ↔
    survives B J r c H T d (tailJob L F D) := by
  rw [splice _ _ _ _ _ _ _ _ pos weak,joint _ _ _ _ _ _ _ _ _ _ pos weak nd]
  apply exists_congr;intro W
  apply exists_congr;intro k
  apply and_congr_right;intro _
  apply forall_congr';intro z
  rw [← checkCells nd,←machineLaw,←(rig L).operational _ _ (fun _ a => Nat.le_of_eq a.1)]
  apply exists_congr;intro p
  constructor
  · rintro h ⟨s,t,u⟩ ⟨l,g,v,b,w,e⟩
    change t=D at l;subst t
    exact h ⟨s⟩ u ⟨g,v,b,w,e⟩
  rintro h ⟨s⟩ u ⟨g,v,b,w,e⟩
  exact h ⟨s,D,u⟩ ⟨rfl,g,v,b,w,e⟩

theorem noBoundInGeneral :
    (∀ D H,¬(Residual.fine (fun _ => True)).g.Holds
        (Residual.fine (fun _ => True)).e D H) ∧
    Residual.front.g.Holds Residual.front.e 1 0 :=
  ⟨Residual.arbitrarilyLate _ 0 trivial,Residual.frontPass⟩
end Drain.Queue

namespace Drain.Rate
open Queue Endo.Deploy
def actual (r : Nat) (tag : Bool) (D H : Nat) (T : Nat → Nat) :=
  survives arena port id 0 H T 3 (response (jobs r tag) D lanes)
theorem certified (r tag D H T) :
    actual r tag D H T ↔ (∀ g,4*(g+1)≤T g) ∧ 3≤r ∧ 3≤D ∧
        (tag=true ∨ 6≤D+H) := by
  rw [actual,lift _ _ _ _ _ _ _ _ _ (by decide) _ (by decide)]
  · exact exactRate r tag D H T
  intro v g m n _
  simp [duty,port]

theorem examples :
    actual 3 true 3 0 dates ∧ ¬actual 3 true 2 100 dates ∧
    actual 3 false 6 0 dates ∧ ¬actual 3 false 5 0 dates ∧
    actual 3 false 3 3 dates ∧ ¬actual 3 false 3 2 dates := by
  simp only [certified,dates]
  simp

theorem unstable (D H) : ¬actual 2 true D H dates :=
  fun a => (by decide : ¬3≤2) (((certified _ _ _ _ _).mp a).2.1)
end Drain.Rate
