import Interface
namespace Calibrated
open ReadCut SampleClock Meter

/- Capture one baseline r before the original request, then retain it
   independently through failure. Every background b has |b-r|≤j.
   Baseline may be arbitrarily large; no distribution is assumed. -/
inductive Series (gain j r : Nat) : Word → Raw → Prop where
  | start : Series gain j r [] []
  | miss {w raw} : Series gain j r w raw → Series gain j r (none::w) (none::raw)
  | report {w raw} (v : Bool) (b : Nat) : b≤r+j → r≤b+j →
      Series gain j r w raw → Series gain j r (some v::w) (some (level gain v+b)::raw)

def adjust (j r : Nat) (x : Option Nat) := x.map (fun y => y+j-r)

theorem normalize {g j r : Nat} {w s} (h : Series g j r w s) :
    Output g (2*j) w (s.map (adjust j r)) := by
  induction h with
  | start => exact .start
  | miss _ ih => exact .miss ih
  | report v b a k _ ih =>
    change Output g (2*j) _ (some (level g v + b + j - r) :: _)
    rw [show level g v+b+j-r=level g v+(b+j-r) by omega]
    exact .showBit v (b+j-r) (by omega) ih

-- Exact reverse embedding of the whole absolute-nuisance experiment.
theorem reverse {g j : Nat} {w s} (h : Output g (2*j) w s) :
    Series g j j w s := by
  induction h with
  | start => exact .start
  | miss _ ih => exact .miss ih
  | showBit v k e _ ih => exact .report v k (by omega) (by omega) ih

def history (c : Budget) (n g j r : Nat) (v : Bool) (s : Raw) :=
  ∃ w, timed c n v w ∧ Series g j r w s
def meetsAll (c : Budget) (limit δ g j : Nat) (f : Nat → Raw → Option Bool) :=
  ∀ r v s, history c limit g j r v s →
    (∃ u : Raw, u <+: s ∧ f r u=some (!v) ∧ (v=false → u.length+δ≤limit)) ∧
    ∀ u : Raw, u <+: s → ∀ b, f r u=some b → b=(!v)

def controller (c : Budget) (j r : Nat) (s : Raw) :=
  policy c (2*j) (s.map (adjust j r))

theorem upper (c : Budget) (limit δ g j : Nat) (amplitude : 2*j<g)
    (slack : cost c+δ≤limit) :
    meetsAll c limit δ g j (controller c j) := by
  rintro r v s ⟨w,h,t⟩
  obtain ⟨⟨u,p,a,k⟩,b⟩ := constructive c limit δ g _ amplitude slack v _ ⟨w,h,normalize t⟩
  obtain ⟨x,l,eq,y⟩ := liftPrefix _ _ _ p
  refine ⟨⟨x,l,by unfold controller;rw [eq];exact a,by rw [y];exact k⟩,?_⟩
  exact fun z f => b _ (f.map _)

theorem exactCost (c : Budget) (limit δ g j : Nat) :
    (∃ f, meetsAll c limit δ g j f) ↔ 2*j<g ∧ cost c+δ≤limit := by
  constructor
  · rintro ⟨f,h⟩
    apply (joint c limit δ g (2*j)).mp
    refine ⟨f j,?_⟩
    rintro v s ⟨w,z,t⟩
    exact h j v s ⟨w,z,reverse t⟩
  exact fun h => ⟨_,upper c limit δ g j h.1 h.2⟩

theorem threshold (j r n : Nat) :
    sense (2*j) (adjust j r (some n))=some (decide (r+j<n)) := by
  have eq : (2*j<n+j-r) = (r+j<n) := propext (by omega)
  simp [sense,adjust,eq]

theorem exampleGain :
    (∃ f, meetsAll ⟨2,1,1,1,1⟩ 9 2 3 1 f) ∧
    (¬∃ f, meetsAll ⟨2,1,1,1,1⟩ 9 2 2 1 f) ∧
    (¬∃ f, meets ⟨2,1,1,1,1⟩ 9 2 3 101 f) := by
  simp only [exactCost,joint]
  decide
end Calibrated
