import Calibration
namespace Transfer
open Interlock
-- A controlled counting example. Each of n relevant units contributes
-- exactly one unit of joint impairment capacity. u other units do not.
-- This strong correspondence is an assumption, never inferred from a score.
def feasible (u n score f : Nat) := f ≤ n ∧ f ≤ score ∧ score ≤ f+u
def low (u score : Nat) := score-u
def high (n score : Nat) := min score n

theorem interval (u n score f : Nat) :
    feasible u n score f ↔ low u score ≤ f ∧ f ≤ high n score := by
  unfold feasible low high; omega

theorem endpoints (u n score : Nat) (a : score ≤ n+u) :
    feasible u n score (low u score) ∧ feasible u n score (high n score) := by
  unfold feasible low high; omega

def ok (n k b D w f : Nat) := ∃ c : Controller n k b, stable c D f w

theorem zones (u n k b D w score : Nat) (a : score ≤ n+u) (hw : 0 < w)
    (C : Nat) (e : C = cap n k b D w) (pos : 0 < C) :
    ((∀ f, feasible u n score f → ok n k b D w f) ↔ score < C) ∧
    ((∀ f, feasible u n score f → ¬ok n k b D w f) ↔ C + u ≤ score) ∧
    ((∃ f g, feasible u n score f ∧ feasible u n score g ∧
       ok n k b D w f ∧ ¬ok n k b D w g) ↔ C ≤ score ∧ score < C+u) := by
  have z : C ≤ n := e.symm ▸ (Nat.min_le_left n _)
  have h : ∀ f, ok n k b D w f ↔ f < C := by
    intro f; unfold ok; rw [threshold _ _ _ _ _ _ hw,e]
  obtain ⟨l,r⟩ := endpoints _ _ _ a
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro v; have := (h _).mp (v _ r); unfold high at this; omega
  · intro v f t; apply (h _).mpr; unfold feasible at t; omega
  · intro v; have s : ¬low u score < C := fun m => v _ l ((h _).mpr m)
    unfold low at s; omega
  · intro v f t g; have := (h _).mp g; unfold feasible at t; omega
  · rintro ⟨f,g,x,y,m,v⟩
    have := (h _).mp m
    have z1 : ¬g < C := fun t => v ((h _).mpr t)
    unfold feasible at x y; omega
  · intro c
    refine ⟨_,_,l,r,(h _).mpr ?_,?_⟩
    · unfold low; omega
    · intro v; have := (h _).mp v; unfold high at this; omega

-- Even requiring nondecreasing retained capability and the SAME unbounded
-- score trajectory, first loss can occur at any chosen generation.
def delayed (g t : Nat) := if t < g then 0 else 1
theorem arbitraryDate (g : Nat) :
    (∀ i j, i ≤ j → delayed g i ≤ delayed g j) ∧
    (∀ i, delayed g i ≤ i+1) ∧
    (∀ i, ok 1 1 1 1 1 (delayed g i) ↔ i < g) := by
  have c : cap 1 1 1 1 1 = 1 := by decide
  refine ⟨?_,?_,?_⟩
  · intro i j a; unfold delayed; split <;> split <;> omega
  · intro i; unfold delayed; split <;> omega
  · intro i; unfold ok; rw [threshold _ _ _ _ _ _ (by decide),c]
    unfold delayed; split <;> omega
theorem neverLost : lifetime 1 1 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) := by
  apply (lifetimeLaw _ _ _ _ _ _ (fun _ => by decide)).mpr
  intro;decide

-- A separate positive transfer assumption with a score-dependent
-- upper and lower bound on joint capability. Arbitrary score trajectory.
theorem envelope (C L U : Nat) (h : L ≤ U) :
    ((∀ f, L ≤ f → f ≤ U → f < C) ↔ U < C) ∧
    ((∀ f, L ≤ f → f ≤ U → ¬f < C) ↔ C ≤ L) ∧
    ((∃ f g, L ≤ f ∧ f ≤ U ∧ L ≤ g ∧ g ≤ U ∧ f < C ∧ ¬g < C) ↔ L < C ∧ C ≤ U) := by
  refine ⟨⟨fun a => a U h (Nat.le_refl _),fun _ _ _ _ => by omega⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro a; have := a L (Nat.le_refl _) h;omega
  · intro _ _ _ _;omega
  · rintro ⟨_,_,_,_,_,_,_,_⟩; omega
  · rintro ⟨a,b⟩;exact ⟨L,U,Nat.le_refl _,h,h,Nat.le_refl _,a,by omega⟩
end Transfer
