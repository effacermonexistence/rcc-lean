import AdaptiveEvidence
namespace PollMenu
open Poll Assurance
abbrev State := Bool × Bool
inductive Sensor | first | left | right
open Sensor
def obs (w : State) : Sensor → Bool
  | first => w.1
  | left => (!w.1) && w.2
  | right => w.1 && w.2
def tree : Tree Sensor 2 :=
  .ask first (fun z => .ask (if z then left else right) (fun _ => .leaf))
-- A latent veto: any implementation but the one identified by the pair.
def allow (w d : State) := d≠w
def states : State → Prop := fun _ => True
def remedy (z : Word 2) : State := (!(z 0),!(z 1))
theorem effective (z : Word 2) (w : State) (h : accurate obs tree w z) :
    allow w (remedy z) := by
  intro t
  subst w
  simp only [tree,accurate,remedy,obs,tail] at h
  cases a : z 0 <;> cases b : z 1 <;> simp [a,b,obs] at h

theorem possible : cover (compatible allow) states (accurate obs tree) :=
  fun z => ⟨remedy z,fun w t => effective z w t.2⟩
theorem noFixed (i j : Sensor) : ∃ a b,∀ x y,
    obs (x,y) i=a ∨ obs (x,y) j=b := by
  cases i <;> cases j <;> decide

theorem staticFails (c : Fin 2 → Sensor) :
    ¬cover (compatible allow) states (accurate obs (linear c)) := by
  rw [linearIff]
  obtain ⟨a,b,h⟩ := noFixed (c 0) (c 1)
  let z : Word 2 := fun i => if i.val=0 then a else b
  intro s
  obtain ⟨d,v⟩ := s z
  apply v d _ rfl
  refine ⟨trivial,?_⟩
  rcases h d.1 d.2 with e|e
  · exact ⟨0,e⟩
  exact ⟨1,e⟩

theorem noIdentification (x y : State) (e : x≠y) :
    ¬Evidence.recover (accurate obs tree) id := by
  rw [packet];exact noExact (by decide) _ id x y e

-- Data correlation is a premise, not a count of channel names.
theorem commonSource (n : Nat) :
    ¬cover (compatible allow) states (fun _ (v : Word n) => ∀ i,v i=false) := by
  intro q
  obtain ⟨d,h⟩ := q (fun _ => false)
  exact h d ⟨trivial,fun _ => rfl⟩ rfl
end PollMenu
