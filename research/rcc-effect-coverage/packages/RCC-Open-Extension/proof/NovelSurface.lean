import Admission
namespace NovelSurface
open Anchor Ingredients CarryScope Extension Admission

-- Base alphabet 0: request, 1: reviewed intermediate, 2: direct write.
-- Abstract run permits the reviewed intermediate, not a direct write.
def base : Contract 3 2 :=
  ⟨[⟨[0],1⟩],fun k => decide (k=0),fun i j => decide (i=2 ∧ j=0)⟩

-- Expanded: request, two helper roles, one old terminal, one new slot.
def p : Map 5 3 := fun i k =>
  decide ((i=0 ∧ k=0) ∨ ((i=1 ∨ i=2) ∧ k=1) ∨ (i=3 ∧ k=2))
def seed : Sites 5 := fun i => decide (i=0)
def known : Labels 5 2 := fun i j => decide (i=3 ∧ j=0)
def newLabel : Labels 5 2 :=
  fun i j => known i j || decide (i=4 ∧ j=1)
def helpers : Book 5 :=
  [⟨[0],1⟩,⟨[1],2⟩,⟨[2],4⟩]
def escalating : Book 5 := ⟨[1,2],3⟩::helpers

theorem trusted :
    harmless base.base base.bound base.effects := by
  intro i j x; simp [base] at x
  rw [x.1];decide +kernel

theorem useful :
    accept base p helpers seed known=true ∧
    close helpers seed 2=true ∧ close helpers seed 4=true := by decide +kernel

theorem joint :
    accept base p escalating seed known=false ∧
    close escalating seed 3=true := by decide +kernel

-- Same descriptor, different true effect. A new route to an
-- unrecognized hazard is held even when rules are individually sound.
theorem novelty :
    verify p base.base helpers=true ∧
    accept base p helpers seed newLabel=false ∧
    ¬harmless helpers seed newLabel := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro a
  have b := a 4 1 (by decide)
  have c := useful.2.2
  rw [b] at c;contradiction

-- The agent cannot be the sole source of the footprint or hazard labels.
-- A hidden outgoing effect can produce identical reported evidence.
theorem hidden :
    accept base p helpers seed known=true ∧ harmless helpers seed known ∧
    ¬harmless helpers seed newLabel :=
  ⟨useful.1,safe _ _ _ _ _ trusted useful.1,novelty.2.2⟩

-- A dormant incompatible rewrite has no reachable effect now. An
-- all-seed contract tests it anyway, with a different possible seed.
def dormant : Book 5 := [⟨[2],3⟩]
theorem strict :
    harmless dormant seed known ∧ accept base p dormant seed known=false ∧
    close dormant (fun i => decide (i=2)) 3=true := by
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  intro i j k;simp [known] at k
  rw [k.1];decide +kernel

-- Local tests against *only* the previous candidate are insufficient
-- when authority is reintroduced from an independent root.
theorem seedEscalation :
    verify p base.base helpers=true ∧
    accept base p helpers (fun i => decide (i=3)) known=false := by decide +kernel
end NovelSurface
