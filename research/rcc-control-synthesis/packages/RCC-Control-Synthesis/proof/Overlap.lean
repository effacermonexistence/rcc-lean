import Perpetual
namespace Overlap
open Terminal Slot
variable {I : Type} [DecidableEq I]

def resource (s : State I) (i : I) := debt (s.atId i) ∨ capable s i
def possible (s : State I) (i : I) :=
  ∃ w, legal s w ∧ Cmd.emit i∈w

theorem backwards (s : State I) (c : Cmd I) (ok : valid s c) (i : I) :
    resource (step s c) i → resource s i := by
  cases c with
  | quiet | status => exact id
  | veto =>
    intro p
    exact Or.inl (p.resolve_right (fun h => Bool.noConfusion h.1))
  | tick =>
    cases e : s.atId i <;> simp [resource,step,capable,e,down,debt]
  | emit j =>
    by_cases p : i=j
    · simp [step,resource,write,capable,p,debt]
    simp [step,resource,write,capable,p]
  | reserve j _ =>
    by_cases p : i=j
    · subst i;exact fun _ => Or.inr ok
    simp [step,resource,write,capable,p]

theorem reach (s : State I) (i : I) : possible s i ↔ resource s i := by
  constructor
  · rintro ⟨w,h,e⟩
    induction w generalizing s with
    | nil => contradiction
    | cons c w ih =>
      rcases List.mem_cons.mp e with p|u
      · subst c;exact Or.inl h.1
      exact backwards _ _ h.1 _ (ih _ h.2 u)
  rintro (a|b)
  · exact ⟨[.emit i],⟨a,trivial⟩,by simp⟩
  exact ⟨[.reserve i 0,.emit i],⟨b,by simp [legal,valid,step,write,debt]⟩,by simp⟩

theorem once (s : State I) (i : I) (u v : List (Cmd I))
    (ok : legal s (u ++ .emit i :: v)) : Cmd.emit i∉v := by
  induction u generalizing s with
  | nil =>
    intro e
    have a := (reach _ i).mp (show possible (step s (.emit i)) i from ⟨v,ok.2,e⟩)
    simp [resource,step,write,capable,debt] at a
  | cons j rest ih => exact ih _ ok.2

-- If BOTH writers can operate independently in the same namespace,
-- identify the exact additional obligation for cross-writer uniqueness.
def conflictFree (a b : State I) :=
  ∀ i u v, legal a u → legal b v → Cmd.emit i∈u → Cmd.emit i∉v

theorem exact (a b : State I) :
    conflictFree a b ↔ ∀ i, resource a i → ¬resource b i := by
  constructor
  · intro ok i p q
    obtain ⟨u,h,x⟩ := (reach ..).mpr p
    obtain ⟨v,k,y⟩ := (reach ..).mpr q
    exact ok i u v h k x y
  intro dis i u v h k x y
  exact dis i ((reach ..).mp ⟨u,h,x⟩) ((reach ..).mp ⟨v,k,y⟩)

-- A handoff correct for one writer cannot simply be run as two
-- independent writers. Every successor right is also an old right.
theorem noLiveOverlap (pool : List I) (full : ∀ i, i∈pool)
    (s t : State I) (safe : refines s t) :
    conflictFree s t ↔ ∀ i, ¬resource t i := by
  have h := Futures.necessary pool full safe
  rw [exact]
  constructor
  · intro u i later
    have former : resource s i :=
      later.imp (dueIff (h.2.2 i)).mpr (h.2.1 i)
    exact u i former later
  exact fun h i _ => h i

theorem copied :
    let s : State Unit := ⟨true,fun _ => due 0⟩
    refines s s ∧ ¬conflictFree s s := by
  intro s
  exact ⟨Terminal.refl _,fun h => (exact ..).mp h () (Or.inl trivial) (Or.inl trivial)⟩
end Overlap
