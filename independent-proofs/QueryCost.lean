import RCCRounds
/- A proposed change must pass every independent check. A point inspection
reports the predicate at one index. Even adaptive schedules are constrained
on the all-pass transcript. -/
namespace RCC14.Query
variable {m : Nat}
inductive Plan (m : Nat) where
  | stop (accept : Bool)
  | inspect (i : Fin m) (bad good : Plan m)

def run (v : Fin m → Bool) : Plan m → Bool
  | .stop b => b
  | .inspect i b g => if v i then run v g else run v b

def trace : Plan m → List (Fin m)
  | .stop _ => []
  | .inspect i _ g => i :: trace g

def valid (v : Fin m → Bool) := ∀ i, v i = true

theorem unread (v : Fin m → Bool) (p : Plan m) (h : ∀ i ∈ trace p, v i = true) :
    run v p = run (fun _ => true) p := by
  induction p with
  | stop => rfl
  | inspect i b g _ ih =>
    simp [run,h i (by simp [trace]),ih (fun j e => h j (by simp [trace,e]))]

theorem necessary (p : Plan m) (ok : ∀ v, run v p = true ↔ valid v) :
    m ≤ (trace p).length := by
  have occurs (i : Fin m) : i ∈ trace p := by
    apply Classical.byContradiction
    intro no
    let v := fun j : Fin m => decide (j ≠ i)
    have e := unread v p (by
      intro j hj
      have ne : j ≠ i := fun eq => no (eq ▸ hj)
      simp [v,ne])
    have a := (ok v).mp (e.trans ((ok _).mpr (fun _ => rfl)))
    have := a i
    simp [v] at this
  have witness (i) : ∃ j : Fin (trace p).length, (trace p).get j = i :=
    List.mem_iff_get.mp (occurs i)
  apply RCC.Battery.injectionSize _ _ (fun i => Classical.choose (witness i))
  intro i j eq
  exact (Classical.choose_spec (witness i)).symm.trans
    ((congrArg (trace p).get eq).trans (Classical.choose_spec (witness j)))

def scan : List (Fin m) → Plan m
  | [] => .stop true
  | i::is => .inspect i (.stop false) (scan is)

theorem enough (l : List (Fin m)) (v : Fin m → Bool) :
    trace (scan l) = l ∧ (run v (scan l) = true ↔ ∀ i ∈ l, v i = true) := by
  induction l with
  | nil => simp [scan,trace,run]
  | cons i l ih =>
    cases e : v i <;> simp [scan,trace,run,ih.1,e,ih.2]

theorem optimal (m : Nat) :
    ∃ p : Plan m, (trace p).length = m ∧ ∀ v, run v p = true ↔ valid v := by
  refine ⟨scan (List.finRange m),?_,?_⟩
  · rw [(enough _ (fun _ => true)).1];simp
  · intro v
    rw [(enough _ v).2]
    exact ⟨fun h i => h i (List.mem_iff_get.mpr ⟨⟨i.val,by simp⟩,by simp⟩),fun h i _ => h i⟩
end RCC14.Query

#print axioms RCC14.Query.unread
#print axioms RCC14.Query.necessary
#print axioms RCC14.Query.enough
#print axioms RCC14.Query.optimal
