import CrossRead
namespace Window.Cross
variable {n : Nat}
abbrev Bits (n : Nat) := Fin n → Bool
theorem present (i : Fin n) : i ∈ List.finRange n := by
  have a := List.getElem_mem (show i.val < (List.finRange n).length by simp)
  simpa using a
def code (x : Bits n) := (List.finRange n).filter x
theorem has (x : Bits n) (i : Fin n) : i ∈ code x ↔ x i=true := by
  simp [code,present]

def suffix (i : Fin n) := (List.finRange n).filter (fun j => decide (j≠i))
theorem decode (p : 0<n) (x : Bits n) (i : Fin n) :
    joined p (code x ++ suffix i) ↔ x i=true := by
  rw [complete]
  constructor
  · intro h
    simpa [suffix,has] using h i
  intro h j
  by_cases a : j=i
  · subst j;exact List.mem_append.mpr (.inl ((has _ _).mpr h))
  exact List.mem_append.mpr (.inr (by simp [suffix,a,present]))

structure Monitor (n : Nat) (S : Type) where
  start : S
  step : S → Fin n → S
  accepts : S → Prop

def exactOn {S : Type} (p : 0<n) (M : Monitor n S) :=
  ∀ L,M.accepts (L.foldl M.step M.start) ↔ joined p L

theorem lower {S : Type} (p : 0<n) (M : Monitor n S) (a : exactOn p M) :
    ∃ f : Bits n → S,∀ x y,f x=f y → x=y := by
  refine ⟨fun x => (code x).foldl M.step M.start,?_⟩
  intro x y e
  funext i
  have h : x i=true ↔ y i=true := by
    rw [← decode p x i,← decode p y i,← a,← a,List.foldl_append,List.foldl_append]
    change (code x).foldl M.step M.start=(code y).foldl M.step M.start at e
    rw [e]
  cases a : x i <;> cases b : y i <;> simp_all

def setBit (x : Bits n) (i j : Fin n) := if i=j then true else x j
def monitor (n) : Monitor n (Bits n) :=
  ⟨fun _ => false,setBit,fun x => ∀ i,x i=true⟩

theorem invariant (L : List (Fin n)) (x : Bits n) (i) :
    L.foldl setBit x i=true ↔ i∈L ∨ x i=true := by
  induction L generalizing x with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons,ih]
    by_cases b : i=j
    · subst i;simp [setBit]
    simp [setBit,b,Ne.symm b]

theorem upper (p : 0<n) : exactOn p (monitor n) := by
  intro L
  rw [complete]
  simp [monitor,invariant,allSeen]
end Window.Cross
