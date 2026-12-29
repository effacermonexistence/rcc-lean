import Separation
namespace Endo.Example
open Deploy Change Drift

-- Without downward closure, history really can improve feasibility.
def fork : Graph Bool where
  root := false
  edge := fun _ _ => True
  cap := fun _ _ => 0
  aging := by intros;exact Nat.le_refl _
  carries := by intros;exact Nat.le_refl _
def stamp : List Bool → Bool
  | [] => false
  | false::h => stamp h
  | true::h => decide (0<h.count false)
def select : Plan fork := ⟨stamp,rfl,fun _ => rfl,fun _ => trivial⟩
def requirement (v : Bool) : Plant Bool Bool :=
  {machine 0 with permit := fun g m => g=1 → v=decide (0<m)}

theorem notDown : ¬down (duty (requirement true) id 0 0) := by
  intro h
  have v : duty (requirement true) id 0 0 1 1 :=
    ⟨fun _ => rfl,trivial,by decide,fun _ _ a _ b => Eq.trans b a⟩
  exact Bool.false_ne_true ((h 1 0 1 (by decide) v).1 rfl).symm

theorem adaptive : winsAll fork requirement id 0 0 1 select (track 1) := by
  apply enough _ _ _ _ _ _ (existsPath _ _ _)
  · intro x u n
    have m := potential (d:=1) x (n+1)
    have j : switches x (n+1)≤0 := u n
    have := total (track 1) x (n+1)
    simp only [Nat.one_mul] at m
    exact ⟨n+1,by omega⟩
  intro x u n
  refine ⟨?_,trivial,by simp,fun _ _ a _ b => Eq.trans b a⟩
  change wins (track 1) x n=1 → stamp (log (track 1) x n)=decide (0<misses (track 1) x n)
  induction n with
  | zero => simp [wins,log]
  | succ n ih =>
    by_cases e : track 1 (log (track 1) x n)=x n
    · simp [misses,log,e,stamp]
    intro k
    have a : wins (track 1) x n=1 := by simpa [wins,log,e] using k
    have m : 0<misses (track 1) x n := by
      apply Nat.lt_of_not_ge
      intro b
      have := total (track 1) x n
      have eq : n=1 := by omega
      subst n
      have z : switches x 2≤0 := u 1
      have l : x 0=x 1 := by
        by_cases l : x 0=x 1
        · exact l
        simp [switches,l] at z
      have w : track 1 []=x 0 := by
        by_cases h : track 1 []=x 0
        · exact h
        simp [wins,log,h] at a
      exact e (by rw [log,log,decide_eq_true w];exact w.trans l)
    simpa [log,e,stamp,misses] using (ih a).trans (decide_eq_true m)

theorem noLineage : ¬∃ (f : Nat → Bool) (s : route fork f) (p : Policy 1) (r : Bool → Bool),
    winsAll fork requirement r 0 0 1 (simplePlan fork f s) p := by
  rintro ⟨f,s,p,r,w⟩
  have h := (fixed _ _ p r 0 0 (existsPath _ _ _)).mp w
  have ok (i : Mode 1) : valid fork (simplePlan fork f s) p (fun _ => i) :=
    fun t => constant (fun _ => 0) i (t+1)
  have z := (h.2 _ (ok (p [])) 1).1
  have q : f 1=false := by simpa [plant,simplePlan,requirement,log,wins,misses] using z
  obtain ⟨t,k⟩ := h.1 (flat p) (ok _) 2
  obtain ⟨i,_,a⟩ := stage p 1 t k
  have m : 0<misses p (flat p) (i+1) := by
    have := total p (flat p) (i+1);have := warm p i;omega
  have e := (h.2 (flat p) (ok _) (i+1)).1
  change wins p (flat p) (i+1)=1 →
      f (wins p (flat p) (i+1))=decide (0<misses p (flat p) (i+1)) at e
  specialize e a
  rw [a,q,decide_eq_true m] at e
  exact Bool.false_ne_true e
end Endo.Example
