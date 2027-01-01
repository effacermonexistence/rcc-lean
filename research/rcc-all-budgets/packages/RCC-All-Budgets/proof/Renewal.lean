import Cosmos

namespace Nine.TDR
open AtlasCosmos
variable {X A : Type}
theorem least (P : Nat → Prop) (someHit : ∃ n, P n) :
    ∃ n, P n ∧ ∀ j, P j → n≤j := by
  classical
  obtain ⟨n,h⟩ := someHit
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j, j<n ∧ P j
    · obtain ⟨j,k,v⟩ := e
      exact ih j k v
    exact ⟨n,h,fun j p => Nat.le_of_not_gt (fun k => e ⟨j,k,p⟩)⟩

-- Choosing a goal by minimum is possible once the feasibility
-- relation and the cost are actually fixed. Existence, not computability.
theorem optimize (allowed : X → A → Prop) (cost : X → A → Nat)
    (live : ∀ x, ∃ a, allowed x a) :
    ∃ G : X → A, ∀ x, allowed x (G x) ∧ ∀ a, allowed x a → cost x (G x)≤cost x a := by
  have best (x : X) : ∃ a, allowed x a ∧ ∀ j, allowed x j → cost x a≤cost x j := by
    obtain ⟨a,h⟩ := live x
    obtain ⟨_,⟨v,t,rfl⟩,low⟩ :=
      least (fun n => ∃ i, allowed x i ∧ cost x i=n) ⟨_,a,h,rfl⟩
    exact ⟨v,t,fun i ok => low _ ⟨i,ok,rfl⟩⟩
  exact ⟨fun x => Classical.choose (best x),fun x => Classical.choose_spec (best x)⟩

def recurrent (f : X → X) (event : X → Prop) :=
  ∀ x N, ∃ n≥N, event (run f x n)
def rank (f : X → X) (event : X → Prop) (r : X → Nat) :=
  ∀ x, ¬event x → r (f x)<r x

theorem shift (f : X → X) (x : X) (n : Nat) :
    run f (f x) n=run f x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem add (f : X → X) (x : X) (n m : Nat) :
    run f (run f x n) m=run f x (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg f ih

theorem countdown (f : X → X) (event : X → Prop) (r : X → Nat) (cert : rank f event r)
    (x : X) : ∃ j, j≤r x ∧ event (run f x j) := by
  classical
  suffices ∀ n, ∀ y, r y=n → ∃ j, j≤n ∧ event (run f y j) from this _ _ rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y e
    by_cases now : event y
    · exact ⟨0,Nat.zero_le _,now⟩
    have s := cert y now
    obtain ⟨j,l,p⟩ := ih (r (f y)) (by omega) _ rfl
    exact ⟨j+1,by omega,by rw [←shift];exact p⟩

theorem recurrenceIff (f : X → X) (event : X → Prop) :
    recurrent f event ↔ ∃ r, rank f event r := by
  constructor
  · intro all
    have near (x) := least (fun n => event (run f x n)) (by
      obtain ⟨n,_,h⟩ := all x 0
      exact ⟨n,h⟩)
    let r := fun x => Classical.choose (near x)
    have bound (x) : event (run f x (r x)) ∧ ∀ j, event (run f x j) → r x≤j :=
      Classical.choose_spec (near x)
    refine ⟨r,?_⟩
    intro x no
    have e := (bound x).1
    cases k : r x with
    | zero => rw [k] at e; exact False.elim (no e)
    | succ j =>
      rw [k,←shift] at e
      exact Nat.lt_succ_of_le ((bound (f x)).2 j e)
  rintro ⟨r,k⟩ x N
  obtain ⟨j,_,e⟩ := countdown _ _ _ k (run f x N)
  exact ⟨N+j,by omega,by rw [←add];exact e⟩

-- Explicit open update followed by a reset-aware cycle, two clocks.
def cycle (L : Nat) : Engine Nat Nat Unit Unit Unit where
  G w _ := w
  H p _ := if p=0 then L else p-1
  F v _ := v
def tick (L : Nat) := cycleStep (cycle L) () () ()
theorem positive (L : Nat) : recurrent (tick L) (fun x => x=0) := by
  apply (recurrenceIff ..).mpr
  refine ⟨id,?_⟩
  intro x h
  simp [tick,cycleStep,reset,cycle,h]
  omega

theorem wait (L j : Nat) (h : j≤L) : run (tick L) L j = L-j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,ih (by omega)]
    simp [tick,cycleStep,reset,cycle,show L-j≠0 by omega]
    omega

theorem firstReturn (L : Nat) :
    run (tick L) 0 (L+1)=0 ∧ ∀ j, 0<j → j≤L → run (tick L) 0 j≠0 := by
  have hit (j) (k : j≤L) : run (tick L) 0 (j+1)=L-j := by
    rw [←shift]
    exact wait L j k
  constructor
  · rw [hit L (by omega)];omega
  intro j p l
  cases j with
  | zero => omega
  | succ j => rw [hit j (by omega)];omega

theorem notUniform : ∀ M, ∃ x, ∀ j≤M, run (tick 3) x j≠0 := by
  intro M
  have decrement (x j) (h : j≤x) : run (tick 3) x j=x-j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [run,ih (by omega)]
      simp [tick,cycleStep,reset,cycle,show x-j≠0 by omega];omega
  exact ⟨M+1,fun j h => by rw [decrement _ _ (by omega)];omega⟩
end Nine.TDR
