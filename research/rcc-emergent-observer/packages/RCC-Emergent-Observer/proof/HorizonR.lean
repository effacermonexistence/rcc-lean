import RCCBoundary
namespace Nine.RCC
variable {X V : Type}
def harmless (p : Nat → X → V) (g : Nat → X → Bool) (x y : X) (n : Nat) :=
  p n x=p n y → g n x=g n y
def learns (p : Nat → X → V) (g : Nat → X → Bool) :=
  ∃ f : Nat → V → Bool, ∀ x, ∃ N, ∀ n≥N, f n (p n x)=g n x
def shield (p : Nat → X → V) (g : Nat → X → Bool) (cut : X → Nat) :=
  ∀ x y n, cut x≤n → cut y≤n → harmless p g x y n

-- One observer, different finite grace periods. Neither the world
-- nor its cutoff is supplied as an input to the observer.
theorem cutoffIff (p : Nat → X → V) (g : Nat → X → Bool) :
    learns p g ↔ ∃ cut, shield p g cut := by
  classical
  constructor
  · rintro ⟨f,h⟩
    refine ⟨fun x => Classical.choose (h x),?_⟩
    intro x y n a b e
    exact (Classical.choose_spec (h x) n a).symm.trans
      ((congrArg (f n) e).trans (Classical.choose_spec (h y) n b))
  rintro ⟨cut,s⟩
  let f := fun n v => decide (∃ x, cut x≤n ∧ p n x=v ∧ g n x=true)
  refine ⟨f,fun x => ⟨cut x,?_⟩⟩
  intro n u
  unfold f
  cases e : g n x with
  | true => exact decide_eq_true ⟨x,u,rfl,e⟩
  | false =>
    simp only [decide_eq_false_iff_not]
    rintro ⟨y,b,h,t⟩
    exact Bool.false_ne_true (e.symm.trans ((s x y n u b h.symm).trans t))

theorem recurringIff (p : Nat → X → V) (g : Nat → X → Bool) :
    (∀ f : Nat → V → Bool, ∃ x, ∀ N, ∃ n≥N, f n (p n x)≠g n x) ↔
    ¬∃ cut, shield p g cut := by
  classical
  rw [←cutoffIff]
  unfold learns
  constructor
  · rintro k ⟨f,h⟩
    obtain ⟨x,t⟩ := k f
    obtain ⟨N,e⟩ := h x
    obtain ⟨n,l,d⟩ := t N
    exact d (e n l)
  intro no f
  apply Classical.byContradiction
  intro miss
  apply no
  refine ⟨f,fun x => ?_⟩
  apply Classical.byContradiction
  intro never
  apply miss
  refine ⟨x,fun N => ?_⟩
  apply Classical.byContradiction
  exact fun a => never ⟨N,fun n l => Classical.byContradiction (fun d => a ⟨n,l,d⟩)⟩

theorem finiteMax (v : Nat → Nat) (k : Nat) : ∃ M, ∀ i≤k, v i≤M := by
  induction k with
  | zero => exact ⟨v 0,by intro i h;rw [show i=0 by omega];exact Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨max m (v (k+1)),?_⟩
    intro i a
    by_cases e : i=k+1
    · rw [e];exact Nat.le_max_right _ _
    exact Nat.le_trans (h i (by omega)) (Nat.le_max_left ..)

theorem countable (p : Nat → Nat → V) (g : Nat → Nat → Bool) :
    learns p g ↔ ∀ x y, ∃ N, ∀ n≥N, harmless p g x y n := by
  classical
  rw [cutoffIff]
  constructor
  · rintro ⟨c,h⟩ x y
    exact ⟨max (c x) (c y),fun n t => h x y n (by omega) (by omega)⟩
  intro h
  let v := fun x y => Classical.choose (h x y)
  let m := fun x => finiteMax (v x) x
  let c := fun x => Classical.choose (m x)
  have ok (x y) (e : y≤x) (n) (u : c x≤n) : harmless p g x y n :=
    Classical.choose_spec (h x y) n (Nat.le_trans (Classical.choose_spec (m x) y e) u)
  refine ⟨c,?_⟩
  intro x y n a b
  rcases Nat.le_total y x with e|e
  · exact ok x y e n a
  exact fun eq => (ok y x e n b eq.symm).symm

-- All bit streams, prediction from the strict past. Each fixed pair
-- separates after its first difference. No deterministic learner wins.
abbrev Bits := Nat → Bool
def past (n : Nat) (x : Bits) : Bits := fun j => if j<n then x j else false
def goal (n : Nat) (x : Bits) := x n

theorem pairwise (x y : Bits) : ∃ N, ∀ n≥N, harmless past goal x y n := by
  classical
  by_cases e : ∃ i, x i ≠ y i
  · obtain ⟨i,k⟩ := e
    refine ⟨i+1,?_⟩
    intro n l same
    have s := congrFun same i
    simp [past,show i<n by omega] at s
    exact False.elim (k s)
  exact ⟨0,fun n _ _ => Classical.byContradiction (fun a => e ⟨n,a⟩)⟩

def stage (f : Nat → Bits → Bool) : Nat → Bits
  | 0 => fun _ => false
  | n+1 => fun j => if j=n then !(f n (stage f n)) else stage f n j
def blind (f : Nat → Bits → Bool) : Bits := fun n => !(f n (stage f n))

theorem actual (f : Nat → Bits → Bool) (n : Nat) : past n (blind f)=stage f n := by
  funext j
  induction n with
  | zero => simp [past,stage]
  | succ n ih =>
    unfold past at ih ⊢
    rw [stage]
    by_cases e : j=n
    · subst j;simp [blind]
    by_cases l : j<n
    · simpa [l,e,show j<n+1 by omega] using ih
    simpa [l,e,show ¬j<n+1 by omega] using ih

theorem everyTick (f : Nat → Bits → Bool) :
    ∃ x, ∀ n, f n (past n x) ≠ goal n x := by
  refine ⟨blind f,fun n => ?_⟩
  rw [actual]
  change f n _ ≠ !(f n _)
  cases a : f n (stage f n) <;> decide

theorem splitBoundary :
    (∀ x y, ∃ N, ∀ n≥N, harmless past goal x y n) ∧
    ¬learns past goal ∧ (∃ f : Nat → Bits → Bool, ∃ x, ∀ n, f n (past n x)=goal n x) := by
  refine ⟨pairwise,?_,fun _ _ => false,fun _ => false,fun _ => rfl⟩
  rintro ⟨f,h⟩
  obtain ⟨x,k⟩ := everyTick f
  obtain ⟨n,l⟩ := h x
  exact k n (l n (Nat.le_refl _))
end Nine.RCC
