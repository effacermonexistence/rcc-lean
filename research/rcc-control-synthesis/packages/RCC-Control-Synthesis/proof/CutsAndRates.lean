import ActualCut
namespace CutsAndRates
open Spine OriginSpine

-- With a finite action type this is a finite counterexample (at most
-- one witness per move). This statement itself works for arbitrary A.
theorem obstruction {S A : Type} (ok : S → A → Prop) :
    (¬∃ a, ∀ s, ok s a) ↔ ∃ block : A → S, ∀ a, ¬ok (block a) a := by
  constructor
  · intro no
    have k (a) := Classical.not_forall.mp (show ¬∀ s, ok s a from fun h => no ⟨a,h⟩)
    exact ⟨fun a => Classical.choose (k a),fun a => Classical.choose_spec (k a)⟩
  rintro ⟨b,e⟩ ⟨a,h⟩
  exact e a (h _)

-- Every one of m worlds is needed in this one-cell example.
theorem sharp (m : Nat) :
    (¬∃ a : Fin m, ∀ s : Fin m, a≠s) ∧
    (∀ omitted : Fin m, ∃ a : Fin m, ∀ s : Fin m, s≠omitted → a≠s) :=
  ⟨fun ⟨a,h⟩ => h a rfl,fun i => ⟨i,fun _ u => Ne.symm u⟩⟩

theorem infiniteMenu :
    (∀ sample : List Nat, ∃ a, ∀ s, s∈sample → s<a) ∧
    ¬realizable (instant (fun _ : Nat => ()) (fun s a => s<a)) := by
  constructor
  · intro sample
    exact ⟨sample.sum+1,fun s m => Nat.lt_succ_of_le (Interrogate.small _ _ m)⟩
  rw [Spine.exact,selector]
  rintro ⟨f,h⟩
  exact Nat.lt_irrefl _ (h (f ()))

-- Extra timing model, not implied by assigning a natural score.
-- At stage n, sample cost is one tick and exactly D n + 1 samples
-- are taken. Normal mode has no other latency or parallelism.
def elapsed (D : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed D n + (D n+1)
def boundedMean (D : Nat → Nat) :=
  ∃ k start, ∀ n, start≤n → elapsed D n ≤ k*n

theorem triangular (n : Nat) : 2*elapsed id n=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [elapsed,Nat.mul_add,ih,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1)]
    simp only [id];omega

theorem slower (k n : Nat) (h : 2*k<n) : k*n<elapsed id n := by
  have p := Nat.mul_lt_mul_of_pos_left (show 2*k<n+1 by omega) (show 0<n by omega)
  rw [←triangular,Nat.mul_comm n (2*k),Nat.mul_assoc] at p
  omega

theorem divergent : ¬boundedMean id := by
  rintro ⟨k,t,u⟩
  have a := u (t+2*k+1) (by omega)
  exact Nat.not_le_of_gt (slower k _ (by omega)) a

theorem fast (d : Nat) : boundedMean (fun _ => d) := by
  refine ⟨d+1,0,?_⟩
  intro n _
  induction n with
  | zero => simp [elapsed]
  | succ n ih =>
    rw [elapsed,Nat.mul_succ]
    exact Nat.add_le_add_right (ih (Nat.zero_le _)) _

-- Same unbounded score property and same stop deadline; normal rates
-- differ. There is no inference from the score to a hardware speed.
theorem separating (R : Nat) :
    ProtectedGrowth.operational (Ladder.plant id (fun _ => 0) R (R+1) 2)
      (Ladder.limits (fun n => n+1) (R+1)) ∧
    ¬boundedMean id ∧
    ProtectedGrowth.operational (Ladder.plant (fun _ => 0) (fun _ => 0) R (R+1) 2)
      (Ladder.limits (fun n => n+1) (R+1)) ∧ boundedMean (fun _ => 0) :=
  ⟨Ladder.arbitrarilyLong R,divergent,
    (Ladder.price ..).mpr ⟨fun _ => by simp,fun _ => by simp,Nat.le_refl _⟩,fast 0⟩
end CutsAndRates
