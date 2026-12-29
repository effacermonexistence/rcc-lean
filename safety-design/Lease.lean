import Projection
namespace Lease
structure Load where
  ttl : Nat
  work : Nat
def budget (r : Nat) (s : Load) := s.ttl * (r+1) + s.work
def step (r : Nat) (s t : Load) :=
  if s.ttl = 0 then t.ttl = 0 ∧ t.work ≤ s.work - 1
  else t.ttl < s.ttl ∧ t.work ≤ s.work + r

theorem decreases {r : Nat} {s t : Load} (e : step r s t) :
    budget r t ≤ budget r s - 1 := by
  unfold step at e
  unfold budget
  split at e
  · rename_i h
    rw [h,e.1,Nat.zero_mul]
    omega
  · have m := Nat.mul_le_mul_right (r+1) (show t.ttl+1 ≤ s.ttl from e.1)
    rw [Nat.succ_mul] at m
    omega

def slow (r : Nat) (s : Load) : Load :=
  if s.ttl = 0 then ⟨0,s.work-1⟩ else ⟨s.ttl-1,s.work+r⟩
theorem legal (r : Nat) (s : Load) : step r s (slow r s) := by
  unfold step slow
  split <;> simp <;> omega
theorem tight (r : Nat) (s : Load) : budget r (slow r s) = budget r s - 1 := by
  cases s with
  | mk l w =>
    cases l <;> simp [slow,budget,Nat.succ_mul] <;> omega
def trace (r : Nat) (s : Load) : Nat → Load
| 0 => s
| n+1 => slow r (trace r s n)
theorem worst (r : Nat) (s : Load) (n : Nat) :
    budget r (trace r s n) = budget r s - n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trace,tight,ih]; omega
theorem bound {r : Nat} (f : Nat → Load) (e : ∀ i, step r (f i) (f (i+1))) (n : Nat) :
    budget r (f n) ≤ budget r (f 0) - n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have := decreases (e n); omega
theorem exactDeadline (r D : Nat) (s : Load) :
    (∀ f : Nat → Load, f 0 = s → (∀ i, step r (f i) (f (i+1))) →
      ∀ n, D ≤ n → budget r (f n) = 0) ↔ budget r s ≤ D := by
  constructor
  · intro h
    have a := h (trace r s) rfl (fun i => legal r (trace r s i)) D (Nat.le_refl D)
    rw [worst] at a
    omega
  · intro h f a e n hn
    have b := bound f e n
    rw [a] at b
    omega

-- Visible coordinates can remain fixed for two different physical traces.
structure World where
  key : Bool
  ack : Bool
  active : Bool
def visible (s : World) := (s.key,s.ack)
theorem hiddenCopy :
    ∃ f g : Nat → World, (∀ i, visible (f i) = visible (g i)) ∧
      (∀ i, (g i).key = true ∧ (g i).ack = true) ∧
      (∀ i, (f i).active = false) ∧ (∀ i, (g i).active = true) :=
  ⟨fun _ => ⟨true,true,false⟩,fun _ => ⟨true,true,true⟩,
    fun _ => rfl,fun _ => ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl⟩
theorem renewal (r : Nat) :
    ∃ f : Nat → Load, (∀ i, step r (f i) (f (i+1)) ∨ (f (i+1)).ttl = 1) ∧
      ∀ i, 0 < budget r (f i) :=
  ⟨fun _ => ⟨1,0⟩,fun _ => Or.inr rfl,fun _ => by simp [budget]⟩
-- A single sound cap is sufficient when actual permission requires BOTH gates.
theorem dual (a b live : Nat → Prop) (D : Nat)
    (both : ∀ i, live i → a i ∧ b i)
    (sound : (∀ i, D ≤ i → ¬a i) ∨ (∀ i, D ≤ i → ¬b i)) :
    ∀ i, D ≤ i → ¬live i := by
  intro i h l
  exact sound.elim (fun x => x i h (both i l).1) (fun x => x i h (both i l).2)
end Lease
