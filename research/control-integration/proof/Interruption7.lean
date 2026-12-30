import FiniteTest7
import Coalitions
import Example

namespace Interruption7
open Dynamic
variable {S D : Type}

-- Progress certificate: a strict natural rank descent on every non-gain edge.
-- The converse requires a uniform finite waiting bound or a finite graph.
theorem again (s : Nat → S) (gain : Nat → Prop) (r : S → Nat)
    (l : ∀ i,¬gain i → r (s (i+1))<r (s i)) (start : Nat) :
    ∃ i,start≤i ∧ i≤start+r (s start) ∧ gain i := by
  classical
  apply Classical.byContradiction
  intro h
  have desc (n) (a : n ≤ r (s start)+1) : r (s (start+n))+n ≤ r (s start) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have p := ih (by omega)
      have q := l (start+n) (fun w => h ⟨start+n,by omega,by omega,w⟩)
      change r (s (start+n+1))+(n+1) ≤ r (s start);omega
  have := desc (r (s start)+1) (Nat.le_refl _)
  omega

-- Positive damage on each repeated intervention cannot be reset by relabeling rounds.
theorem noFreeReset (harm : Nat → Nat) (start H : Nat)
    (pay : ∀ i,harm i + 1 ≤ harm (i+1)) : H < harm (start+(H+1)) := by
  have k (n) : n ≤ harm (start+n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [←Nat.add_assoc]
      exact Nat.le_trans (Nat.succ_le_succ ih) (pay (start+n))
  exact k (H+1)

def walk : Game Bool Unit := ⟨fun _ _ => True,fun x _ y => y=(!x)⟩
theorem reachesNotLocked :
    Limits.Recover walk (fun s => s=true) 1 false ∧
    (∀ d,walk.step true d false) := by
  exact ⟨.inr ⟨(),trivial,⟨true,rfl⟩,fun _ e => e⟩,fun _ => rfl⟩

def stuck : Game Unit Unit := ⟨fun _ _ => True,fun _ _ _ => True⟩
theorem activeNoRecovery :
    Win stuck () ∧ ∀ n,¬ Limits.Recover stuck (fun _ => False) n () := by
  refine ⟨⟨fun _ => True,trivial,fun _ _ => ⟨(),trivial,⟨(),trivial⟩,fun _ _ => trivial⟩⟩,?_⟩
  intro n
  induction n with
  | zero => exact id
  | succ _ ih =>
    rintro (h|⟨_,_,_,f⟩)
    · exact h
    exact ih (f () trivial)
theorem noRank : ¬∃ r : Unit → Nat,∀ s d t,stuck.step s d t → r t<r s :=
  fun ⟨_,e⟩ => Nat.lt_irrefl _ (e () () () trivial)

-- Survival at every finite horizon implies viability under Basis.
-- This does not give a finite bound on recovery under an unbounded adversarial delay.
def graph : Game (Option Nat) Unit where
  ok _ _ := True
  step x _ y := match x with
    | none => ∃ n,y=some n
    | some n => y=some (n-1)
def finished (x : Option Nat) := x=some 0

theorem linearWait (n k : Nat) : Limits.Recover graph finished k (some n) ↔ n≤k := by
  induction k generalizing n with
  | zero => simp [Limits.Recover,finished]
  | succ k ih =>
    rw [Limits.Recover]
    constructor
    · rintro (h|⟨_,_,_,z⟩)
      · simp [finished] at h;omega
      have a := (ih (n-1)).mp (z _ rfl);omega
    intro h
    exact .inr ⟨(),trivial,⟨_,rfl⟩,fun y (e : y=some (n-1)) =>
      e.symm ▸ (ih _).mpr (by omega)⟩

theorem noUniform :
    (∀ k,¬Limits.Recover graph finished k none) ∧
    (∀ t,graph.step none () t → ∃ k,Limits.Recover graph finished k t) := by
  constructor
  · intro k;cases k with
    | zero => simp [Limits.Recover,finished]
    | succ k =>
      rintro (h|⟨_,_,_,q⟩)
      · cases h
      exact Nat.not_succ_le_self k ((linearWait (k+1) k).mp (q _ ⟨k+1,rfl⟩))
  rintro _ ⟨n,rfl⟩; exact ⟨n,(linearWait _ _).mpr (Nat.le_refl _)⟩

-- No requirement or budget is imported here: the range condition on a
-- fixed decision predicate is enough for a local crossing rule.
theorem crossingWeak (g : Nat → Game S D) (s : S) (r : Nat)
    (p : ∀ k,r<k → Win (g k) s → Win (g (r+1)) s) :
    Boundary g s r ↔ Win (g r) s ∧ ¬Win (g (r+1)) s := by
  constructor
  · exact fun h => ⟨h.1,fun w => Nat.not_succ_le_self r (h.2 _ w)⟩
  exact fun h => ⟨h.1,fun k w => Nat.le_of_not_gt (fun e => h.2 (p k e w))⟩
end Interruption7
