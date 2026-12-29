/- Binary evidence channel. At depth t, each distinct evidence prefix has
two possible extensions. Even a sender knowing the future must reserve disjoint
prefixes for different required decisions at the same deadline. -/
namespace RCC14.Deadline

def population (fan : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => population fan n * fan n

def cost (fan : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 1
  | h+1 => (fan t * cost fan (t+1) h + 1) / 2

def Fits (fan : Nat → Nat) (t : Nat) : Nat → Nat → Prop
  | 0, u => 1 ≤ u
  | h+1, u => ∃ v, fan t * v ≤ 2*u ∧ Fits fan (t+1) h v

theorem exactBudget (fan : Nat → Nat) (t h u : Nat) :
    Fits fan t h u ↔ cost fan t h ≤ u := by
  induction h generalizing t u with
  | zero => exact Iff.rfl
  | succ h ih =>
    rw [Fits,cost]
    constructor
    · rintro ⟨v,a,b⟩
      have c := Nat.mul_le_mul_left (fan t) ((ih _ _).mp b)
      omega
    · intro e
      exact ⟨_,by omega,(ih _ _).mpr (Nat.le_refl _)⟩

def width : Nat → Nat
  | 0 => 1
  | t+1 => if 3 * width t ≤ 2^(t+1) then 3 * width t else width t

def oddFan (t : Nat) := if 3 * width t ≤ 2^(t+1) then 3 else 1

theorem actual (t : Nat) : population oddFan t = width t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [population,ih,width,oddFan]
    split <;> omega

theorem band (t : Nat) : width t ≤ 2^t ∧ 2^t ≤ 3 * width t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [width,Nat.pow_succ]
    split <;> omega

private theorem strip (n x : Nat) (e : 2^n ∣ 3*x) : 2^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y,eq⟩ := e
    rw [Nat.pow_succ, Nat.mul_right_comm] at eq
    have x2 : x = (x/2)*2 := by omega
    have key : 2^n ∣ 3*(x/2) := ⟨y,by omega⟩
    obtain ⟨z,hz⟩ := ih (x/2) key
    exact ⟨z,by rw [Nat.pow_succ,Nat.mul_right_comm,←hz,←x2]⟩

theorem noWaste (u : Nat → Nat) (t l : Nat)
    (full : ∀ j, j < l → 2*u (t+j) = oddFan (t+j)*u (t+j+1)) :
    2^l ∣ u (t+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    obtain ⟨z,hz⟩ := ih fun j hj => full j (by omega)
    have eq := full l (by omega)
    rw [hz,←Nat.mul_assoc,Nat.mul_comm 2,←Nat.pow_succ] at eq
    change 2^(l+1) ∣ u (t+l+1)
    unfold oddFan at eq
    split at eq
    · exact strip _ _ ⟨z,eq.symm⟩
    · rw [Nat.one_mul] at eq; exact ⟨z,eq.symm⟩

def budget (h : Nat) (t : Nat) := cost oddFan t (h-t)
def gaps (h : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => gaps h t + if 2*budget h t = oddFan t * budget h (t+1) then 0 else 1

theorem positive (h t : Nat) : 0 < budget h t := by
  unfold budget
  generalize h-t = l
  induction l generalizing t with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have p := ih (t+1)
    rw [cost,oddFan]
    split <;> omega

theorem potential (h t : Nat) (le : t ≤ h) :
    6 * (width t * budget h t) + 2^t * gaps h t ≤
    2^t * (6 * budget h 0) := by
  induction t with
  | zero => simp [gaps,width]
  | succ t ih =>
    have prev := ih (by omega)
    have e : budget h t = (oddFan t * budget h (t+1) + 1)/2 := by
      unfold budget
      conv => lhs; rw [show h-t = h-(t+1)+1 by omega, cost]
    have a := (band t).2
    have w : width (t+1) = width t * oddFan t := by
      rw [←actual, population,actual]
    rw [gaps,Nat.pow_succ,w,Nat.mul_assoc (width t),Nat.mul_add,
        Nat.mul_right_comm (2^t) 2,Nat.mul_right_comm (2^t) 2,Nat.mul_right_comm (2^t) 2]
    split
    · rename_i he
      rw [←he,Nat.mul_left_comm (width t)]
      omega
    · rename_i ne
      have d : 2*budget h t = oddFan t * budget h (t+1) + 1 := by omega
      have mult := congrArg (fun x => width t * x) d
      dsimp at mult
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (width t) 2] at mult
      omega

theorem bounded (h t : Nat) (le : t ≤ h) :
    budget h t ≤ 3 * budget h 0 ∧ gaps h t ≤ 6 * budget h 0 := by
  have p := potential h t le
  have e := Nat.mul_le_mul_right (budget h t) (band t).2
  rw [Nat.mul_assoc 3] at e
  have pos : 0 < 2^t := Nat.pow_pos (by decide)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm (2^t) 3]
    rw [Nat.mul_left_comm (2^t) 6] at p
    omega
  · exact Nat.le_of_mul_le_mul_left (by omega) pos

private theorem mono (h i j : Nat) (le : i ≤ j) : gaps h i ≤ gaps h j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases b : i = j+1
    · exact Nat.le_of_eq (congrArg _ b)
    · rw [gaps]; have := ih (by omega); omega

theorem block (h t l : Nat) (le : t+l ≤ h) (big : 3 * budget h 0 < 2^l) :
    gaps h t < gaps h (t+l) := by
  apply Classical.byContradiction
  intro bad
  have div := noWaste (budget h) t l (by
    intro j hj
    have a := mono h t (t+j) (by omega)
    have b := mono h (t+j+1) (t+l) (by omega)
    rw [gaps] at b
    split at b
    · assumption
    · omega)
  have a := Nat.le_of_dvd (positive h _) div
  have b := (bounded h (t+l) le).1
  omega

/-- H ≤ (6K+1)L-1 for any K-message scheme when 2^L > 3K.
Even arbitrary advance knowledge on the encoder side does not remove the gap. -/
theorem obstruction (h K L : Nat) (big : 3*K < 2^L) (ok : Fits oddFan 0 h K) :
    h < (6*K+1)*L := by
  have k : budget h 0 ≤ K := (exactBudget _ _ _ _).mp ok
  have many (m : Nat) (le : m*L ≤ h) : m ≤ gaps h (m*L) := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [Nat.succ_mul] at *
      have a := block h (m*L) L le (by omega)
      have b := ih (by omega)
      omega
  apply Classical.byContradiction
  intro neg
  have le : (6*K+1)*L ≤ h := by omega
  have a := many _ le
  have b := (bounded h _ le).2
  omega

theorem anyFixedAdviceFails (K : Nat) :
    ∃ h, (∀ t, population oddFan t ≤ 2^t) ∧ ¬ Fits oddFan 0 h K :=
  ⟨(6*K+1)*(3*K),fun t => by rw [actual];exact (band t).1,
    fun ok => Nat.lt_irrefl _ (obstruction _ _ _ Nat.lt_two_pow_self ok)⟩
end RCC14.Deadline

#print axioms RCC14.Deadline.exactBudget
#print axioms RCC14.Deadline.actual
#print axioms RCC14.Deadline.band
#print axioms RCC14.Deadline.noWaste
#print axioms RCC14.Deadline.positive
#print axioms RCC14.Deadline.potential
#print axioms RCC14.Deadline.bounded
#print axioms RCC14.Deadline.block
#print axioms RCC14.Deadline.obstruction
#print axioms RCC14.Deadline.anyFixedAdviceFails
