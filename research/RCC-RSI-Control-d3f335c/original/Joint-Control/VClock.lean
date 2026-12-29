import VPulse
namespace RCC18.Time
open RCC16 (Stream Mono)
open RCC14.Deadline (width oddFan band)
open RCC18.Raw

/- d 0 = 0 excludes preamble. d n counts whole, receiver-available bits. -/
def inc (d : Stream) (t : Nat) := d (t+1)-d t
def surplus (d : Stream) (n : Nat) := d n-n
def regular (d : Stream) := ∀ i, d i+1≤d (i+1)
def smooth (g : Stream) (n : Nat) := n+g n

theorem regularIff (d : Stream) (z : d 0=0) :
    regular d ↔ ∃ g : Stream, Mono g ∧ g 0=0 ∧ d = smooth g := by
  constructor
  · intro r
    have le (i : Nat) : i≤d i := by
      induction i with
      | zero => omega
      | succ j ih => have := r j;omega
    refine ⟨surplus d,?_,by simp [surplus,z],funext (fun i => ?_)⟩
    · intro i j h
      induction j with
      | zero => rw [show i=0 by omega];omega
      | succ n ih =>
        by_cases e : i=n+1
        · rw [e];omega
        have p := ih (by omega)
        have := r n
        unfold surplus at *
        omega
    · simp [smooth,surplus,Nat.add_sub_of_le (le i)]
  · rintro ⟨g,m,_,rfl⟩ i
    have := m i (i+1) (by omega)
    unfold smooth;omega

theorem compare (g : Stream) (mo : Mono g) (t h : Nat) :
    need (inc (smooth g)) t h = RCC16.need g t h := by
  induction h generalizing t with
  | zero => rfl
  | succ n ih =>
    have r : radix (inc (smooth g)) t = RCC16.radix g t := by
      have := mo t (t+1) (by omega)
      unfold radix inc smooth RCC16.radix
      rw [show t+1+g (t+1)-(t+g t)=1+(g (t+1)-g t) by omega,Nat.pow_add,Nat.pow_one]
    rw [need,RCC16.need,r,ih]

theorem transfer {W X : Type} (v : W → X) (a : W → RCC17.Path)
    (rich : RCC17.Full a) (g : Stream) (mo : Mono g) (m k : Nat) :
    Delivery v a (inc (smooth g)) m k (fun _ => True) ↔
    RCC17.Delivery v a g m k (fun _ => True) := by
  rw [infiniteLaw _ _ _ _ _ rich,RCC17.infiniteLaw _ _ _ _ _ rich]
  simp only [messages,RCC16.messages,compare g mo]

theorem demand {W X : Type} (v : W → X) (a : W → RCC17.Path)
    (rich : RCC17.Full a) (g : Stream) (mo : Mono g) (m k h : Nat) :
    Delivery v a (inc (smooth g)) m k (fun n => n≤h) ↔
    RCC17.Hint v (RCC17.takePath a h) m ∧ RCC16.messages g h ≤ k := by
  rw [finiteLaw _ _ _ _ _ _ rich]
  simp only [messages,RCC16.messages,compare g mo]

theorem prefixDominance (d e : Stream) (dm : Mono d) (em : Mono e)
    (dz : d 0=0) (ez : e 0=0) (h : Nat) (le : ∀ i, i ≤ h → d i ≤ e i) (k : Nat) :
    2^(e h-d h)*capacity (inc d) k h ≤ capacity (inc e) k h := by
  induction h with
  | zero => simp [dz,ez,capacity]
  | succ n ih =>
    have u := le n (by omega)
    have v := le (n+1) (by omega)
    have a := dm n (n+1) (by omega)
    have f := em n (n+1) (by omega)
    have p := Nat.mul_le_mul_left (radix (inc e) n) (ih (fun i l => le i (by omega)))
    have r : radix (inc e) n * 2^(e n-d n) =
        2^(e (n+1)-d (n+1)) * radix (inc d) n := by
      unfold radix inc
      rw [←Nat.pow_add,←Nat.pow_add];congr 1;omega
    rw [←Nat.mul_assoc,r,Nat.mul_assoc] at p
    rw [capacity,capacity,Nat.le_div_iff_mul_le (RCC17.positive n),Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) p

theorem advanceLetters {W X : Type} (v : W → X) (a : W → RCC17.Path)
    (rich : RCC17.Full a) (d e : Stream) (dm : Mono d) (em : Mono e)
    (dz : d 0=0) (ez : e 0=0) (le : ∀ i, d i≤e i) (m k : Nat)
    (ok : Delivery v a (inc d) m k (fun _ => True)) :
    Delivery v a (inc e) m k (fun _ => True) := by
  rw [packetCost _ _ rich] at ok ⊢
  exact ⟨ok.1,fun h => Nat.le_trans (Nat.mul_pos (Nat.two_pow_pos _) (ok.2 h))
    (prefixDominance d e dm em dz ez h (fun i _ => le i) k)⟩

theorem widthStep (i) : width (i+1) = width i * oddFan i := by
  unfold oddFan
  rw [width];split <;> omega

theorem count (d : Stream) (mo : Mono d) (z : d 0=0) (k n : Nat) :
    width n * capacity (inc d) k n ≤ 2^(d n)*k := by
  induction n with
  | zero => simp [width,capacity,z]
  | succ n ih =>
    have mid := Nat.mul_le_mul_left (width n)
      (Nat.mul_div_le (radix (inc d) n * capacity (inc d) k n) (oddFan n))
    rw [widthStep,capacity,Nat.mul_assoc]
    apply Nat.le_trans mid
    rw [Nat.mul_left_comm]
    have e : 2^(d (n+1)) = radix (inc d) n * 2^d n := by
      unfold radix inc
      rw [←Nat.pow_add,Nat.sub_add_cancel (mo _ _ (by omega))]
    rw [e,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ih

theorem ceiling (d : Stream) (mo : Mono d) (z : d 0=0) (k n : Nat)
    (survives : 1 ≤ capacity (inc d) k n) : n ≤ d n + (3*k).log2 := by
  have u := Nat.le_trans (band n).2 (Nat.mul_le_mul_left 3
    (Nat.le_trans (Nat.le_mul_of_pos_right _ survives) (count d mo z k n)))
  rw [Nat.mul_left_comm] at u
  have v := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=3*k)) (Nat.two_pow_pos (d n))
  rw [←Nat.pow_add] at v
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt u v)
  omega

theorem irregular :
    (let d := fun n : Nat => if n=0 then 0 else 2
     Mono d ∧ ¬regular d ∧ messages (inc d) 2=1 ∧ surplus d 1 > surplus d 2) := by
  dsimp
  refine ⟨?_,fun h => (by have := h 1;contradiction),by decide,by decide⟩
  intro i j le;dsimp only;split <;> split <;> omega
end RCC18.Time

#print axioms RCC18.Time.regularIff
#print axioms RCC18.Time.compare
#print axioms RCC18.Time.transfer
#print axioms RCC18.Time.demand
#print axioms RCC18.Time.prefixDominance
#print axioms RCC18.Time.advanceLetters
#print axioms RCC18.Time.widthStep
#print axioms RCC18.Time.count
#print axioms RCC18.Time.ceiling
#print axioms RCC18.Time.irregular
