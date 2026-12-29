import VMargin
namespace RCC18.Window
open RCC18.Time RCC18.Margin
open RCC16 (Stream Mono)
open RCC14.Deadline (width oddFan band)

def paths (i : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => oddFan i * paths (i+1) n

theorem tree (i n : Nat) : width i*paths i n=width (i+n) := by
  induction n generalizing i with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths,←Nat.mul_assoc,←widthStep,ih];congr 1;omega

theorem count (i n : Nat) : 1 ≤ paths i n ∧ paths i n ≤ 2^(n+2) := by
  obtain ⟨y,e⟩ := odd i
  obtain ⟨z,t⟩ := odd (i+n)
  constructor
  · have h := tree i n
    by_cases p : paths i n = 0
    · rw [p,Nat.mul_zero] at h;omega
    · omega
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0<width i)
    rw [tree,Nat.pow_add,show (2:Nat)^2=4 by decide]
    have a := (band (i+n)).1
    rw [Nat.pow_add] at a
    have u := Nat.mul_le_mul_right (2^n) (band i).2
    rw [Nat.mul_assoc] at u
    rw [←Nat.mul_assoc (width i)]
    omega

def base (B t : Nat) := B*(t/B)
def rem (B t : Nat) := B-t%B
def used (d : Stream) (B t : Nat) := min (B+2) (d t-d (base B t))
def load (d : Stream) (B t : Nat) := paths t (rem B t) * 2^(used d B t)

theorem link (B t : Nat) : base B t+t%B=t := Nat.div_add_mod t B

theorem index (B t : Nat) (p : 0<B) :
    (base B (t+1)=base B t ∧ rem B t=rem B (t+1)+1) ∨
    (base B (t+1)=t+1 ∧ rem B t=1 ∧ base B t+B=t+1) := by
  have d := Nat.mod_lt t p
  have q := Nat.mod_lt (t+1) p
  have u := link B t
  have v := link B (t+1)
  unfold rem
  by_cases a : t/B=(t+1)/B
  · have e : base B t=base B (t+1) := congrArg (fun i => B*i) a
    left;omega
  · have k : t/B < (t+1)/B := Nat.lt_of_le_of_ne ((Nat.le_div_iff_mul_le p).mpr (by rw [Nat.mul_comm];exact Nat.le_trans (Nat.mul_div_le _ _) (by omega))) a
    have b : base B t+B ≤ base B (t+1) := by
      unfold base;rw [←Nat.mul_succ];exact Nat.mul_le_mul_left B k
    right;omega

theorem next (d : Stream) (mo : Mono d) (B : Nat) (p : 0<B)
    (u : ∀ i, d i+B+2≤d (i+B)) (t : Nat) :
    oddFan t*load d B (t+1) ≤ 2^(inc d t)*load d B t := by
  have b := link B t
  have v := mo (base B t) t (by omega)
  have z := mo t (t+1) (by omega)
  have e : min (B+2) (d (t+1)-d (base B t)) ≤ inc d t+used d B t := by
    unfold inc used;omega
  unfold load
  rcases index B t p with ⟨a,h⟩|⟨a,h,c⟩
  · rw [h,paths,←Nat.mul_assoc, Nat.mul_left_comm (2^(inc d t)),←Nat.pow_add]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by decide)
    unfold used;rw [a];exact e
  · have l := u (base B t)
    rw [c] at l
    have r : B+2 ≤ inc d t+used d B t := by omega
    have y : used d B (t+1)=0 := by simp [used,a]
    rw [h,paths,paths,Nat.mul_one,y,Nat.pow_zero,Nat.mul_one,
      Nat.mul_left_comm (2^(inc d t)),←Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (count _ _).2
      (Nat.pow_le_pow_right (by decide) (by unfold rem;omega)))

theorem packetMargin (d : Stream) (mo : Mono d) :
    (∃ f M, Flow d f M) ↔ Uniform d := by
  constructor
  · exact fun ⟨_,_,v⟩ => forcesMargin mo v
  · rintro ⟨B,p,h⟩
    refine ⟨load d B,2^(B+2)*2^(B+2),?_,next d mo B p h⟩
    intro i
    unfold load
    exact ⟨Nat.mul_pos (count _ _).1 (Nat.two_pow_pos _),
      Nat.mul_le_mul (Nat.le_trans (count _ _).2
        (Nat.pow_le_pow_right (by decide) (by unfold rem;omega)))
        (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))⟩
end RCC18.Window

#print axioms RCC18.Window.tree
#print axioms RCC18.Window.count
#print axioms RCC18.Window.link
#print axioms RCC18.Window.index
#print axioms RCC18.Window.next
#print axioms RCC18.Window.packetMargin
