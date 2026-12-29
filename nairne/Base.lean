import Std
namespace Oxford
abbrev S := Nat → Nat
-- b = grouped multiplier; e = rounding bit
def bits (e : S) (t : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => e t + 2 * bits e (t+1) n
def count (e : S) (t : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => e t + count e (t+1) n
theorem addCount (e : S) (t n m : Nat) :
    count e t (n+m) = count e t n + count e (t+n) m := by
  induction n generalizing t with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.succ_add,count,count,ih,show t+1+n = t+(n+1) by omega,Nat.add_assoc]
def atEq (f : S) (t s l : Nat) := ∀ i, i < l → f (t+i) = f (s+i)
theorem bitBound {e : S} (he : ∀ t, e t ≤ 1) (t n : Nat) : bits e t n < 2^n := by
  induction n generalizing t with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits,Nat.pow_succ]; have := he t; have := ih (t+1);omega
theorem bitZero {e : S} {t n : Nat} (h : count e t n = 0) : bits e t n = 0 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [count] at h
    rw [bits,ih (t:=t+1) (by omega)];omega
theorem bitEq {e : S} (he : ∀ t, e t ≤ 1) {t s n : Nat}
    (h : bits e t n = bits e s n) : atEq e t s n := by
  induction n generalizing t s with
  | zero => intro i hi;omega
  | succ n ih =>
    rw [bits,bits] at h
    have := he t; have := he s
    intro i hi
    cases i with
    | zero => exact (by omega : e t = e s)
    | succ i =>
      rw [show t+i.succ=t+1+i by omega,show s+i.succ=s+1+i by omega]
      exact ih (t:=t+1) (s:=s+1) (by omega) i (by omega)

def pair (R a b : Nat) := a+R*b
theorem pairInj {R a b c d : Nat} (ha : a<R) (hc : c<R)
    (h : pair R a b = pair R c d) : a=c ∧ b=d := by
  unfold pair at h
  have eq : b=d := by
    have p : 0<R := by omega
    have g := congrArg (fun x => x/R) h
    rw [Nat.add_mul_div_left _ _ p,Nat.add_mul_div_left _ _ p,
        Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hc] at g
    omega
  subst b;exact ⟨by omega,rfl⟩
theorem pairLt {R a b m : Nat} (ha : a<R) (hb : b<m) : pair R a b < R*m := by
  have h := Nat.mul_le_mul_left R (show b+1 ≤ m from hb)
  rw [Nat.mul_succ] at h;unfold pair;omega

def zip (e : S) (B t : Nat) : Nat → Nat
 | 0 => 0
 | n+1 =>
   let x := bits e t B
   let y := zip e B (t+B) n
   if x = 0 then 2*y else 2*pair (2^B) x y+1

theorem zipBound {e : S} (he : ∀ t, e t ≤ 1) (B t n : Nat) :
    zip e B t n < 2^(n+B*count e t (B*n)) := by
  induction n generalizing t with
  | zero => simp [zip,count]
  | succ n ih =>
    have y := ih (t+B)
    rw [Nat.mul_succ,Nat.add_comm (B*n),addCount,Nat.mul_add]
    rw [zip];dsimp
    split
    · have a := Nat.pow_le_pow_right (n:=2) (by decide)
        (show n+B*count e (t+B) (B*n)+1 ≤ n+1+(B*count e t B+B*count e (t+B) (B*n)) by omega)
      rw [Nat.pow_succ] at a;omega
    · rename_i ne
      have z : 1 ≤ count e t B := by
        apply Classical.byContradiction; intro h
        exact ne (bitZero (by omega))
      have w := Nat.mul_le_mul_left B z
      rw [Nat.mul_one] at w
      have g := pairLt (bitBound he t B) y
      rw [←Nat.pow_add] at g
      have a := Nat.pow_le_pow_right (n:=2) (by decide)
        (show B+(n+B*count e (t+B) (B*n))+1 ≤ n+1+(B*count e t B+B*count e (t+B) (B*n)) by omega)
      rw [Nat.pow_succ] at a;omega
theorem zipInj {e : S} (he : ∀ t, e t ≤ 1) {B n t s : Nat}
    (h : zip e B t n = zip e B s n) : atEq e t s (B*n) := by
  induction n generalizing t s with
  | zero => simp [atEq]
  | succ n ih =>
    rw [zip,zip] at h;dsimp at h
    have ab : bits e t B = bits e s B ∧ zip e B (t+B) n = zip e B (s+B) n := by
      split at h <;> split at h
      · omega
      · omega
      · omega
      · exact pairInj (bitBound he t B) (bitBound he s B) (by omega)
    intro i hi
    rw [Nat.mul_succ] at hi
    by_cases lt : i < B
    · exact bitEq he ab.1 i lt
    · have a := ih ab.2 (i-B) (by omega)
      rwa [show t+B+(i-B)=t+i by omega,show s+B+(i-B)=s+i by omega] at a

theorem cancelOdd (n x : Nat) (h : 2^n ∣ 3*x) : 2^n ∣ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (Nat.dvd_trans (Nat.dvd_mul_right _ 2) (by rw [Nat.pow_succ] at h;exact h))
    have c : 2^(n+1) ∣ 2*x := by
      rw [Nat.pow_succ,Nat.mul_comm (2^n)]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) a
    rw [show 3*x=2*x+x by omega] at h
    exact (Nat.dvd_add_iff_right c).mpr h

structure Run (b e x : S) : Prop where
  fan : ∀ t, b t = 1 ∨ b t = 3
  bit : ∀ t, e t ≤ 1
  step : ∀ t, 2*x (t+1) = b t*x t + e t

theorem liftBits {b e x : S} (r : Run b e x) (n t s : Nat)
    (h : atEq b t s n) (g : atEq e t s n) :
    2^n ∣ x t - x s := by
  induction n generalizing t s with
  | zero => simp
  | succ n ih =>
    have next {f : S} (w : atEq f t s (n+1)) : atEq f (t+1) (s+1) n := by
      intro i hi;rw [show t+1+i=t+(i+1) by omega,show s+1+i=s+(i+1) by omega]
      exact w _ (by omega)
    have a := ih _ _ (next h) (next g)
    have c : 2^(n+1) ∣ 2*(x (t+1)-x (s+1)) := by
      rw [Nat.pow_succ,Nat.mul_comm (2^n)]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) a
    rw [Nat.mul_sub,r.step,r.step,show b s=b t from (h 0 (by omega)).symm,
        show e s=e t from (g 0 (by omega)).symm,Nat.add_sub_add_right,←Nat.mul_sub] at c
    rcases r.fan t with u|u
    · rwa [u,Nat.one_mul] at c
    · rw [u] at c; exact cancelOdd _ _ c

theorem pigeon (n : Nat) (f : S) (h : ∀ i, i<n → f i < n)
    (g : ∀ i j, i<j → j<n → f i ≠ f j) (a : Nat) (ha : a<n) : ∃ i, i<n ∧ f i=a := by
  induction n generalizing f a with
  | zero => omega
  | succ n ih =>
    by_cases q : f n=a
    · exact ⟨n,by omega,q⟩
    let w := fun i => if f i = n then f n else f i
    have small (i : Nat) (hi : i<n) : w i < n := by
      have := h i (by omega);have := h n (by omega);have := g i n hi (by omega)
      unfold w;split <;> omega
    have inj (i j : Nat) (hi : i<j) (hj : j<n) : w i ≠ w j := by
      have := g i j hi (by omega);have := g i n (by omega) (by omega);have := g j n hj (by omega)
      unfold w;split <;> split <;> omega
    by_cases p : a=n
    · have := h n (by omega)
      obtain ⟨i,hi,e⟩ := ih w small inj (f n) (by omega)
      have := g i n hi (by omega)
      unfold w at e;exact ⟨i,by omega,by split at e <;> omega⟩
    · obtain ⟨i,hi,e⟩ := ih w small inj a (by omega)
      unfold w at e;exact ⟨i,by omega,by split at e <;> omega⟩
