import VClock
import VResource
namespace RCC18.Boundary
open RCC18.Time RCC18.Resource
open RCC16 (Stream Mono mass)

def bonus (i : Nat) := if i=0 then 0 else 2*(i.log2 + 1)
theorem start : bonus 0 = 0 := rfl

theorem increasing : Mono bonus := by
  intro i j h
  by_cases e : i=0
  · rw [e,start];omega
  have p : j≠0 := by omega
  have a := (Nat.le_log2 p).mpr (Nat.le_trans (Nat.log2_self_le e) h)
  simp only [bonus,if_neg e,if_neg p];omega

theorem square (n : Nat) : (n+1)*(n+2) ≤ 2^(bonus (n+1)) := by
  have v := Nat.lt_log2_self (n:=n+1)
  rw [bonus,if_neg (by omega : n+1≠0),Nat.two_mul,Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_of_lt v) v

theorem telescope (H n : Nat) (le : n≤H) :
    mass bonus H n * (n+1) ≤ 2^(bonus H)*n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    let D := 2^(bonus H)
    let u := RCC16.q bonus H (n+1)
    let a := mass bonus H n
    have c : a*(n+1) ≤ D*n := ih (by omega)
    have p : u*((n+1)*(n+2)) ≤ D := by
      apply Nat.le_trans (Nat.mul_le_mul_left u (square n))
      unfold u RCC16.q D
      rw [←Nat.pow_add,Nat.sub_add_cancel (increasing _ _ le)];exact Nat.le_refl _
    have s := Nat.add_le_add (Nat.mul_le_mul_right (n+2) c) p
    have r : (a+u)*(n+2)*(n+1) ≤ D*(n+1)*(n+1) := by
      rw [Nat.mul_right_comm (a+u),Nat.add_mul,Nat.add_mul,Nat.mul_assoc u]
      apply Nat.le_trans s
      rw [Nat.mul_succ D, Nat.add_mul, Nat.mul_succ (D*n),Nat.mul_succ D]
      omega
    rw [mass]
    exact Nat.le_of_mul_le_mul_right r (by omega : 0<n+1)

theorem one (h : Nat) : RCC16.messages bonus h ≤ 1 := by
  have x := RCC16.top bonus h increasing start
  have y := RCC16.shift bonus h h
  have z : RCC16.q bonus h 0 = 2^(bonus h) := by simp [RCC16.q,start]
  have r : RCC16.q bonus h h = 1 := by simp [RCC16.q]
  have p := telescope h h (Nat.le_refl _)
  rw [Nat.mul_succ] at p
  have c : mass bonus h h < 2^(bonus h) := by
    by_cases l : mass bonus h h < 2^(bonus h)
    · exact l
    have d := Nat.mul_le_mul_right h (Nat.le_of_not_gt l)
    have := Nat.two_pow_pos (bonus h)
    omega
  have v : RCC16.w bonus h 0 = RCC16.messages bonus h := by simp [RCC16.w,RCC16.messages]
  rw [r,z] at y
  rw [v] at x
  have lt : 2^(bonus h)*RCC16.messages bonus h < 2^(bonus h)*2 := by omega
  have := Nat.lt_of_mul_lt_mul_left lt;omega

theorem slow (k : Nat) : ∃ C, ∀ n, bonus n*k ≤ n+C := by
  have growth (m j : Nat) : j*m ≤ 2^j + m*m := by
    induction j with
    | zero => simp
    | succ j ih =>
      by_cases t : j+1≤m
      · exact Nat.le_trans (Nat.mul_le_mul_right _ t) (Nat.le_add_left _ _)
      have h := Nat.lt_two_pow_self (n:=j)
      rw [Nat.succ_mul,Nat.pow_succ]
      omega
  refine ⟨(2*k)*(2*k) + 2*k,?_⟩
  intro i
  by_cases p : i=0
  · simp [p,start]
  have := growth (2*k) i.log2
  have := Nat.log2_self_le p
  rw [bonus,if_neg p,Nat.mul_comm 2,Nat.mul_assoc,Nat.succ_mul]
  omega

def profile (n : Nat) := smooth bonus n
def usable (d : Stream) (K : Nat) := ∀ n, 1 ≤ Raw.capacity (inc d) K n

theorem witness : Clock profile ∧ usable profile 1 := by
  refine ⟨⟨rfl,fun i j h => Nat.add_le_add h (increasing i j h)⟩,?_⟩
  intro n
  rw [←Raw.survive]
  unfold Raw.messages profile
  rw [Time.compare bonus increasing]
  exact one n

def completed (B : Stream) (t : Nat) :=
  Resource.search (fun n => decide (profile n ≤ B t)) (B t)

theorem completion (B : Stream) (hb : Clock B) :
    Clock (completed B) ∧ ∀ t, profile (completed B t) ≤ B t ∧
      B t < profile (completed B t+1) := by
  have spec (t : Nat) := searchSpec (fun n => decide (profile n ≤ B t))
    (by simp [profile,smooth,start]) (B t)
  have paid (t : Nat) : profile (completed B t) ≤ B t := of_decide_eq_true (spec t).2.1
  refine ⟨⟨by unfold completed;rw [hb.1];rfl,?_⟩,?_⟩
  · intro i j le
    exact (spec j).2.2 _ (Nat.le_trans (spec i).1 (hb.2 _ _ le))
      (decide_eq_true (Nat.le_trans (paid i) (hb.2 _ _ le)))
  · intro t
    refine ⟨paid t,Nat.lt_of_not_ge ?_⟩
    intro e
    have u : completed B t+1 ≤ B t := Nat.le_trans (Nat.le_add_right _ _) e
    exact Nat.not_succ_le_self _ ((spec t).2.2 _ u (decide_eq_true e))

theorem costZero {X Y : Stream} {p q : Nat} (pos : 0<q)
    (low : ∀ k, ∃ C, ∀ t, X t*k ≤ Y t*k + Y t + C)
    (r : Sustains X p q) : Sustains Y p q := by
  intro k
  let a := 2*q*k*(p+1)
  obtain ⟨C,h⟩ := low a
  obtain ⟨T,s⟩ := r (k*2)
  refine ⟨T+C,?_⟩
  intro t lt
  by_cases e : p*t ≤ q*Y t
  · exact Nat.le_trans (Nat.mul_le_mul_right _ e) (Nat.le_add_right _ _)
  have small := Nat.le_trans (Nat.le_mul_of_pos_left (Y t) pos) (Nat.le_of_not_ge e)
  have u := s t (by omega)
  have a1 : (q*X t*k*2)*(p+1) = X t*a := by
    unfold a;simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have a2 : (q*Y t*k*2)*(p+1) = Y t*a := by
    unfold a;simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have uv := h t
  rw [←a1,←a2] at uv
  have t1 : Y t+C ≤ t*(p+1) := by rw [Nat.mul_succ,Nat.mul_comm t p];omega
  have cl : q*X t*k*2 ≤ q*Y t*k*2 + t := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<p+1 by omega)
    rw [Nat.add_mul];omega
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at u
  omega

theorem sameRate {B : Stream} (hb : Clock B) {p q : Nat} (pos : 0<q) :
    Sustains (completed B) p q ↔ Sustains B p q := by
  have a := (completion B hb).2
  constructor
  · exact fun r => monotoneRate r (fun t => Nat.le_trans (Nat.le_add_right _ _) (a t).1)
  · apply costZero pos
    intro k
    obtain ⟨C,h⟩ := slow k
    refine ⟨C+1,?_⟩
    intro t
    have u : B t ≤ completed B t + bonus (completed B t+1) := by
      have v := (a t).2;unfold profile smooth at v;omega
    have l := Nat.mul_le_mul_right k u
    rw [Nat.add_mul] at l
    have := h (completed B t+1)
    omega

def FitsClock (B N : Stream) :=
  Clock N ∧ ∃ d K, Clock d ∧ usable d K ∧ ∀ t, d (N t) ≤ B t

theorem exact (B : Stream) (hb : Clock B) (p q : Nat) (pos : 0<q) :
    (∃ N, FitsClock B N ∧ Sustains N p q) ↔ Sustains B p q := by
  constructor
  · rintro ⟨N,⟨_,d,K,h,u,f⟩,s⟩
    apply costZero pos _ s
    intro k
    refine ⟨(3*K).log2*k,?_⟩
    intro t
    have e := Nat.mul_le_mul_right k (Nat.le_trans (ceiling d h.2 h.1 K _ (u (N t)))
      (Nat.add_le_add_right (f t) _))
    rw [Nat.add_mul] at e
    omega
  · exact fun t => ⟨_,⟨(completion B hb).1,profile,1,witness.1,witness.2,
      fun i => ((completion B hb).2 i).1⟩,(sameRate hb pos).mpr t⟩
end RCC18.Boundary

#print axioms RCC18.Boundary.start
#print axioms RCC18.Boundary.increasing
#print axioms RCC18.Boundary.square
#print axioms RCC18.Boundary.telescope
#print axioms RCC18.Boundary.one
#print axioms RCC18.Boundary.slow
#print axioms RCC18.Boundary.witness
#print axioms RCC18.Boundary.completion
#print axioms RCC18.Boundary.costZero
#print axioms RCC18.Boundary.sameRate
#print axioms RCC18.Boundary.exact
