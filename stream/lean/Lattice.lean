import Band
/- Two traversal directions. Use only the legacy definitions. -/
namespace RCC15.Grid
open RCC14.Deadline RCC14.Band

variable (b r : Nat → Nat)
def Rank (D : Nat) (u : Nat → Nat) (t : Nat) :=
  (D * population b t * u t) / population r t

def Above (b r u : Nat → Nat) :=
  Positive u ∧ (∀ t, r t*u t ≤ b t*u (t+1)) ∧
  ∃ M, ∀ t, population b t*u t ≤ M*population r t

def Greedy (r b : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (r n * Greedy r b n + (b n-1))/b n

def Tight (b r u : Nat → Nat) := Positive u ∧ ∀ t, b t * u (t+1) = r t*u t

private theorem pos (a : Nat → Nat) (h : Positive a) (t : Nat) : 0 < population a t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ t ih => exact Nat.mul_pos ih (h t)

private theorem peak (f : Nat → Nat) (x : Nat) (h : ∀ n, f n ≤ x) :
    ∃ t, ∀ n, f n ≤ f t := by
  classical
  induction x with
  | zero => exact ⟨0,fun n => Nat.le_trans (h n) (Nat.zero_le _)⟩
  | succ x ih =>
    by_cases e : ∃ n, f n = x+1
    · obtain ⟨t,eq⟩ := e
      exact ⟨t,fun n => by rw [eq];exact h n⟩
    · apply ih; intro n
      have ne : f n ≠ x+1 := fun p => e ⟨n,p⟩
      have := h n
      omega

theorem discreteDescent (f : Nat → Nat) (step : ∀ t, f (t+1) ≤ f t) :
    ∃ t, ∀ n, f (t+n+1) = f (t+n) := by
  obtain ⟨t,h⟩ := peak (fun n => f 0 - f n) (f 0) (fun n => Nat.sub_le _ _)
  have upper (n) : f n ≤ f 0 := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.le_trans (step n) ih
  have eq (n : Nat) : f (t+n) = f t := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have a := h (t+n+1)
      have c := upper t
      have d := step (t+n)
      change f (t+n+1) = _
      omega
  exact ⟨t,fun n => (eq (n+1)).trans (eq n).symm⟩

private theorem ordered {m d : Nat} (p : 0 < d) (bound : d ≤ m) (x y : Nat) :
    m*x/d ≤ m*y/d ↔ x ≤ y := by
  have inc (i j : Nat) (lt : i < j) : m*i/d < m*j/d := by
    have a := Nat.mul_le_mul_left m lt
    rw [Nat.mul_succ] at a
    have c := Nat.div_mul_le_self (m*i) d
    have e : (m*i/d+1)*d ≤ m*j := by rw [Nat.succ_mul];omega
    exact (Nat.le_div_iff_mul_le p).mpr e
  constructor
  · intro h
    exact Nat.le_of_not_lt (fun l => Nat.not_lt_of_le h (inc _ _ l))
  · intro e
    exact (Nat.le_div_iff_mul_le p).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ e))

theorem rankOrder (D : Nat) (hr : Positive r)
    (band : ∀ t, population r (t+1) ≤ D*population b t) (u : Nat → Nat) (t : Nat) :
    (Rank b r D u (t+1) ≤ Rank b r D u t ↔ b t*u (t+1) ≤ r t*u t) ∧
    (Rank b r D u t ≤ Rank b r D u (t+1) ↔ r t*u t ≤ b t*u (t+1)) := by
  let q := fun x => D*population b t*x/population r (t+1)
  have e : Rank b r D u t = q (r t*u t) := by
    dsimp [Rank,q]
    rw [population,Nat.mul_comm (population r t),Nat.mul_left_comm _ (r t),
      Nat.mul_div_mul_left _ _ (hr t)]
  have g : Rank b r D u (t+1) = q (b t*u (t+1)) := by
    dsimp [Rank,q]
    rw [population,←Nat.mul_assoc D,Nat.mul_assoc (D * population b t)]
  rw [e,g]
  exact ⟨ordered (pos r hr _) (band t) _ _,ordered (pos r hr _) (band t) _ _⟩

theorem clearTail (hb : Positive b) (u : Nat → Nat) (hu : Positive u)
    (T : Nat) (eq : ∀ n, b (T+n) * u (T+n+1) = r (T+n)*u (T+n)) :
    Common b r := by
  let K := population b T * u T
  have tail (m : Nat) :
      K * population r (T+m) = population b (T+m) * (u (T+m) * population r T) := by
    induction m with
    | zero => simp [K,Nat.mul_assoc]
    | succ m ih =>
      change K * population r (T+m+1) = population b (T+m+1) * (u (T+m+1) * _)
      rw [population,population,←Nat.mul_assoc K,ih,Nat.mul_assoc,
        Nat.mul_assoc (population b (T+m)),←Nat.mul_assoc (b (T+m)),eq]
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  refine ⟨K,Nat.mul_pos (pos _ hb _) (hu _),?_⟩
  intro t
  by_cases le : T ≤ t
  · have p := tail (t-T)
    rw [Nat.add_sub_of_le le] at p
    exact ⟨_,p⟩
  · have pre (m : Nat) : population b t ∣ population b (t+m) := by
      induction m with
      | zero => exact Nat.dvd_refl _
      | succ m ih => exact Nat.dvd_mul_right_of_dvd ih _
    have a := pre (T-t)
    rw [Nat.add_sub_of_le (show t ≤ T by omega)] at a
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd a _) _

theorem exactPath (hb : Positive b) (hr : Positive r) :
    Common b r ↔ ∃ u, Tight b r u := by
  constructor
  · rintro ⟨K,k,all⟩
    let u t := Classical.choose (all t)
    have e (t) : K * population r t = population b t * u t := Classical.choose_spec (all t)
    refine ⟨u,?_,?_⟩
    · intro t
      have p := Nat.mul_pos k (pos _ hr t)
      rw [e] at p
      exact Nat.pos_of_mul_pos_left p
    · intro t
      have a := e (t+1)
      rw [population,population,←Nat.mul_assoc,e, Nat.mul_assoc, Nat.mul_assoc,
          Nat.mul_comm (u t)] at a
      exact Nat.mul_left_cancel (pos _ hb _) a.symm
  · rintro ⟨u,h,k⟩
    exact clearTail b r hb u h 0 (fun _ => k _)

variable (D : Nat) (hb : Positive b) (hr : Positive r)
  (band : ∀ t, population r (t+1) ≤ D * population b t)
include hb hr band

theorem floorCriterion : (∃ u, Path b r u) ↔ Common b r := by
  constructor
  · rintro ⟨u,x,y⟩
    have order := rankOrder b r D hr band u
    obtain ⟨T,h⟩ := discreteDescent (Rank b r D u) (fun n => (order n).1.mpr (y n))
    exact clearTail b r hb u x T fun n =>
      Nat.le_antisymm (y _) ((order _).2.mp (Nat.le_of_eq (h n).symm))
  · intro h
    obtain ⟨u,x,y⟩ := (exactPath b r hb hr).mp h
    exact ⟨u,x,fun n => Nat.le_of_eq (y n)⟩

theorem ceilingCriterion (u : Nat → Nat) (h : Above b r u) : Common b r := by
  obtain ⟨hp,up,M,cap⟩ := h
  let f := Rank b r D u
  have order := rankOrder b r D hr band u
  have bound (n) : f n ≤ D*M := by
    have v := Nat.mul_le_mul_left D (cap n)
    rw [←Nat.mul_assoc,←Nat.mul_assoc] at v
    exact (Nat.div_le_iff_le_mul (pos _ hr _)).mpr (by have := pos _ hr n;omega)
  have inc (n) := (order n).2.mpr (up n)
  obtain ⟨T,p⟩ := discreteDescent (fun n => D*M-f n)
    (fun n => Nat.sub_le_sub_left (inc n) _)
  apply clearTail b r hb u hp T
  intro n
  have a := p n
  have g := bound (T+n)
  have j := bound (T+n+1)
  exact Nat.le_antisymm ((order _).1.mp (show f (T+n+1) ≤ f (T+n) by omega)) (up _)

theorem forwardIff :
    (∃ u, Path b r u) ↔
    ∃ M, ∀ t, population b t * Greedy r b t ≤ M*population r t := by
  rw [floorCriterion b r D hb hr band]
  have spec (t n : Nat) : Greedy r b (t+1) ≤ n ↔ r t*Greedy r b t ≤ b t*n := by
    rw [Greedy,Nat.div_le_iff_le_mul (hb t),Nat.mul_comm n]
    have := hb t
    omega
  constructor
  · rintro ⟨K,k,all⟩
    let v i := Classical.choose (all i)
    have e (i) : K*population r i = population b i*v i := Classical.choose_spec (all i)
    refine ⟨K,fun t => ?_⟩
    rw [e]
    apply Nat.mul_le_mul_left
    induction t with
    | zero => have p := e 0; simp [population] at p; rw [Greedy];omega
    | succ t ih =>
      have a := e (t+1)
      rw [population,population,←Nat.mul_assoc,e,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (v t)] at a
      apply (spec _ _).mpr
      rw [Nat.mul_left_cancel (pos _ hb _) a.symm]
      exact Nat.mul_le_mul_left _ ih
  · intro cap
    apply ceilingCriterion b r D hb hr band (Greedy r b)
    refine ⟨?_,fun n => (spec _ _).mp (Nat.le_refl _),cap⟩
    intro t
    induction t with
    | zero => exact Nat.zero_lt_one
    | succ t ih =>
      have p := Nat.mul_pos (hr t) ih
      have a : ¬ Greedy r b (t+1) ≤ 0 := fun lo => by have := (spec t 0).mp lo; rw [Nat.mul_zero] at this;omega
      exact Nat.lt_of_not_le a

end RCC15.Grid

#print axioms RCC15.Grid.discreteDescent
#print axioms RCC15.Grid.rankOrder
#print axioms RCC15.Grid.clearTail
#print axioms RCC15.Grid.exactPath
#print axioms RCC15.Grid.floorCriterion
#print axioms RCC15.Grid.ceilingCriterion
#print axioms RCC15.Grid.forwardIff
