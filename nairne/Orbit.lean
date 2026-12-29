import Density
namespace Oxford
def P (m : S) (t : Nat) := 3^(m t)
def Q (x : S) (t : Nat) := 2*2^t*x t
structure Orbit (b e x m : S) extends Run b e x where
  start : x 0 = 2
  positive : ∀ t, 0<x t
  init : m 0 = 0
  rad : ∀ t, P m t * b t = P m (t+1)
  lo : ∀ t, P m t ≤ 2^t
  hi : ∀ t, 2^t < 3*P m t
  mono : ∀ i j, i≤j → m i ≤ m j
  pace : ∀ i j, m (i+j) ≤ m i + j

theorem incr {b e x m : S} (o : Orbit b e x m) (t : Nat) :
    Q x (t+1) = b t * Q x t + 2^(t+1)*e t := by
  unfold Q
  rw [Nat.mul_comm 2 (2^(t+1)),Nat.mul_assoc,o.step,Nat.mul_add]
  congr 1
  rw [Nat.pow_succ];ac_rfl

theorem total {b e x m : S} (o : Orbit b e x m) (t : Nat) :
    P m t*(4+count e 0 t) ≤ Q x t ∧ Q x t ≤ P m t*(4+3*count e 0 t) ∧ count e 0 t ≤ t := by
  induction t with
  | zero => simp [P,Q,o.init,o.start,count]
  | succ t ih =>
    have u := Nat.mul_le_mul_left (b t) ih.1
    have v := Nat.mul_le_mul_left (b t) ih.2.1
    rw [←Nat.mul_assoc, Nat.mul_comm (b t) (P m t),o.rad] at u v
    have a := Nat.mul_le_mul_right (e t) (o.lo (t+1))
    have c := Nat.mul_le_mul_right (e t) (Nat.le_of_lt (o.hi (t+1)))
    rw [Nat.mul_assoc] at c
    rw [incr o,addCount,show count e (0+t) 1 = e t by simp [count]]
    rw [←Nat.add_assoc, Nat.mul_add (P m (t+1)) (4+count e 0 t),
        Nat.mul_add 3,←Nat.add_assoc, Nat.mul_add (P m (t+1)) (4+3*count e 0 t),
        Nat.mul_left_comm (P m (t+1)) 3]
    have := o.bit t
    omega

theorem bounds {b e x m : S} (o : Orbit b e x m) (t : Nat) :
    count e 0 t ≤ 6*x t ∧ x t ≤ 2+2*t := by
  obtain ⟨a,c,d⟩ := total o t
  have p : 0 < P m t := Nat.pow_pos (by decide)
  constructor
  · have u := Nat.mul_le_mul_right (x t) (Nat.le_of_lt (o.hi t))
    rw [Nat.mul_assoc] at u
    unfold Q at a
    rw [Nat.mul_assoc] at a
    apply Nat.le_of_mul_le_mul_left _ p
    rw [Nat.mul_left_comm (P m t) 6]
    rw [Nat.mul_add] at a;omega
  · have u := Nat.le_trans c (Nat.mul_le_mul_right _ (o.lo t))
    unfold Q at u;rw [Nat.mul_assoc,Nat.mul_comm 2 (2^t*x t),Nat.mul_assoc] at u
    have := Nat.le_of_mul_le_mul_left u (Nat.pow_pos (by decide))
    omega

theorem travel {b e x m : S} (o : Orbit b e x m) (t d : Nat) :
    P m (t+d)*Q x t ≤ P m t*Q x (t+d) ∧
    P m t*Q x (t+d) ≤ P m (t+d)*(Q x t + 3*d*P m t) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have u := Nat.mul_le_mul_left (b (t+d)) ih.1
    have v := Nat.mul_le_mul_left (b (t+d)) ih.2
    rw [←Nat.mul_assoc,Nat.mul_comm (b _) (P m (t+d)),o.rad,Nat.mul_left_comm (b _)] at u
    rw [←Nat.mul_assoc (b _) (P m (t+d)),Nat.mul_comm (b _) (P m (t+d)),o.rad,
      Nat.mul_left_comm (b _)] at v
    have w := Nat.le_trans (Nat.mul_le_mul_left (2^(t+d+1)) (o.bit (t+d)))
      (by rw [Nat.mul_one]; exact Nat.le_of_lt (o.hi (t+d+1)))
    have z := Nat.mul_le_mul_left (P m t) w
    rw [Nat.mul_left_comm (P m t) 3, Nat.mul_comm (P m t) (P m _)] at z
    rw [←Nat.add_assoc,incr o,Nat.mul_add,Nat.mul_succ, Nat.add_mul,
      ←Nat.add_assoc, Nat.mul_add (P m (t+d+1)),Nat.mul_left_comm (P m (t+d+1)) 3]
    omega

def Sep (R G : Nat) := ∀ d a : Nat, 0<d → d≤R → a≤d →
    3^a ≤ 2^d → 2^d ≤ G*(2^d-3^a)
theorem noReturn {b e x m : S} (o : Orbit b e x m) {R G : Nat} (gap : Sep R G)
    (t d : Nat) (hd : 0<d) (dr : d≤R) (large : 3*R*G < x t) : x t ≠ x (t+d) := by
  intro eq
  obtain ⟨a,A⟩ := Nat.exists_eq_add_of_le (o.mono t (t+d) (by omega))
  have ha := o.pace t d
  have mul : P m (t+d) = P m t * 3^a := by unfold P;rw [A,Nat.pow_add]
  have mulQ : Q x (t+d) = 2^d * Q x t := by unfold Q;rw [Nat.pow_add,←eq];ac_rfl
  obtain ⟨l,u⟩ := travel o t d
  rw [mul,mulQ,Nat.mul_assoc] at l u
  have hp : 0<P m t := Nat.pow_pos (by decide)
  have hq : 0<Q x t := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (o.positive t)
  have v := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left l hp) hq
  have w := Nat.le_of_mul_le_mul_left u hp
  rw [Nat.mul_add] at w
  have p := gap d a hd dr (by omega) v
  have z : (2^d-3^a)*Q x t ≤ 3^a*(3*d*P m t) := by rw [Nat.sub_mul];omega
  have g := Nat.le_trans (Nat.mul_le_mul_right (Q x t) p)
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left G z)
  rw [show G*(3^a*(3*d*P m t)) = 3^a*(3*d*G*P m t) by ac_rfl] at g
  have f := Nat.le_trans g (Nat.mul_le_mul_right _ v)
  have a1 := Nat.le_of_mul_le_mul_left f (Nat.pow_pos (by decide))
  have a2 := Nat.mul_le_mul_right (x t) (o.lo t)
  have a3 := Nat.mul_le_mul_right G (Nat.mul_le_mul_left 3 dr)
  have a4 := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt a3 large) hp
  unfold Q at a1
  rw [Nat.mul_assoc] at a1
  rw [Nat.mul_comm (x t) (P m t)] at a4
  omega

def diff (m : S) (t i : Nat) := m (t+i)-m t
def score (m : S) (t : Nat) : Nat → Nat
| 0 => 0
| i+1 => score m t i + diff m t (i+1)

theorem weight {b e x m : S} (o : Orbit b e x m) (t i : Nat) :
    P m (t+i) = P m t*3^diff m t i := by
  unfold P diff
  rw [←Nat.pow_add,Nat.add_sub_of_le (o.mono _ _ (by omega))]
theorem scoreBound {b e x m : S} (o : Orbit b e x m) (t i : Nat) : score m t i ≤ i*i := by
  induction i with
  | zero => simp [score]
  | succ i ih =>
    have := o.pace t (i+1)
    rw [score,Nat.succ_mul,Nat.mul_succ];unfold diff;omega

theorem sorted {b e x m : S} (o : Orbit b e x m) {t s : Nat}
    (p : 2^t * P m s ≤ 2^s * P m t) (i : Nat) : diff m t i ≤ diff m s i := by
  apply Classical.byContradiction; intro ne
  have a := Nat.mul_le_mul_left (P m s) (o.lo (t+i))
  rw [weight o,Nat.pow_add] at a
  have w : P m s*(2^t*2^i) ≤ P m t*2^(s+i) := by
    rw [Nat.pow_add]
    calc
      _ = 2^i*(2^t*P m s) := by ac_rfl
      _ ≤ 2^i*(2^s*P m t) := Nat.mul_le_mul_left _ p
      _ = _ := by ac_rfl
  have c := Nat.mul_lt_mul_of_pos_left (o.hi (s+i)) (show 0<P m t from Nat.pow_pos (by decide))
  rw [weight o] at c
  have g := Nat.lt_of_le_of_lt (Nat.le_trans a w) c
  have f := Nat.pow_le_pow_right (n:=3) (by decide) (show diff m s i+1 ≤ diff m t i by omega)
  have u := Nat.mul_le_mul_left (P m s*P m t) f
  rw [Nat.pow_succ,show P m s*P m t*(3^diff m s i*3) = P m t*(3*(P m s*3^diff m s i)) by ac_rfl,Nat.mul_assoc (P m s) (P m t) _] at u
  exact Nat.not_le_of_gt g u
theorem equalDiff {m : S} {t s : Nat} (p : ∀ i, diff m t i ≤ diff m s i)
    (l : Nat) : score m t l ≤ score m s l ∧
    (score m t l = score m s l → ∀ i, i≤l → diff m t i = diff m s i) := by
  induction l with
  | zero =>
    refine ⟨Nat.le_refl _,fun z i hi => ?_⟩
    simp [show i=0 by omega,diff]
  | succ l ih =>
    rw [score,score]
    have := p (l+1)
    refine ⟨by omega,fun z i hi => ?_⟩
    by_cases h : i=l+1
    · rw [h];omega
    · exact ih.2 (by omega) i (by omega)

theorem schedule {b e x m : S} (o : Orbit b e x m) {t s l : Nat}
    (h : score m t l = score m s l) : atEq b t s l := by
  have g : ∀ i, i≤l → diff m t i = diff m s i := by
    rcases Nat.le_total (2^t*P m s) (2^s*P m t) with p|p
    · exact (equalDiff (sorted o p) l).2 h
    · exact fun i hi => ((equalDiff (sorted o p) l).2 h.symm i hi).symm
  have rel (j : Nat) : 3^diff m j 0 = 1 := by simp [diff]
  have a (j i : Nat) : 3^diff m j i * b (j+i) = 3^diff m j (i+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<P m j from Nat.pow_pos (by decide))
    rw [←Nat.mul_assoc,←weight o,←weight o,o.rad,Nat.add_assoc]
  intro i hi
  have f := a t i
  rw [g i (by omega),g (i+1) hi,←a s i] at f
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) f

theorem block {b e x m : S} (o : Orbit b e x m)
    (B k N t G : Nat) (hk : 0<k) (room : 2*(2^(k+k)*(B*k*(B*k)+1)) ≤ N)
    (gap : Sep (N*(B*k)) G)
    (big : ∀ i, t ≤ i → i < t+N*(B*k) → 3*(N*(B*k))*G < x i)
    (short : 2+2*(t+N*(B*k)) < 2^(B*k)) (positiveB : 0<B) :
    N*k ≤ 2*(B*count e t (N*(B*k))) := by
  let s := fun i => t+i*(B*k)
  have st (i j : Nat) (h : i<j) : s i < s j :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos positiveB hk)) _
  have a : s 0 = t := by simp [s]
  have ne (i j : Nat) (u : i<j) (v : j<N) : x (s i) ≠ x (s j) := by
    have c := st i j u
    have d := st j N v
    have z : t ≤ s i := Nat.le_add_right _ _
    change s j < t+N*(B*k) at d
    obtain ⟨w,p⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt c)
    rw [p]
    exact noReturn o gap _ _ (by omega) (by omega) (big (s i) z (by omega))
  have sm (i : Nat) (hi : i<N) : x (s i) < 2^(B*k) := by
    have z := (bounds o (s i)).2
    have d := st i N hi
    change s i < t+N*(B*k) at d
    omega
  have q := density o.toRun B k N _ hk room s (fun i => score m (s i) (B*k))
    (fun i _ => Nat.lt_succ_of_le (scoreBound o _ _)) (fun _ _ _ _ => schedule o) ne sm
    (by intro i;unfold s;rw [Nat.succ_mul,Nat.add_assoc])
  rwa [a] at q
