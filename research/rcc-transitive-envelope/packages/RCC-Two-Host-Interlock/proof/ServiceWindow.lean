import Trip
/- A service unit is progress towards a durable cut, not a heartbeat.
Service can move among cells. No independence or fixed fault identity.
All counts run from zero, with D opportunities strictly before sample D. -/
namespace WindowCut
abbrev Row := Nat → Nat
abbrev Matrix := Nat → Row

def mass (g : Row) : Nat → Nat
  | 0 => 0
  | n+1 => mass g n+g n

theorem additive (g h : Row) (n : Nat) :
    mass (fun i => g i+h i) n = mass g n+mass h n := by
  induction n with
  | zero => rfl
  | succ n a => simp only [mass,a];omega

theorem constMass (a n : Nat) : mass (fun _ => a) n=n*a := by
  induction n with
  | zero => simp [mass]
  | succ n h => rw [mass,h,Nat.succ_mul]

theorem mono {g h : Row} {n : Nat} (a : ∀ i, i<n → g i≤h i) : mass g n≤mass h n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n h =>
    rw [mass,mass]
    exact Nat.add_le_add (h (fun i j => a i (by omega))) (a n (by omega))

theorem swap (x : Matrix) (d n : Nat) :
    mass (fun i => mass (fun t => x t i) d) n=mass (fun t => mass (x t) n) d := by
  induction d with
  | zero => simp [mass,constMass]
  | succ d h =>
    simp only [mass]
    rw [additive,h]

theorem shift (g : Row) (n : Nat) :
    mass (fun t => g (t+1)) n+g 0 = mass g n+g n := by
  induction n with
  | zero => rfl
  | succ n h => rw [mass,mass];omega

theorem strip (s d : Nat) (hd : 0<d) :
    mass (fun j => (s+j)/d) d = s := by
  induction s with
  | zero =>
    have b := mono (g:=fun j => (0+j)/d) (h:=fun _ => 0) (n:=d)
      (fun j hj => by simp [Nat.div_eq_of_lt hj])
    simpa [constMass] using b
  | succ s h =>
    have u := shift (fun j => (s+j)/d) d
    simp only [h,Nat.add_zero,Nat.add_div_right s hd] at u
    have e : (fun j => (s+1+j)/d)=(fun j => (s+(j+1))/d) :=
      funext fun j => by rw [show s+1+j=s+(j+1) by omega]
    rw [e];omega

def slack (l : Row) (d i : Nat) := min d (l i-1)
def carry (l : Row) (d i : Nat) := mass (slack l d) i
def quotient (l : Row) (d t i : Nat) := (carry l d i+t)/d
def rotate (l : Row) (d : Nat) : Matrix :=
  fun t i => quotient l d t (i+1) - quotient l d t i

theorem quotientStep (l : Row) (d t i : Nat) (hd : 0<d) :
    quotient l d t i≤quotient l d t (i+1) ∧
    quotient l d t (i+1)≤quotient l d t i+1 := by
  have u : carry l d (i+1)=carry l d i+slack l d i := rfl
  have v : slack l d i≤d := Nat.min_le_left _ _
  unfold quotient
  rw [u]
  have m : ∀ x y : Nat, x≤y → x/d≤y/d := by
    intro x y w; apply (Nat.le_div_iff_mul_le hd).mpr
    exact Nat.le_trans (Nat.div_mul_le_self _ _) w
  constructor
  · apply m;omega
  rw [← Nat.add_div_right (carry l d i+t) hd];apply m;omega

theorem column (l : Row) (d i : Nat) (hd : 0<d) :
    mass (fun t => rotate l d t i) d=slack l d i := by
  have a := additive (fun t => quotient l d t i) (fun t => rotate l d t i) d
  have b : (fun t => quotient l d t i+rotate l d t i)=(fun t => quotient l d t (i+1)) :=
    funext fun t => Nat.add_sub_of_le (quotientStep l d t i hd).1
  rw [b] at a
  unfold quotient at a
  rw [strip _ _ hd,strip _ _ hd] at a
  exact Nat.add_left_cancel (show carry l d i+mass (fun t => rotate l d t i) d =
    carry l d i+slack l d i from a.symm)

theorem row (l : Row) (d t n : Nat) (ht : t<d) :
    mass (rotate l d t) n=quotient l d t n := by
  induction n with
  | zero => simp [quotient,carry,mass,Nat.div_eq_of_lt ht]
  | succ i h =>
    rw [mass,h];exact Nat.add_sub_of_le (quotientStep l d t i (by omega)).1

def available (n k d : Nat) (x : Matrix) :=
  (∀ t, t<d → k≤mass (x t) n) ∧ (∀ t i, t<d → i<n → x t i≤1)
def opens (n d : Nat) (l : Row) (x : Matrix) :=
  ∀ i, i<n → mass (fun t => x t i) d < l i

-- Construct a schedule with enough service but no cell ever tripped by D.
theorem exactEscape (n k d : Nat) (l : Row) (hd : 0<d)
    (pos : ∀ i, i<n → 0<l i) :
    (∃ x, available n k d x ∧ opens n d l x) ↔ d*k≤carry l d n := by
  constructor
  · rintro ⟨x,⟨a,b⟩,op⟩
    have floor := mono (g:=fun _ => k) (h:=fun t => mass (x t) n) (n:=d) a
    rw [constMass,← swap] at floor
    refine Nat.le_trans floor (mono ?_)
    intro i hi
    have z := mono (g:=fun t => x t i) (h:=fun _ => 1) (n:=d) (fun t q => b t i q hi)
    rw [constMass,Nat.mul_one] at z
    have q := op i hi
    change _≤min d (l i-1);omega
  intro floor
  refine ⟨rotate l d,⟨?_,?_⟩,?_⟩
  · intro t ht;rw [row l d t n ht];unfold quotient
    apply (Nat.le_div_iff_mul_le hd).mpr;rw [Nat.mul_comm];omega
  · intro t i _ _
    unfold rotate
    have z := (quotientStep l d t i hd).2;omega
  · intro i hi
    rw [column _ _ _ hd];unfold slack;have := pos i hi;omega

theorem exactCut (n k d : Nat) (l : Row) (hd : 0<d) (pos : ∀ i, i<n → 0<l i) :
    (∀ x, available n k d x → ¬opens n d l x) ↔ carry l d n<d*k := by
  rw [← Nat.not_le,← exactEscape n k d l hd pos];simp

end WindowCut
