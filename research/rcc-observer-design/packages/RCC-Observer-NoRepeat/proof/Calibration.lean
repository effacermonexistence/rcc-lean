import Deadline
namespace Arrow
variable {n s u a b : Nat}

-- One fixed offset per run, not an independently jumping clock.
-- The sign of a clock discrepancy may differ between candidate histories.
def band (s u : Nat) : Menu := fun a => s-u≤a ∧ a≤s+u
def usable (n s u : Nat) := u<s ∧ 2*(s+u)<n
def robust (n s u L e h : Nat) := possible n (band s u) (band s u) L e h
def margin (n s u k : Nat) :=
  min (if k=0 then s-u else 2*(s-u)) (n-2*(s+u))
def bill (n s u e : Nat) := (e+1)*n-margin n s u e

theorem splitBand (v : usable n s u) (aa : band s u a) (bb : band s u b) :
    Split n a b := by
  unfold usable at v
  unfold band at aa bb
  constructor <;> omega

theorem leastCut (v : usable n s u) (k : Nat) :
    (∀ a b, band s u a → band s u b → margin n s u k ≤ cut n a b k) ∧
    ∃ a, band s u a ∧ margin n s u k = cut n a a k := by
  unfold usable at v
  constructor
  · intro i j a b
    unfold band at a b
    unfold margin cut cleanCut matched gap
    split <;> omega
  have both : band s u (s-u) ∧ band s u (s+u) := by unfold band;omega
  by_cases m : (if k=0 then s-u else 2*(s-u)) ≤ n-2*(s+u)
  · refine ⟨s-u,both.1,?_⟩
    unfold margin cut cleanCut matched gap
    by_cases z : k=0 <;> simp only [z,if_pos,if_neg,if_true,if_false] at * <;> omega
  refine ⟨s+u,both.2,?_⟩
  unfold margin cut cleanCut matched gap
  by_cases z : k=0 <;> simp only [z,if_pos,if_neg,if_true,if_false] at * <;> omega

theorem goodBill (v : usable n s u) (L e : Nat) :
    robust n s u L e 0 ↔ bill n s u e ≤ L := by
  have h : 0<n := by unfold usable at v;omega
  obtain ⟨low,i,mem,witness⟩ := leastCut v e
  unfold robust bill
  rw [deadlineIff _ _ h (fun _ _ => splitBand v)]
  constructor
  · intro ok
    have p := ok i i mem mem
    rw [Nat.add_zero,errors,←witness] at p
    exact p
  intro ok a b l r
  rw [Nat.add_zero,errors]
  exact Nat.le_trans (Nat.sub_le_sub_left (low a b l r) _) ok

theorem collision (A B : Menu) (p : 0<n) (ha : A a) (hb : B b)
    (hb' : b<n) (same : a+b=0 ∨ a+b=n) (L e h : Nat) :
    ¬possible n A B L e h := by
  have ab : add n b a=0 := by
    unfold add
    rcases same with z|z
    · rw [show b+a=0 by omega,Nat.mod_eq_of_lt p]
    rw [show b+a=n by omega,Nat.mod_self]
  have eq : pos n a b=neg n b 0 := by
    unfold pos neg
    rw [ab,add,Nat.zero_add,Nat.mod_eq_of_lt hb']
  intro yes
  have bad := (correctIff ..).mp yes _ _ ⟨a,b,ha,hb',rfl⟩ ⟨b,0,hb,p,rfl⟩
  have zero (t : Bits) (i : Nat) : Nine.Sep.dist t t i=0 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [Nine.Sep.dist,ih,Nine.Sep.err]
  rw [eq,distance,zero] at bad
  omega

theorem blindBand (p : 0<n) (short : 2*s≤n) (v : ¬usable n s u)
    (L e h : Nat) : ¬robust n s u L e h := by
  unfold usable at v
  by_cases z : s≤u
  · have q : band s u 0 := by unfold band;omega
    exact collision _ _ p q q p (.inl rfl) L e h
  have k : band s u (n/2) := by unfold band;omega
  have l : band s u (n-n/2) := by unfold band;omega
  exact collision _ _ p k l (by omega) (.inr (by omega)) L e h

theorem robustIff (p : 0<n) (short : 2*s≤n) (L e : Nat) :
    robust n s u L e 0 ↔ usable n s u ∧ bill n s u e ≤ L := by
  by_cases v : usable n s u
  · rw [goodBill v];simp [v]
  exact ⟨fun w => False.elim (blindBand p short v _ _ _ w),fun w => False.elim (v w.1)⟩

-- The zero-offset instance refers to actual automaton outputs.
theorem transfer (g : 3≤n) (short : 2*s≤n) (L e : Nat) :
    genuine n s L e 0 ↔ usable n s 0 ∧ bill n s 0 e ≤ L := by
  have same : band s 0=named s := by funext a; apply propext;unfold band named;omega
  have k := robustIff (u:=0) (by omega : 0<n) short L e
  rw [robust,same] at k
  rw [sensorBridge g (by omega),k]
end Arrow
