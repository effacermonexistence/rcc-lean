import Cuts
namespace Challenge.Block
open Challenge.Cuts
open RCC17 (Path)
open RCC16 (Stream Mono)
open RCC14.Deadline (oddFan)
def A (d : Stream) (k : Nat) (x : Path) : Nat → Nat
  | 0 => 0
  | i+1 => A d k x i * W d i (i+1) + (x i).val * slots d k (i+1)
def box (l u q : Nat) := l ≤ q ∧ q < l+u
def matchAt (x y : Path) (b : Nat) := ∀ j,j<b → x j = y j
def peak (d k x i) := A d k x i * W d i (i+1) + oddFan i * slots d k (i+1)
variable {d : Stream} {k a b h i q j : Nat} {x y : Path}
theorem upper (d k x i) :
    A d k x (i+1)+slots d k (i+1) ≤ peak d k x i := by
  unfold peak
  rw [A,Nat.add_assoc,←Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (x i).isLt) _
theorem ceiling (d k x i) : peak d k x i ≤ (A d k x i+slots d k i)*W d i (i+1) := by
  unfold peak
  rw [Nat.add_mul,Nat.mul_comm (slots d k i)]
  exact Nat.add_le_add_left (fit d k i) _
theorem lo (d k x i) : A d k x i*W d i (i+1) ≤ A d k x (i+1) := by
  rw [A]; exact Nat.le_add_right .. 
theorem contain (md : Mono d) (l : i≤b) (k : Nat) (x : Path) :
    A d k x i*W d i b ≤ A d k x b ∧
    A d k x b+slots d k b ≤ (A d k x i+slots d k i)*W d i b := by
  induction b with
  | zero => have : i=0 := by omega
            simp [this,W]
  | succ b ih =>
    by_cases e : i=b+1
    · simp [e,W]
    have u : i≤b := by omega
    rw [parts md u (Nat.le_succ _),←Nat.mul_assoc,←Nat.mul_assoc]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (ih u).1) (lo ..),
      Nat.le_trans (upper ..) (Nat.le_trans (ceiling ..) (Nat.mul_le_mul_right _ (ih u).2))⟩
theorem takeBox {L U m : Nat} (p : 0<m) (l : L*m ≤ q) (r : q < (L+U)*m) :
    box L U (q/m) := ⟨(Nat.le_div_iff_mul_le p).mpr l,(Nat.div_lt_iff_lt_mul p).mpr r⟩
theorem ancestor (md : Mono d) (l : i≤b) (f : box (A d k x b) (slots d k b) q) :
    box (A d k x i) (slots d k i) (q/W d i b) :=
  takeBox (pos ..) (Nat.le_trans (contain md l k x).1 f.1)
    (Nat.lt_of_lt_of_le f.2 (contain md l k x).2)
theorem locate (md : Mono d) (f : box (A d k x i) (slots d k i) q)
    (g : box (A d k y i) (slots d k i) q) :
    matchAt x y i ∧ A d k x i=A d k y i := by
  induction i generalizing q with
  | zero => exact ⟨fun _ e => by omega,rfl⟩
  | succ i ih =>
    obtain ⟨h,u⟩ := ih (ancestor md (Nat.le_succ _) f) (ancestor md (Nat.le_succ _) g)
    have v : x i=y i := by
      apply Fin.ext
      unfold box at f g
      rw [A,u] at f
      rw [A] at g
      rcases Nat.lt_trichotomy (x i).val (y i).val with a|a|a
      · have e := Nat.mul_le_mul_right (slots d k (i+1)) a
        rw [Nat.succ_mul] at e;omega
      · exact a
      · have e := Nat.mul_le_mul_right (slots d k (i+1)) a
        rw [Nat.succ_mul] at e;omega
    refine ⟨?_,by rw [A,A,u,v]⟩
    intro j l
    by_cases e : i=j
    · exact e ▸ v
    exact h j (by omega)
theorem oneCross {l r u w m n : Nat} (p : 0<w) (l₁ : l≤m) (r₁ : m+u≤r)
    (l₂ : l≤n) (r₂ : n+u≤r) (thin : r≤l+w)
    (s : (m/w+1)*w < m+u) (t : (n/w+1)*w < n+u) :
    ∃ v, box m u v ∧ box n u v := by
  have one (a b : Nat) (a₁ : l≤a) (b₂ : b+u≤r)
      (b₃ : (b/w+1)*w < b+u) : b/w≤a/w := by
    apply Nat.le_of_not_lt
    intro bad
    have e := Nat.mul_le_mul_right w bad
    rw [Nat.succ_mul] at b₃ e
    have : a < (a/w+1)*w := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul] at this;omega
  have eq := Nat.le_antisymm (one n m l₂ r₁ s) (one m n l₁ r₂ t)
  have low (a : Nat) : a < (a/w+1)*w :=
    (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  exact ⟨_,⟨Nat.le_of_lt (low m),s⟩,by rw [eq];exact ⟨Nat.le_of_lt (low n),t⟩⟩

def cross (d k a b x) := (A d k x b / W d a b+1)*W d a b < A d k x b + slots d k b
def mark (d k h b x) := peak d k x h * W d (h+1) b
def start (d k a h b x) :=
  if _ : (A d k x b / W d a b+1)*W d a b < A d k x b + slots d k b then
    mark d k h b x else A d k x b
theorem marked (p : cross d k a b x) :
    start d k a h b x = mark d k h b x := if_pos p
theorem standard (p : ¬cross d k a b x) :
    start d k a h b x = A d k x b := if_neg p
theorem fixed (md : Mono d) (c : Cut d k a h b)
    (f : box (start d k a h b x) (slots d k b) q) :
    q / W d a b = start d k a h b x / W d a b := by
  by_cases e : cross d k a b x
  · rw [marked e] at f ⊢
    have eq : W d a b=W d (h+1) b*W d a (h+1) := by
      rw [Nat.mul_comm];exact parts md (by have := c.left;omega) c.right
    rw [eq,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
    have t : q / W d (h+1) b=peak d k x h := by
      apply Nat.le_antisymm
      · apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul (pos ..), Nat.succ_mul]
        exact Nat.lt_of_lt_of_le f.2 (Nat.add_le_add_left c.last _)
      · exact (Nat.le_div_iff_mul_le (pos ..)).mpr f.1
    unfold mark
    rw [t,Nat.mul_div_cancel _ (pos ..)]
  · rw [standard e] at f ⊢
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (pos ..)]
      exact Nat.lt_of_lt_of_le f.2 (Nat.le_of_not_lt e)
    exact (Nat.le_div_iff_mul_le (pos ..)).mpr (Nat.le_trans (Nat.div_mul_le_self ..) f.1)
theorem bucket (md : Mono d) (c : Cut d k a h b)
    (f : box (start d k a h b x) (slots d k b) q) :
    box (A d k x h) (slots d k h) (q/W d h b) := by
  by_cases e : cross d k a b x
  · rw [marked e] at f
    apply takeBox (pos ..)
    · rw [parts md (Nat.le_succ _) c.right,←Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) f.1
    · rw [parts md (Nat.le_succ _) c.right,←Nat.mul_assoc]
      have tight : peak d k x h+1 ≤ (A d k x h+slots d k h)*W d h (h+1) := by
        unfold peak;rw [Nat.add_mul,Nat.mul_comm (slots d k h)]
        have := c.hole
        unfold gap at this
        omega
      have t := Nat.mul_le_mul_right (W d (h+1) b) tight
      rw [Nat.succ_mul] at t
      exact Nat.lt_of_lt_of_le f.2 (Nat.le_trans (Nat.add_le_add_left c.last _) t)
  · rw [standard e] at f
    exact ancestor md (by have := c.right;omega) f
theorem compose (md : Mono d) (l : i≤j) (r : j≤b) (q) :
    q/W d i b = q/W d j b/W d i j := by
  rw [parts md l r,Nat.mul_comm,Nat.div_div_eq_div_mul]
theorem received (md : Mono d) (c : Cut d k a h b)
    (f : box (start d k a h b x) (slots d k b) q) (l : i≤h) :
    box (A d k x i) (slots d k i) (q/W d i b) := by
  rw [compose md l (by have := c.right;omega)]
  exact ancestor md l (bucket md c f)
theorem detect (md : Mono d) (c : Cut d k a h b)
    (f : box (start d k a h b x) (slots d k b) q) :
    cross d k a b x ↔ peak d k x h ≤ q/W d (h+1) b := by
  constructor
  · intro e
    rw [marked e] at f
    exact (Nat.le_div_iff_mul_le (pos ..)).mpr f.1
  · intro e
    apply Classical.byContradiction
    intro bad
    rw [standard bad] at f
    exact Nat.not_lt_of_le e (Nat.lt_of_lt_of_le (ancestor md c.right f).2 (upper ..))
theorem unique (md : Mono d) (c : Cut d k a h b) (e : A d k x h=A d k y h)
    (sx : cross d k a b x) (sy : cross d k a b y) :
    matchAt x y b ∧ A d k x b=A d k y b := by
  have s : h≤b := by have := c.right; omega
  have v := contain md s k x
  rw [e] at v
  have w := contain md s k y
  have upper : (A d k y h+slots d k h)*W d h b ≤ A d k y h*W d h b + W d a b := by
    rw [Nat.add_mul,parts md c.left s]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ c.first) _
  obtain ⟨_,f,g⟩ := oneCross (pos ..) v.1 v.2 w.1 w.2 upper sx sy
  exact locate md f g
theorem timely {p : Nat} (md : Mono d) (c : Cut d k a h b)
    (f : box (start d k a h b x) (slots d k b) q)
    (g : box (start d k a h b y) (slots d k b) p)
    (le : i≤b) (eq : q/W d i b = p/W d i b) : matchAt x y i := by
  by_cases l : i≤h
  · have gx := received md c f l
    rw [eq] at gx
    exact (locate md gx (received md c g l)).1
  have v := bucket md c f
  rw [compose md (show h≤i by omega) le,eq,←compose md (show h≤i by omega) le] at v
  have e := (locate md v (bucket md c g)).2
  have z := detect md c f
  have pe : peak d k x h=peak d k y h := by unfold peak;rw [e]
  rw [pe,compose md (show h+1≤i by omega) le,eq,←compose md (show h+1≤i by omega) le,
    ←detect md c g] at z
  by_cases sx : cross d k a b x
  · exact fun j t => (unique md c e sx (z.mp sx)).1 j (by omega)
  rw [standard sx] at f
  rw [standard (fun t => sx (z.mpr t))] at g
  have v' := ancestor md le f
  rw [eq] at v'
  exact (locate md v' (ancestor md le g)).1

end Challenge.Block

#print axioms Challenge.Block.upper
#print axioms Challenge.Block.ceiling
#print axioms Challenge.Block.lo
#print axioms Challenge.Block.contain
#print axioms Challenge.Block.takeBox
#print axioms Challenge.Block.ancestor
#print axioms Challenge.Block.locate
#print axioms Challenge.Block.oneCross
#print axioms Challenge.Block.marked
#print axioms Challenge.Block.standard
#print axioms Challenge.Block.fixed
#print axioms Challenge.Block.bucket
#print axioms Challenge.Block.compose
#print axioms Challenge.Block.received
#print axioms Challenge.Block.detect
#print axioms Challenge.Block.unique
#print axioms Challenge.Block.timely
