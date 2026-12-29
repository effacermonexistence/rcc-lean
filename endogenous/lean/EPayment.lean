import EOriginCost
namespace RCC17.Cost
open RCC16
open RCC14.Deadline (oddFan)

def bare : Stream := fun _ => 0
def front (b : Nat) : Stream := fun t => if t=0 then 0 else b

theorem prepay (g : Stream) (mo : Mono g) (H t n : Nat) (h : t+n=H) :
    need bare t n ≤ 2^(g H-g t)*need g t n := by
  induction n generalizing t with
  | zero => simp [need]; exact Nat.two_pow_pos _
  | succ n ih =>
    obtain ⟨v,cap,p⟩ := (least g t (n+1) _).mpr (Nat.le_refl _)
    have x := Nat.le_trans (ih (t+1) (by omega)) (Nat.mul_le_mul_left _ ((least _ _ _ _).mp p))
    apply (least _ _ _ _).mp
    refine ⟨_,?_,(least _ _ _ _).mpr x⟩
    have d := Nat.mul_le_mul_left (2^(g H-g (t+1))) cap
    have a := mo t (t+1) (by omega)
    have b := mo (t+1) H (by omega)
    have e : 2^(g H-g t) = 2^(g H-g (t+1))*2^(g (t+1)-g t) := by
      rw [←Nat.pow_add];congr 1;omega
    rw [e,show radix bare t=2 by simp [bare,radix]]
    unfold radix at d
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using d

theorem paidTail (b t n : Nat) (pos : 0<t) :
    need (front b) t n = need bare t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [need,need,ih _ (by omega)]
    simp [radix,front,bare,Nat.ne_of_gt pos]

theorem allFirst (b k h : Nat) (p : 0<k) :
    messages (front b) h ≤ k ↔ messages bare h ≤ 2^b*k := by
  cases h with
  | zero => exact iff_of_true p (Nat.mul_pos (Nat.two_pow_pos _) p)
  | succ h =>
    unfold messages
    rw [←least,←least,Fits,Fits]
    have r : radix (front b) 0 * k = radix bare 0 * (2^b*k) := by
      simp [front,bare,radix,Nat.mul_assoc]
    simp only [r,least,paidTail b 1 h (by decide)]

theorem optimal (b k h : Nat) (p : 0<k) :
    (∃ g : Stream, Mono g ∧ g 0=0 ∧ g h ≤ b ∧ messages g h ≤ k) ↔
    messages bare h ≤ 2^b*k := by
  constructor
  · rintro ⟨g,m,z,l,t⟩
    have e := prepay g m h 0 h (by omega)
    rw [z,Nat.sub_zero] at e
    exact Nat.le_trans e (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l) t)
  · intro h0
    exact ⟨front b,fun i j le => by unfold front;split <;> split <;> omega,rfl,
      by unfold front;split <;> omega,(allFirst _ _ _ p).mpr h0⟩

theorem timingMatters :
    messages (front 2) 8 = 1 ∧ messages (fun i => if i<8 then 0 else 2) 8 = 2 := by decide

theorem ample (h : Nat) : messages id h ≤ 1 := by
  have a (t n) : Fits id t n 1 := by
    induction n generalizing t with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      exact ⟨1,by simp [oddFan,radix,Nat.add_sub_cancel_left];split <;> decide,ih _⟩
  exact (least _ _ _ _).mp (a 0 h)

theorem stored : Delivery id id id 1 1 (fun _ => True) := by
  apply (infiniteLaw _ _ _ _ _ (fun x => ⟨x,rfl⟩)).mpr
  exact ⟨(oneHint _ _).mpr (fun _ _ e => e),ample⟩

def alt : Path := fun i =>
  if e : 1 < oddFan i then ⟨1,e⟩ else blank i

theorem differs : alt ≠ blank := by
  intro eq
  have x := congrArg Fin.val (congrFun eq 1)
  exact (by decide : (alt 1).val ≠ (blank 1).val) x

theorem emptySource (g : Stream) (k : Nat) :
    ¬ Delivery (fun _ : Path => ()) id g 1 k (fun _ => True) := by
  intro h
  exact differs ((oneHint _ _).mp ((infiniteLaw _ _ _ _ _ (fun x => ⟨x,rfl⟩)).mp h).1
    alt blank rfl)

theorem noFixedSupplement (rate : Rate) (k b : Nat) :
    ¬∀ h, ∃ g : Stream, Mono g ∧ g 0=0 ∧ g h ≤ b ∧ messages g h ≤ k := by
  intro h
  obtain ⟨c,_,p⟩ := linear rate
  let n := c*(2^b*k)
  have pos : 0<k := by
    obtain ⟨_,_,_,_,z⟩ := h 0
    exact z
  have f := (optimal b k n pos).mp (h n)
  unfold messages bare at f
  rw [ordinary] at f
  exact Nat.not_succ_le_self _ (Nat.le_trans (p n).2 (Nat.mul_le_mul_left _ f))
end RCC17.Cost

#print axioms RCC17.Cost.prepay
#print axioms RCC17.Cost.paidTail
#print axioms RCC17.Cost.allFirst
#print axioms RCC17.Cost.optimal
#print axioms RCC17.Cost.timingMatters
#print axioms RCC17.Cost.ample
#print axioms RCC17.Cost.stored
#print axioms RCC17.Cost.differs
#print axioms RCC17.Cost.emptySource
#print axioms RCC17.Cost.noFixedSupplement
