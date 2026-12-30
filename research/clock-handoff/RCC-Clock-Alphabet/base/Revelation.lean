import Codebook
/- One hot lane per world. A tick permits one service pulse;
   a fork reveals one fresh bit before any action below it.
   The finite tree is fixed independently of the decisions.
   There is no observation of progress or completion. -/
namespace Reveal
inductive Tree (I : Type) where
  | tip (i : I)
  | tick (t : Tree I)
  | fork (s t : Tree I)

namespace Tree
variable {I : Type}
def occ (i : I) [DecidableEq I] : Tree I → Nat
  | .tip j => if j=i then 1 else 0
  | .tick t => occ i t
  | .fork s t => occ i s + occ i t
def simple [DecidableEq I] (t : Tree I) := ∀ i,t.occ i≤1
def room : Tree I → Nat
  | .tip _ => 0
  | .tick t => t.room+1
  | .fork s t => min s.room t.room
def trim (k : Nat) (n : I → Nat) := fun i => n i-k
def drop : Tree I → Nat → Tree I
  | .tip i,_ => .tip i
  | .fork s t,k => .fork (s.drop k) (t.drop k)
  | .tick t,0 => .tick t
  | .tick t,k+1 => t.drop k
def debt : Tree I → (I → Nat) → Nat
  | .tip i,n => n i
  | .fork s t,n => s.debt n+t.debt n
  | .tick t,n => t.debt n-1
-- n stores a potential residual per lane. An empty lane saturates;
-- a pulse cannot create new work.
variable [DecidableEq I]
def give (i : I) (n : I → Nat) := fun j => if j=i then n j-1 else n j
def wins : Tree I → (I → Nat) → Nat → Prop
  | .tip i,n,_ => n i=0
  | .fork s t,n,h => s.wins n h ∧ t.wins n h
  | .tick t,n,h => (∃ i,t.wins (give i n) h) ∨
                    (0<h ∧ t.wins (trim 1 n) (h-1))

-- Moving one shared pulse forward displaces a private pulse. Replace
-- the first later shared pulse by the displaced private one, separately
-- on each continuation. The decision before a fork is still common.
theorem swap (t : Tree I) (n : I → Nat) (i : I) (h : Nat) :
    t.wins (give i n) (h+1) → t.wins (trim 1 n) h := by
  induction t generalizing n with
  | tip j =>
    simp only [wins,give,trim]
    split <;> omega
  | fork s t a b =>
    simp only [wins]
    exact fun w => ⟨a _ w.1,b _ w.2⟩
  | tick t ih =>
    have commute (j : I) : give j (give i n)=give i (give j n) := by
      funext k
      unfold give; split <;> split <;> simp_all
    have push (j : I) : trim 1 (give j n)=give j (trim 1 n) := by
      funext k;by_cases e : k=j <;> simp [give,trim,e]
    rw [wins,wins]
    rintro (⟨j,a⟩|⟨_,a⟩)
    · rw [commute] at a
      exact .inl ⟨j,by rw [←push];exact ih _ a⟩
    rw [push] at a
    exact .inl ⟨i,a⟩

theorem leading (t : Tree I) (n h) :
    (tick t).wins n (h+1) ↔ t.wins (trim 1 n) h := by
  rw [wins]
  constructor
  · rintro (⟨i,k⟩|⟨_,k⟩)
    · exact swap t n i h k
    exact k
  exact fun k => .inr ⟨Nat.zero_lt_succ _,k⟩

omit [DecidableEq I] in
theorem dropZero (t : Tree I) : t.drop 0=t := by
  induction t <;> simp_all [drop]

theorem normalize (t : Tree I) (n h) (u : h≤t.room) :
    t.wins n h ↔ (t.drop h).wins (trim h n) 0 := by
  induction t generalizing n h with
  | tip i =>
    change h≤0 at u
    simp [show h=0 by omega,wins,drop,trim]
  | fork s t a b =>
    rw [room] at u
    rw [wins,drop,wins,a n h (by omega),b n h (by omega)]
  | tick t ih =>
    cases h with
    | zero =>
      rw [dropZero,show trim 0 n=n by funext i;simp [trim]]
    | succ h =>
      rw [room] at u
      have e : trim h (trim 1 n)=trim (h+1) n := by funext i;unfold trim;omega
      rw [leading,drop,ih _ h (by omega),e]

theorem dropOcc (t : Tree I) (h : Nat) (i : I) : (t.drop h).occ i=t.occ i := by
  induction t generalizing h with
  | tip _ => rfl
  | fork s t a b => rw [drop,occ,a,b,occ]
  | tick t ih =>
    cases h with
    | zero => rfl
    | succ h => exact ih h

theorem duration (t : Tree I) (n : I → Nat) (b h)
    (k : ∀ i,b≤n i) (w : t.wins n h) : b≤t.room := by
  induction t generalizing n b h with
  | tip i =>
    rw [wins] at w;rw [room];have := k i;omega
  | fork s t a c =>
    rw [wins] at w; rw [room]
    exact Nat.le_min.mpr ⟨a _ _ _ k w.1,c _ _ _ k w.2⟩
  | tick t ih =>
    rw [wins] at w;rw [room]
    rcases w with ⟨i,s⟩|⟨_,s⟩
    · have := ih _ (b-1) _ (by intro x;have := k x;unfold give;split <;> omega) s
      omega
    have := ih _ (b-1) _ (by intro x;have := k x;unfold trim;omega) s
    omega

theorem more (t : Tree I) (n : I → Nat) (h k : Nat) (a : h≤k)
    (w : t.wins n h) : t.wins n k := by
  induction t generalizing n h k with
  | tip i => exact w
  | fork s t f g => exact ⟨f _ _ _ a w.1,g _ _ _ a w.2⟩
  | tick t ih =>
    rw [wins] at w;rw [wins]
    rcases w with ⟨i,y⟩|⟨l,y⟩
    · exact .inl ⟨i,ih _ _ _ a y⟩
    exact .inr ⟨by omega,ih _ _ _ (by omega) y⟩
end Tree
end Reveal
