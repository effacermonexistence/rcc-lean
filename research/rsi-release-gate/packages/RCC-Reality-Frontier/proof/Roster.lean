import Serial
namespace Roster
-- Slots are publicly named but membership can drift. At public base t,
-- true members occupy [t+i,t+i+n), with i hidden anywhere in [0,L].
-- Off-roster reports are unrestricted. b=false means DO NOT execute.
abbrev Feed := Nat → Bool
def errors (z : Feed) (b : Bool) (t : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => errors z b t k + (if z (t+k)=b then 0 else 1)

def fits (n f L : Nat) (b : Bool) (t : Nat) (z : Feed) :=
  ∃ i,i≤L ∧ errors z b (t+i) n≤f

def reads (n f g L : Nat) :=
  ∃ p : Nat → Feed → Bool,∀ t z,
   (fits n f L false t z → p t z=false) ∧ (fits n g L true t z → p t z=true)

theorem splice (z : Feed) (b : Bool) (t i k : Nat) :
    errors z b t (i+k)=errors z b t i+errors z b (t+i) k := by
  induction k with
  | zero => simp [errors]
  | succ k ih => rw [←Nat.add_assoc,errors,ih,errors,Nat.add_assoc,←Nat.add_assoc t i k]

theorem middle (z : Feed) (b : Bool) (x t y n : Nat)
    (l : x≤t) (r : t+y≤x+n) :
    errors z b t y ≤ errors z b x n := by
  have h := splice z b x (t-x) y
  rw [show x+(t-x)=t by omega] at h
  have u := splice z b x (t-x+y) (n-(t-x+y))
  rw [show t-x+y+(n-(t-x+y))=n by omega] at u
  omega

theorem complementary (z : Feed) (t k : Nat) :
    errors z false t k+errors z true t k=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [errors,errors]
    cases z (t+k) <;> simp <;> omega

def cut (k : Nat) : Feed := fun i => decide (k≤i)
theorem below (d t n : Nat) :
    errors (cut d) true t n=min n (d-t) := by
  induction n with
  | zero => simp [errors]
  | succ n ih =>
    rw [errors,ih];unfold cut;by_cases u : d≤t+n <;> simp [u] <;> omega

def countGate (n f L t : Nat) (z : Feed) :=
  decide (f<errors z false (t+L) (n-L))

theorem positive (n f g L : Nat) (h : L+f+g<n) (t : Nat) (z : Feed) :
    (fits n f L false t z → countGate n f L t z=false) ∧
    (fits n g L true t z → countGate n f L t z=true) := by
  constructor
  · rintro ⟨i,j,k⟩
    have v := middle z false (t+i) (t+L) (n-L) n (by omega) (by omega)
    exact decide_eq_false (by omega)
  rintro ⟨i,j,k⟩
  have v := middle z true (t+i) (t+L) (n-L) n (by omega) (by omega)
  have := complementary z (t+L) (n-L)
  exact decide_eq_true (by omega)

-- Two extreme plausible rosters can explain the VERY SAME complete vector.
theorem collision (n f g L : Nat) (h : n≤L+f+g) :
    fits n f L false 0 (cut (L+g)) ∧ fits n g L true 0 (cut (L+g)) := by
  have m := complementary (cut (L+g)) 0 n
  rw [below] at m
  exact ⟨⟨0,Nat.zero_le _,by simp only [Nat.add_zero];omega⟩,
    ⟨L,Nat.le_refl _,by rw [below];omega⟩⟩

theorem exactWindow (n f g L : Nat) : reads n f g L ↔ L+f+g+1≤n := by
  constructor
  · rintro ⟨p,k⟩
    apply Classical.byContradiction;intro e
    have t := collision n f g L (by omega)
    exact Bool.noConfusion (((k 0 _).1 t.1).symm.trans ((k 0 _).2 t.2))
  exact fun h => ⟨countGate n f L,positive n f g L (by omega)⟩

theorem turnover (n : Nat) (id : Nat) :
    ∃ t,∀ j, t≤j → ∀ i,¬(j+i≤id ∧ id<j+i+n) :=
  ⟨id+1,by intros;omega⟩

theorem adjacent : reads 4 1 1 1 ∧ ¬reads 4 1 1 2 :=
  ⟨(exactWindow ..).mpr (by decide),fun h => (by decide : ¬2+1+1+1≤4) ((exactWindow ..).mp h)⟩

-- No uniform role is necessary. A catch-up deadline is.
theorem unboundedAge (n f g : Nat) : ¬∀ L,reads n f g L :=
  fun h => by have := (exactWindow ..).mp (h n);omega
end Roster
