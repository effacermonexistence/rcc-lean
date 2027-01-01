import AtlasBridge
import Renewal
namespace Nine.Regime
open Nine.Bridge Nine.Sep Nine.ISEI
structure Budget where
  period : Nat
  errors : Nat
  holes : Nat
  deriving DecidableEq,Repr

abbrev Bit := Nat → Bool
abbrev Tape := Nat → Option Bool
def fits (b : Budget) (n : Nat) (x : Bit) (z : Tape) :=
  admitted b.period x ∧ faithful x z n b.errors b.holes
def cross (a b : Budget) := a.errors+b.errors+min a.holes b.holes
def charge (a b : Budget) :=
  a.period*(cross a b+1)
def price (a b : Budget) := max (plainLength a.period) (charge a b)
def unified {I : Type} (b : I → Budget) (n : Nat) :=
  ∃ f : (Fin n → Option Bool) → Bit, ∀ i x z,
    fits (b i) n x z → f (cue z n)=x
def separates (a b : Budget) (n : Nat) :=
  ∀ x y, admitted a.period x → admitted b.period y →
    share x y n a.errors b.errors (min a.holes b.holes) → x=y

theorem sameData {I : Type} (b : I → Budget) (n : Nat) :
    unified b n ↔ ∀ i j, separates (b i) (b j) n := by
  classical
  constructor
  · rintro ⟨f,k⟩ i j x y a c ⟨z,h,l,m⟩
    exact (k i x z ⟨a,h,Nat.le_trans m (Nat.min_le_left ..)⟩).symm.trans
      (k j y z ⟨c,l,Nat.le_trans m (Nat.min_le_right ..)⟩)
  intro all
  let ok := fun o x => ∃ i z, fits (b i) n x z ∧ cue z n=o
  let pick := fun o => if e : ∃ x, ok o x then Classical.choose e else flat
  refine ⟨pick,?_⟩
  intro i x z h
  have e : ∃ y, ok (cue z n) y := ⟨x,i,z,h,rfl⟩
  simp only [pick,dif_pos e]
  obtain ⟨j,w,⟨a,d,u⟩,k⟩ := Classical.choose_spec e
  obtain ⟨r,s⟩ := locality (Classical.choose e) w z n k
  exact all j i _ _ a h.1 ⟨z,r ▸ d,h.2.1,Nat.le_min.mpr ⟨s ▸ u,h.2.2⟩⟩

-- A pulse at the end of the long period versus a constant from the
-- other regime. The public observation must be the SAME erased tape.
theorem crossLower (a b : Budget) (ha : 0<a.period) (hb : 0<b.period) (n : Nat)
    (ok : separates a b n) : charge a b ≤ n := by
  apply Nat.le_of_not_gt
  intro lt
  unfold charge at lt
  rw [Nat.mul_comm,Nat.succ_mul] at lt
  have z := mono flat (pulse a.period) (by omega : n≤cross a b*a.period+(a.period-1))
  rw [countPulse _ _ ha, sym] at z
  have e := ok (pulse a.period) flat ⟨a.period,ha,Nat.le_refl _,periodicPulse _⟩
      ⟨1,by decide,hb,periodicFlat 1⟩ ((overlapIff ..).mpr z)
  have k := congrFun e (a.period-1)
  simp [pulse,flat,Nat.mod_eq_of_lt (by omega : a.period-1<a.period)] at k

theorem cleanLower (a : Budget) (ha : 0<a.period) (n : Nat)
    (ok : separates a a n) : plainLength a.period ≤ n := by
  apply (cleanLength _ _ ha).mp
  intro x y i j h
  have e := (overlapIff ..).mp h
  exact ok _ _ i j ((overlapIff ..).mpr (by omega))

theorem crossUpper (a b : Budget) (n : Nat) (left : price a b≤n) (right : price b a≤n) :
    separates a b n := by
  have one := Nat.le_trans (Nat.le_max_left ..) left
  have two := Nat.le_trans (Nat.le_max_left ..) right
  have u := Nat.le_trans (Nat.le_max_right ..) left
  have v := Nat.le_trans (Nat.le_max_right ..) right
  unfold charge at u v
  rw [Nat.mul_comm] at u v
  rw [show cross b a=cross a b by unfold cross;omega] at v
  rintro x y ⟨p,hp,pa,px⟩ ⟨q,hq,qb,qy⟩ data
  have bound : dist x y n≤cross a b := (overlapIff ..).mp data
  by_cases e : cross a b=0
  · have agree := clean x y (by omega : dist x y n=0)
    apply fineWilf hp hq px qy
    have spanBound : span p q≤n := by
      rcases Nat.le_total a.period b.period with h|h
      · exact Nat.le_trans (shortBound _ _ _ hp hq (Nat.le_trans pa h) qb) two
      exact Nat.le_trans (shortBound _ _ _ hp hq pa (Nat.le_trans qb h)) one
    exact fun i h => agree i (Nat.lt_of_lt_of_le h spanBound)
  apply Classical.byContradiction
  intro ne
  have no := separate px qy hp hq ne (by omega : 2≤cross a b+1)
    (Nat.le_trans (Nat.mul_le_mul_left _ pa) u) (Nat.le_trans (Nat.mul_le_mul_left _ qb) v)
  omega

theorem unannouncedIff {I : Type} (b : I → Budget) (hp : ∀ i, 0<(b i).period) (n : Nat) :
    unified b n ↔ ∀ i j, price (b i) (b j) ≤ n := by
  rw [sameData]
  constructor
  · intro h i j
    exact Nat.max_le.mpr ⟨cleanLower _ (hp i) n (h i i),crossLower _ _ (hp i) (hp j) n (h i j)⟩
  exact fun h i j => crossUpper _ _ _ (h i j) (h j i)

def demo (P e : Nat) (i : Bool) : Budget :=
  if i then ⟨P,0,0⟩ else ⟨1,e,0⟩
theorem twoModes (P e n : Nat) (p : 0<P) :
    unified (demo P e) n ↔ plainLength P≤n ∧ 2*e+1≤n ∧ (e+1)*P≤n := by
  rw [unannouncedIff _ (by intro i;cases i <;> simp [demo,p])]
  simp only [Bool.forall_bool,price,charge,cross,demo,Bool.false_eq_true,if_false,if_true]
  have q : plainLength 1=1 := rfl
  rw [Nat.mul_comm (e+1)]
  simp [q]
  have z := Nat.mul_le_mul_left P (by omega : 1≤e+1)
  simp only [Nat.mul_one] at z
  omega

theorem disclosureGap :
    recover 5 8 0 0 ∧ recover 1 8 1 0 ∧ ¬unified (demo 5 1) 8 ∧
      unified (demo 5 1) 10 := by
  rw [exactWindow _ _ _ _ (by decide),exactWindow _ _ _ _ (by decide),
    twoModes _ _ _ (by decide),twoModes _ _ _ (by decide)]
  decide
end Nine.Regime
