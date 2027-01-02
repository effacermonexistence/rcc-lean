import AllDepth
namespace Depth
open ReadGame Inverse Triangular
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h r : Nat}

-- Round only a NONNEGATIVE residual, and only with a positive divisor.
def fee (k A M b h : Nat) :=
  (b+1-max (A-h) (M-(b+h))+k-1)/k

theorem feeIff (k A M b h r : Nat) (pos : 0<k) :
    fee k A M b h≤r ↔
      (k*r≤b → h+b<A+k*r ∨ h+2*b<M+k*r) := by
  rw [fee,Nat.div_le_iff_le_mul pos,Nat.mul_comm r k]
  omega

theorem feeCap (k A M b h : Nat) (pos : 0<k) :
    fee k A M b h≤b+1 := by
  rw [feeIff _ _ _ _ _ _ pos]
  have := Nat.le_mul_of_pos_left (b+1) pos
  omega

noncomputable def price (s : List I) (b h : Nat) (x y : W) (T : List W) :=
  fee T.length (count s (mixed C x y T)) (count s (away C x y T)) b h

-- All tests defining this upper envelope are on the uncorrupted table.
def ceilingAt (s : List I) (b h r : Nat) :=
  (r=0 → corners C s b h) ∧
  ∀ x y T, peers C x y T → 0<T.length → price C s b h x y T≤r

theorem priceForm (s : List I) (b h r : Nat) :
    check C s b h r ↔ enough C s b h ∧ ceilingAt C s b h r := by
  constructor
  · rintro ⟨g,a⟩
    exact ⟨supports C g,a,fun x y T v u => (feeIff _ _ _ _ _ _ u).mpr (g _ _ _ v)⟩
  rintro ⟨p,c,w⟩
  refine ⟨?_,c⟩
  intro x y T v
  cases T with
  | nil =>
    intro _
    have same (l : List I) : count l (away C x y [])=dist C x y l := by
      induction l with
      | nil => rfl
      | cons i u ih =>
        rw [cut (List.Perm.refl _),ih,dist]
        by_cases e : C.read i x=C.read i y
        · have a : ¬away C x y [] i := fun k => k _ (by simp) e
          rw [fail a,miss,if_pos e]
        have a : away C x y [] i := by simp [away,e]
        rw [hit a,miss,if_neg e]
    have := p x y (v.2 y (by simp))
    right
    rw [same];omega
  | cons a t =>
    have j : 0<(a::t).length := by simp
    exact (feeIff _ _ _ _ _ _ j).mp (w _ _ _ v j)

omit [DecidableEq Y] in
theorem top (s : List I) (b h : Nat) : ceilingAt C s b h (b+1) :=
  ⟨fun e => False.elim (by omega), fun _ _ _ _ u => feeCap _ _ _ _ _ u⟩

omit [DecidableEq Y] in
theorem increase (v : ceilingAt C s b h r) {q : Nat} (e : r≤q) : ceilingAt C s b h q :=
  ⟨fun _ => v.1 (by omega),fun x y T p a => Nat.le_trans (v.2 _ _ _ p a) e⟩

-- Least upper bound of rival fees and the 0/1 opening surcharge.
-- This definition does not call the adaptive game or enumerate trees.
def leastFee (s : List I) (b h R : Nat) :=
  ceilingAt C s b h R ∧ ∀ j, ceilingAt C s b h j → R≤j

omit [DecidableEq Y] in
theorem existsFee (s : List I) (b h : Nat) :
    ∃ R, leastFee C s b h R ∧ R≤b+1 := by
  have max := top C s b h
  obtain ⟨R,a,e⟩ := Nine.TDR.least _ ⟨b+1,max⟩
  exact ⟨R,⟨a,e⟩,e _ max⟩

theorem optimum (g : dispersed C s) (ne : nontrivial C) (b h R : Nat)
    (F : leastFee C s b h R) (m : Nat) :
    can C s b h m ↔ enough C s b h ∧ 2*b+h+1+R≤m := by
  rw [allBudgets C g ne,priceForm]
  constructor
  · rintro ⟨a,d,e⟩
    have := F.2 _ e
    exact ⟨d,by omega⟩
  rintro ⟨d,e⟩
  exact ⟨by omega,d,increase C F.1 (by omega)⟩

theorem globalLaw (g : dispersed C s) (ne : nontrivial C) (b h : Nat) :
    ∃ R, leastFee C s b h R ∧ R≤b+1 ∧
      ∀ m, (can C s b h m ↔ enough C s b h ∧ 2*b+h+1+R≤m) := by
  obtain ⟨R,k,v⟩ := existsFee C s b h
  exact ⟨R,k,v,optimum C g ne b h R k⟩

theorem inverse (ways : List I → Prop)
    (ok : ∀ s, ways s → dispersed C s) (ne : nontrivial C) (b h m : Nat) :
    (∃ s, ways s ∧ can C s b h m) ↔
    ∃ s, ways s ∧ enough C s b h ∧ 2*b+h+1≤m ∧
      ceilingAt C s b h (m-(2*b+h+1)) := by
  constructor
  · rintro ⟨s,d,w⟩
    obtain ⟨a,v⟩ := (allBudgets C (ok _ d) ne b h m).mp w
    obtain ⟨j,u⟩ := (priceForm C s _ _ _).mp v
    exact ⟨s,d,j,a,u⟩
  rintro ⟨s,d,j,a,u⟩
  exact ⟨s,d,(allBudgets C (ok _ d) ne _ _ _).mpr ⟨a,(priceForm C _ _ _ _).mpr ⟨j,u⟩⟩⟩
end Depth
