import Topology

namespace Contact
open Surface
variable {J : Type}
def subset (p q : Mask J) := ∀ j, p j → q j

-- Positive scenarios permit the disappearance of any domain in d.
-- Under veto any subset of the retained or faulty set v may signal.
def tolerates (D V : Mask J → Prop) (F : Mask J → Prop) :=
  (∀ d, D d → ∀ p, subset (fun j => ¬d j) p → F p) ∧
  (∀ v, V v → ∀ p, subset p v → ¬F p)

def distinct (D V : Mask J → Prop) :=
  ∀ d v, D d → V v → ∃ j, ¬d j ∧ ¬v j

def network (D : Mask J → Prop) (p : Mask J) :=
  ∃ d, D d ∧ subset (fun j => ¬d j) p

theorem realize (D V : Mask J → Prop) (h : distinct D V) : tolerates D V (network D) := by
  refine ⟨fun d u _ t => ⟨d,u,t⟩,?_⟩
  rintro v l p t ⟨d,e,k⟩
  obtain ⟨j,a,b⟩ := h d v e l
  exact b (t _ (k _ a))

-- Even nonmonotone readout cannot repair an identical positive/negative input.
theorem exact (D V : Mask J → Prop) :
    (∃ F, tolerates D V F) ↔ distinct D V := by
  classical
  constructor
  · rintro ⟨F,h,k⟩ d v a b
    apply Classical.byContradiction
    intro t
    exact k v b (fun j => ¬d j)
      (fun j l => Classical.byContradiction fun m => t ⟨j,l,m⟩)
      (h d a _ (fun _ p => p))
  exact fun e => ⟨_,realize D V e⟩
end Contact

namespace Mobile
-- Sets are represented on Nat; only positions 0 through n-1 are charged.
-- Decisions in the construction ignore all other positions. Even a general
-- law cannot distinguish the identical counterexample below.
abbrev Bits := Nat → Bool
def onCount : Nat → Bits → Nat
  | 0,_ => 0
  | n+1,p => onCount n p + (if p n then 1 else 0)
def low (k : Nat) : Bits := fun i => decide (i<k)
def band (a b : Nat) : Bits := fun i => decide (a≤i ∧ i<b)
def has (n : Nat) (s t p : Bits) :=
  ∀ i, i<n → p i=true → s i=true ∨ t i=true

theorem prefixCount (k n : Nat) : onCount n (low k)=min n k := by
  induction n with
  | zero => simp [onCount]
  | succ n ih =>
    rw [onCount,ih]
    simp only [low,decide_eq_true_eq]
    split <;> omega

theorem intervalCount (a b n : Nat) :
    onCount n (band a b)=min n b-min n a := by
  induction n with
  | zero => simp [onCount]
  | succ n ih =>
    rw [onCount,ih]
    simp only [band,decide_eq_true_eq]
    split <;> omega

theorem unionBound {n : Nat} {s t p : Bits} (h : has n s t p) :
    onCount n p ≤ onCount n s + onCount n t := by
  induction n with
  | zero => simp [onCount]
  | succ n ih =>
    have e := ih (fun i l => h i (by omega))
    have k := h n (by omega)
    rw [onCount,onCount,onCount]
    cases a : p n <;> cases b : s n <;> cases c : t n <;>
      simp [a,b,c] at k ⊢ <;> omega

-- Up to r old entries may remain; f new sites may contribute in each tick.
-- Simultaneous overlap and discretionary removal are allowed.
inductive retained (n r f : Nat) : Nat → Bits → Prop where
  | initial {s} (cost : onCount n s≤r) : retained n r f 0 s
  | next {w s t p} (old : retained n r f w s)
      (cost : onCount n t≤f) (k : has n s t p) : retained n r f (w+1) p

variable {n r f d w q : Nat}
theorem unionCap {s} (v : retained n r f w s) : onCount n s ≤ r+w*f := by
  induction v with
  | initial a => simpa using a
  | next _ b k ih =>
    have := unionBound k
    rw [Nat.succ_mul];omega

theorem attainable (n r f w : Nat) :
    retained n r f w (low (r+w*f)) := by
  induction w with
  | zero =>
    apply retained.initial
    rw [prefixCount];simp;omega
  | succ w ih =>
    refine .next (t:=band (r+w*f) (r+(w+1)*f)) ih ?_ ?_
    · rw [intervalCount,Nat.succ_mul];omega
    intro i _ k
    simp [low,band] at k ⊢
    omega

def reliable (n d r f w : Nat) (F : Bits → Prop) :=
  (∀ p, n≤onCount n p+d → F p) ∧
  (∀ p, retained n r f w p → ¬F p)
def threshold (n q : Nat) (p : Bits) := q≤onCount n p

theorem thresholdIff : reliable n d r f w (threshold n q) ↔
    r+w*f < q ∧ q+d ≤ n := by
  constructor
  · rintro ⟨yes,no⟩
    have u := yes (low (n-d)) (by rw [prefixCount];omega)
    have v := no _ (attainable n r f w)
    unfold threshold at u v
    rw [prefixCount] at u v
    omega
  rintro ⟨l,k⟩
  unfold reliable threshold
  exact ⟨fun _ t => by omega,fun _ t => by have := unionCap t; omega⟩

theorem minimum : (∃ F, reliable n d r f w F) ↔ d+r+w*f < n := by
  constructor
  · rintro ⟨F,t,v⟩
    apply Nat.lt_of_not_ge
    intro l
    exact v _ (attainable n r f w) (t _ (by rw [prefixCount];omega))
  intro b
  exact ⟨threshold n (r+w*f+1),thresholdIff.mpr ⟨by omega,by omega⟩⟩

theorem noLifetime (n d r f : Nat) (pos : 0<f) :
    ¬∀ w, ∃ F, reliable n d r f w F := by
  intro k
  have t := minimum.mp (k n)
  have := Nat.le_mul_of_pos_right n pos
  omega

-- If the clock or version is invisible, the same rule must handle
-- different adverse extremes even if they never occur in the same version.
structure Demand where
  loss : Nat
  residue : Nat
  rate : Nat
  age : Nat

def load (b : Demand) := b.residue+b.age*b.rate
def robust (n : Nat) (B : Demand → Prop) (F : Bits → Prop) :=
  ∀ b, B b → reliable n b.loss b.residue b.rate b.age F

theorem sharedIff (n : Nat) (B : Demand → Prop) :
    (∃ F, robust n B F) ↔ ∀ a b, B a → B b → a.loss+load b<n := by
  constructor
  · rintro ⟨F,v⟩ a b x y
    have t := (v a x).1
    have k := (v b y).2 _ (attainable n b.residue b.rate b.age)
    unfold load
    apply Nat.lt_of_not_ge
    intro e
    exact k (t _ (by rw [prefixCount];omega))
  intro k
  refine ⟨fun p => ∃ a, B a ∧ n≤onCount n p+a.loss,?_⟩
  intro b y
  refine ⟨fun p z => ⟨b,y,z⟩,?_⟩
  rintro p e ⟨a,x,z⟩
  have u := k a b x y
  unfold load at u
  have := unionCap e
  omega
end Mobile
