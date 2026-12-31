import Drain
namespace Arrival
open Drain
structure Travel (lag : Nat) where
  atTime : Nat → Nat
  causal : ∀ t, t ≤ atTime t
  latest : ∀ t, atTime t ≤ t+lag

variable {lag : Nat}
def inside (a : Travel lag) (start width t : Nat) : Prop :=
  start≤a.atTime t ∧ a.atTime t < start+width

def counted (f : Nat → Nat) (a : Travel lag) (start width t : Nat) : Nat :=
  if start≤a.atTime t ∧ a.atTime t < start+width then f t else 0

-- Every emission has one arrival; no clone. Causality excludes source
-- indices >= start + width. Arrivals may coincide.
def impact (f : Nat → Nat) (a : Travel lag) (start width : Nat) :=
  span (counted f a start width) 0 (start+width)
def earliest (start lag : Nat) := start-lag
def extent (start width lag : Nat) := (start+width)-(start-lag)

theorem concat (f : Nat → Nat) (t n m : Nat) :
    span f t (n+m)=span f t n+span f (t+n) m := by
  induction n generalizing t with
  | zero => simp [span]
  | succ n ih =>
    rw [Nat.succ_add,span,ih,span,show t+1+n=t+(n+1) by omega,Nat.add_assoc]

theorem compare (f g : Nat → Nat) (t n : Nat)
    (h : ∀ i, t≤i → i<t+n → f i ≤ g i) : span f t n ≤ span g t n := by
  induction n generalizing t with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [span,span]
    exact Nat.add_le_add (h t (Nat.le_refl _) (by omega))
      (ih (t+1) (by intro i e k;apply h i <;> omega))

theorem before (f : Nat → Nat) (a : Travel lag) (s w t n : Nat)
    (h : t+n ≤ s-lag) : span (counted f a s w) t n=0 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have q : ¬s≤a.atTime t := by have := a.latest t;omega
    rw [span,ih (t+1) (by omega)]
    simp [counted,q]

theorem trim (f : Nat → Nat) (a : Travel lag) (s w : Nat) :
    impact f a s w = span (counted f a s w) (earliest s lag) (extent s w lag) := by
  unfold impact earliest extent
  have p : s+w=(s-lag)+(s+w-(s-lag)) := by omega
  conv => lhs;arg 3;rw [p]
  rw [concat,before _ _ _ _ _ _ (by omega),Nat.zero_add,Nat.zero_add]

theorem limit (f : Nat → Nat) (a : Travel lag) (s w : Nat) :
    impact f a s w ≤ span f (earliest s lag) (extent s w lag) := by
  rw [trim]
  exact compare _ _ _ _ (by intro i _ _;unfold counted;split <;> omega)

-- Delay only those preceding packets that can arrive at the left edge.
def align (s lag : Nat) : Travel lag where
  atTime t := min (t+lag) (max t s)
  causal := by intro t;omega
  latest := by intro t;omega

def fifo (a : Travel lag) := ∀ i j, i≤j → a.atTime i≤a.atTime j
theorem ordered (s lag : Nat) : fifo (align s lag) := by
  intro i j l;dsimp [align];omega

theorem aligned (f : Nat → Nat) (s w lag : Nat) (pos : 0<w) :
    impact f (align s lag) s w = span f (earliest s lag) (extent s w lag) := by
  apply Nat.le_antisymm (limit ..)
  rw [trim]
  apply compare
  intro t a b
  unfold earliest extent at *
  have yn : s ≤ (align s lag).atTime t ∧ (align s lag).atTime t < s+w := by
    dsimp [align];omega
  simp [counted,yn]

def risk (p : Law) (s w lag : Nat) :=
  worst p (earliest s lag) (extent s w lag)
theorem boundWindow (p : Law) (r : Run p) (a : Travel lag) (s w : Nat) :
    impact r.use a s w ≤ risk p s w lag :=
  Nat.le_trans (limit ..) (ceiling ..)

theorem maximal (p : Law) (s w lag : Nat) (pos : 0<w) :
    impact (greedy p (earliest s lag)).use (align s lag) s w = risk p s w lag := by
  rw [aligned _ _ _ _ pos,attainable]
  rfl

theorem exactFIFO (p : Law) (s w lag k : Nat) (pos : 0<w) :
    (∀ r : Run p, ∀ a : Travel lag, fifo a → impact r.use a s w ≤ k) ↔
      risk p s w lag ≤ k := by
  constructor
  · intro g;rw [← maximal p s w lag pos];exact g _ _ (ordered s lag)
  intro h r a _;exact Nat.le_trans (boundWindow ..) h

theorem exactAny (p : Law) (s w lag k : Nat) (pos : 0<w) :
    (∀ r : Run p, ∀ a : Travel lag, impact r.use a s w ≤ k) ↔
      risk p s w lag ≤ k := by
  constructor
  · intro g;rw [← maximal p s w lag pos];exact g _ _
  intro h r a;exact Nat.le_trans (boundWindow ..) h

-- Exact robust guarantee for every sliding window. Different start
-- times may have different worst-case histories.
theorem sliding (p : Law) (d w lag k : Nat) (pos : 0<w) :
    (∀ r : Run p, ∀ a : Travel lag, ∀ s, d≤s → impact r.use a s w ≤ k) ↔
      ∀ s, d≤s → risk p s w lag ≤ k := by
  constructor
  · intro h s t;exact (exactAny p s w lag k pos).mp (fun r a => h r a s t)
  intro h r a s t;exact (exactAny p s w lag k pos).mpr (h s t) r a
end Arrival
