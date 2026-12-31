import Std
/- One slot has one irreversible withdrawal. next t z bounds what
   remains at t+1 from z unused units, including any possible recharge.
   Exactness is for this nondeterministic envelope, not a particular site. -/
namespace Drain
structure Law where
  first : Nat
  cap : Nat → Nat
  next : Nat → Nat → Nat
  mono : ∀ t x y, x≤y → next t x ≤ next t y
  gain : ∀ t x y, x≤y → next t y + x ≤ next t x + y

structure Run (s : Law) where
  stock : Nat → Nat
  use : Nat → Nat
  init : stock 0 ≤ s.first
  localCap : ∀ t, use t ≤ s.cap t
  funded : ∀ t, use t ≤ stock t
  move : ∀ t, stock (t+1) ≤ s.next t (stock t-use t)

def span (f : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f t + span f (t+1) n

def idle (s : Law) : Nat → Nat
  | 0 => s.first
  | t+1 => s.next t (idle s t)

def peak (s : Law) (t x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let a := min (s.cap t) x
    a + peak s (t+1) (s.next t (x-a)) n

theorem bound (s : Law) (r : Run s) (t : Nat) : r.stock t ≤ idle s t := by
  induction t with
  | zero => exact r.init
  | succ t h =>
    exact Nat.le_trans (r.move t) (s.mono t _ _ (Nat.le_trans (Nat.sub_le ..) h))

-- A one-unit difference in starting stock cannot improve the optimum
-- by more than one unit. This is a condition on physical transfer.
theorem marginal (s : Law) (t x y n : Nat) (h : x≤y) :
    peak s t x n ≤ peak s t y n ∧ peak s t y n + x ≤ peak s t x n + y := by
  induction n generalizing t x y with
  | zero => simp [peak,h]
  | succ n ih =>
    have rem : x-min (s.cap t) x ≤ y-min (s.cap t) y := by omega
    have gain := s.gain t _ _ rem
    have step := ih (t+1) _ _ (s.mono t _ _ rem)
    simp only [peak]
    omega

theorem spend (s : Law) (t x a n : Nat) (fund : a≤x) (lim : a≤s.cap t) :
    a + peak s (t+1) (s.next t (x-a)) n ≤ peak s t x (n+1) := by
  have le : x-min (s.cap t) x ≤ x-a := by omega
  have inc := s.gain t _ _ le
  have pay := (marginal s (t+1) _ _ n (s.mono t _ _ le)).2
  rw [peak]
  omega

theorem upper (s : Law) (r : Run s) (t n : Nat) :
    span r.use t n ≤ peak s t (r.stock t) n := by
  induction n generalizing t with
  | zero => exact Nat.le_refl _
  | succ n h =>
    rw [span]
    have a := Nat.le_trans (h (t+1)) (marginal s (t+1) _ _ n (r.move t)).1
    exact Nat.le_trans (Nat.add_le_add_left a _) (spend s t _ _ n (r.funded t) (r.localCap t))

def draw (s : Law) (start t x : Nat) := if t<start then 0 else min (s.cap t) x
def fill (s : Law) (start : Nat) : Nat → Nat
  | 0 => s.first
  | t+1 => let x := fill s start t; s.next t (x-draw s start t x)
def greedy (s : Law) (start : Nat) : Run s where
  stock := fill s start
  use t := draw s start t (fill s start t)
  init := Nat.le_refl _
  localCap := by intro t;unfold draw;split <;> omega
  funded := by intro t;unfold draw;split <;> omega
  move _ := Nat.le_refl _

theorem waits (s : Law) (start t : Nat) (le : t≤start) : fill s start t=idle s t := by
  induction t with
  | zero => rfl
  | succ t h =>
    rw [fill,idle,h (by omega)]
    simp [draw,show t<start by omega]

theorem realizes (s : Law) (start t n : Nat) (h : start≤t) :
    span (greedy s start).use t n = peak s t (fill s start t) n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [span,ih (t+1) (by omega),peak]
    simp only [greedy,fill,draw,if_neg (Nat.not_lt_of_ge h)]

def worst (s : Law) (t n : Nat) := peak s t (idle s t) n
theorem attainable (s : Law) (t n : Nat) :
    span (greedy s t).use t n = worst s t n := by
  rw [realizes s t t n (Nat.le_refl _),waits s t t (Nat.le_refl _)]
  rfl
theorem ceiling (s : Law) (r : Run s) (t n : Nat) :
    span r.use t n ≤ worst s t n :=
  Nat.le_trans (upper s r t n) (marginal s t _ _ n (bound s r t)).1

theorem exact (s : Law) (t n k : Nat) :
    (∀ r : Run s, span r.use t n ≤ k) ↔ worst s t n ≤ k := by
  constructor
  · intro h;rw [← attainable];apply h
  exact fun h r => Nat.le_trans (ceiling s r t n) h

theorem quietIff (s : Law) (d threshold : Nat) :
    (∀ r : Run s, ∀ t, d≤t → r.use t < threshold) ↔
    ∀ t, d≤t → min (s.cap t) (idle s t) < threshold := by
  constructor
  · intro h t l
    have x := h (greedy s t) t l
    simpa [greedy,draw,waits s t t (Nat.le_refl _)] using x
  intro m r t l
  have a := m t l
  have b := bound s r t
  have c := r.funded t
  have v := r.localCap t
  omega
end Drain
