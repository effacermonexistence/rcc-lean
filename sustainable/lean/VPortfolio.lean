import VResource
namespace RCC18.Portfolio
open RCC18.Resource

/- A finite catalogue with coupled consumable resources. Lists specify
   the sums (one entry per distinct mode/row in the intended application).
   All quantities are integer-scaled; common denominators are cleared. -/
variable {M J : Type}

def total (xs : List M) (f : M → Nat) := (xs.map f).sum

theorem add (xs : List M) (f g : M → Nat) :
    total xs (fun i => f i+g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem times (xs : List M) (f : M → Nat) (k : Nat) :
    total xs (fun i => k*f i) = k*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

theorem compare (xs : List M) {f g : M → Nat} (h : ∀ i, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

theorem swap (ms : List M) (js : List J) (f : M → J → Nat) :
    total ms (fun m => total js (f m)) =
      total js (fun j => total ms (fun m => f m j)) := by
  induction ms with
  | nil =>
    have z := times js (fun _ => 0) 0
    simpa [total] using z.symm
  | cons m ms ih =>
    change total js (f m) + total ms (fun i => total js (f i)) =
      total js (fun j => f m j + total ms (fun i => f i j))
    rw [ih,add js (f m) (fun j => total ms (fun i => f i j))]

/- work and yield use the same linear form; rate classes inherited from
   VResource. Every constraint is joint across the chosen mix. -/
def lin (ms : List M) (c x : M → Nat) := total ms (fun m => c m*x m)

def Feasible (ms : List M) (cost : J → M → Nat) (cap : J → Nat)
    (value : M → Nat) (N : Nat → Nat) :=
  ∃ X : Nat → M → Nat, (∀ m, Clock (fun t => X t m)) ∧
    (∀ t j, lin ms (cost j) (X t) ≤ cap j*t) ∧ ∀ t, N t = lin ms value (X t)

theorem scale (ms : List M) (c x : M → Nat) (k : Nat) :
    lin ms c (fun m => x m*k) = lin ms c x*k := by
  unfold lin
  rw [Nat.mul_comm (total _ _) k,←times]
  have e : (fun i => c i*(x i*k)) = (fun i => k*(c i*x i)) :=
    funext fun _ => by ac_rfl
  rw [e]

/- Primal certificate: x describes a complete block of q ticks.
   Repeat the block, dispatching at the block boundary. -/
theorem primal (ms : List M) (cost : J → M → Nat) (cap : J → Nat)
    (value x : M → Nat) (q : Nat) (pos : 0<q)
    (fit : ∀ j, lin ms (cost j) x ≤ cap j*q) :
    ∃ N, Feasible ms cost cap value N ∧ Sustains N (lin ms value x) q := by
  let p := lin ms value x
  let N := fun t => p*(t/q)
  refine ⟨N,⟨fun t m => x m*(t/q),?_,?_,?_⟩,boundedDeficit (q*p) ?_⟩
  · exact fun m => ⟨by simp,fun _ _ h => Nat.mul_le_mul_left _ (divMono h)⟩
  · intro t j
    rw [scale]
    have h := Nat.mul_le_mul_right (t/q) (fit j)
    rw [Nat.mul_assoc (cap j)] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.mul_div_le t q))
  · intro t
    exact (scale ms value x (t/q)).symm
  · intro t
    have u := Nat.mod_lt t pos
    have d := Nat.mod_add_div t q
    have h := Nat.mul_le_mul_left p (show t ≤ q*(t/q)+q by omega)
    rw [Nat.mul_add,show p*(q*(t/q)) = q*N t by unfold N;ac_rfl,
      Nat.mul_comm p q] at h
    exact h

/- Dual certificate, no hypothesis on a priori limiting proportions. -/
theorem price (ms : List M) (js : List J) (cost : J → M → Nat) (cap : J → Nat)
    (value : M → Nat) (w : J → Nat) (d : Nat)
    (prices : ∀ m, d*value m ≤ lin js w (fun j => cost j m))
    (x : M → Nat) (t : Nat) (budget : ∀ j, lin ms (cost j) x ≤ cap j*t) :
    d*lin ms value x ≤ lin js w cap*t := by
  calc
    d*lin ms value x = total ms (fun m => d*(value m*x m)) :=
      (times ms (fun m => value m*x m) d).symm
    _ ≤ total ms (fun m => total js (fun j => w j*(cost j m*x m))) := by
      apply compare
      intro m
      rw [←Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (prices m))
        (Nat.le_of_eq (scale js w (fun j => cost j m) (x m)).symm)
    _ = total js (fun j => total ms (fun m => w j*(cost j m*x m))) :=
      swap ms js (fun m j => w j*(cost j m*x m))
    _ ≤ lin js w (fun j => cap j*t) := by
      apply compare
      intro j
      exact Nat.le_trans (Nat.le_of_eq (times ms (fun m => cost j m*x m) (w j)))
        (Nat.mul_le_mul_left _ (budget j))
    _ = lin js w cap*t := scale js w cap t

theorem dual (ms : List M) (js : List J) (cost : J → M → Nat) (cap : J → Nat)
    (value : M → Nat) (w : J → Nat) (d : Nat)
    (prices : ∀ m, d*value m ≤ lin js w (fun j => cost j m))
    (N : Nat → Nat) (ok : Feasible ms cost cap value N)
    (p q : Nat) (r : Sustains N p q) : d*p ≤ q*lin js w cap := by
  obtain ⟨X,_,budget,out⟩ := ok
  apply cut 0 _ _ r
  intro t
  rw [out,Nat.add_zero]
  exact price ms js cost cap value w d prices (X t) t (budget t)

theorem sharp (ms : List M) (js : List J) (cost : J → M → Nat) (cap : J → Nat)
    (value x : M → Nat) (w : J → Nat) (q : Nat) (pos : 0<q)
    (fit : ∀ j, lin ms (cost j) x ≤ cap j*q)
    (prices : ∀ m, q*value m ≤ lin js w (fun j => cost j m))
    (meet : lin ms value x = lin js w cap) :
    (∃ N, Feasible ms cost cap value N ∧ Sustains N (lin ms value x) q) ∧
    (∀ N, Feasible ms cost cap value N → ∀ a b, Sustains N a b →
      q*a ≤ b*lin ms value x) := by
  refine ⟨primal ms cost cap value x q pos fit,fun N h a b s => ?_⟩
  rw [meet]
  exact dual ms js cost cap value w q prices N h a b s

/- Nonattainment from a once-only choice of finite batch size k.
   Each fixed system buys k units per k+1 ticks; changing k midstream
   is not permitted. -/
def Locked (N : Nat → Nat) : Prop :=
  Clock N ∧ ∃ k, ∀ t, (k+1)*N t ≤ k*t

theorem openBoundary (p q : Nat) (pos : 0<q) :
    (∃ N, Locked N ∧ Sustains N p q) ↔ p < q := by
  constructor
  · rintro ⟨N,⟨_,k,b⟩,r⟩
    have h := cut 0 k (k+1) r b
    rw [Nat.succ_mul,Nat.mul_comm q] at h
    apply Nat.lt_of_not_ge
    intro e
    have := Nat.mul_le_mul_left k e
    omega
  · intro lt
    let f := beat p q 0
    refine ⟨f,⟨beatClock ..,p,fun t => ?_⟩,beatRate _ _ _ pos⟩
    have h := Nat.mul_le_mul_right (p*t/q) (show p+1 ≤ q from lt)
    exact Nat.le_trans h (Nat.mul_div_le _ _)

end RCC18.Portfolio

#print axioms RCC18.Portfolio.add
#print axioms RCC18.Portfolio.times
#print axioms RCC18.Portfolio.compare
#print axioms RCC18.Portfolio.swap
#print axioms RCC18.Portfolio.scale
#print axioms RCC18.Portfolio.primal
#print axioms RCC18.Portfolio.price
#print axioms RCC18.Portfolio.dual
#print axioms RCC18.Portfolio.sharp
#print axioms RCC18.Portfolio.openBoundary
