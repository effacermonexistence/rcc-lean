import Boundary
namespace Human
namespace Boundary
-- In each completed interval the queue receives r items and serves up to v,
-- starting from a possibly nonzero backlog. In emergency mode service ceases.
def queue (q r v : Nat) : Nat → Nat
| 0 => q
| n+1 => queue q r v n + r - v
def flow (q r v t d m : Nat) : Params :=
  ⟨fun _ => t,queue q r v,fun _ => r,fun _ => d,fun _ => m⟩

theorem accumulation (q r v n : Nat) (h : v ≤ r) :
    queue q r v n = q + n*(r-v) := by
  induction n with
  | zero => simp [queue]
  | succ n ih => rw [queue,ih,Nat.succ_mul];omega

theorem drains (q r v n : Nat) (h : r ≤ v) : queue q r v n ≤ q := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [queue]; omega

theorem sustainable (q r v t d m : Nat) :
    (model (flow q r v t d m)).control ↔
    t+1 ≤ d ∧ q + r*(t+1) ≤ m ∧ r ≤ v := by
  constructor
  · intro a
    have h := (frontier _).mp a
    refine ⟨(h 0).1,(h 0).2,?_⟩
    by_cases k : r ≤ v
    · exact k
    have b := (h (m+1)).2
    change queue q r v (m+1) + r*(t+1) ≤ m at b
    rw [accumulation _ _ _ _ (by omega)] at b
    have l : m+1 ≤ (m+1)*(r-v) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · rintro ⟨a,b,c⟩
    apply (frontier _).mpr
    intro n
    exact ⟨a,Nat.le_trans (Nat.add_le_add_right (drains q r v n c) _) b⟩

theorem maxFlow (q r v t d m : Nat) (a : t+1 ≤ d) (b : q ≤ m) :
    (model (flow q r v t d m)).control ↔
      r ≤ min v ((m-q)/(t+1)) := by
  rw [sustainable,Nat.le_min,Nat.le_div_iff_mul_le (Nat.succ_pos t)]
  change (t+1 ≤ d ∧ q+r*(t+1) ≤ m ∧ r ≤ v) ↔ (r ≤ v ∧ r*(t+1) ≤ m-q)
  omega

theorem crossing (q r v t d m n : Nat) (a : t+1 ≤ d)
    (b : q + r*(t+1) ≤ m) (k : v < r) :
    Fits (flow q r v t d m) n ↔ n ≤ (m-(q+r*(t+1)))/(r-v) := by
  change t+1 ≤ d ∧ queue q r v n + r*(t+1) ≤ m ↔ _
  rw [accumulation _ _ _ _ (Nat.le_of_lt k),Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt k)]
  omega

def first (q r v t m : Nat) := (m-(q+r*(t+1)))/(r-v)+1
theorem firstLost (q r v t d m : Nat) (a : t+1 ≤ d)
    (b : q + r*(t+1) ≤ m) (k : v < r) :
    ¬Fits (flow q r v t d m) (first q r v t m) ∧
    ∀ i, i < first q r v t m → Fits (flow q r v t d m) i := by
  unfold first
  constructor
  · rw [crossing _ _ _ _ _ _ _ a b k]; omega
  · intro i l
    rw [crossing _ _ _ _ _ _ _ a b k]; omega

theorem worked : ¬Fits (flow 2 4 3 3 4 23) 6 ∧ ∀ n, n < 6 → Fits (flow 2 4 3 3 4 23) n :=
  firstLost 2 4 3 3 4 23 (by decide) (by decide) (by decide)
end Boundary

namespace Plant
variable {S I V A O B : Type} (d : Plant S I V A O B)
-- A human can have a distinct safe first response in each world, yet no
-- response for a pair of worlds with the same information.
def firstOK (s : S) (b : B) := (∃ t, d.response s b t) ∧
  ∀ t, d.response s b t → d.allowed s t ∧ d.normal.safe t ∧
    d.time s t ≤ d.deadline s ∧ d.exposure s t ≤ d.margin s
theorem necessaryFirst {X q} (h : d.ready X q) {s} (a : X s) :
    d.firstOK s (q (d.seen s)) := by
  have z := h.1 s (.start a)
  refine ⟨z.2.1,?_⟩
  intro t b
  have e : d.react q s t := b
  have x := h.2.1 _ a _ _ (.add .zero e)
  have y := h.2.2 _ a _ _ (.add .zero e)
  exact ⟨(z.2.2 _ e).1,(h.1 t (.more (.start a) e)).1,by omega,by omega⟩
theorem blindPair {s t} (a : d.normal.initial s) (b : d.normal.initial t)
    (same : d.seen s = d.seen t)
    (conflict : ∀ u, d.firstOK s u → ¬ d.firstOK t u) : ¬d.control := by
  rintro ⟨p,q,_,_,h⟩
  have x := d.necessaryFirst h (.start a)
  rw [same] at x
  exact conflict _ x (d.necessaryFirst h (.start b))
theorem ignores {s} (a : d.normal.initial s) (live : ¬d.halted s)
    (refuse : ∀ b, d.response s b s) : ¬d.control := by
  rintro ⟨p,q,_,_,h⟩
  obtain ⟨i,_,k⟩ := d.stops h (fun _ => s) (.start a) (fun _ => refuse _)
  exact live (k i (Nat.le_refl _))
end Plant
end Human
