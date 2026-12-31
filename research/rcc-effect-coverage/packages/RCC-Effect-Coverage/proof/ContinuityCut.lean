import ServiceWindow
/- Service slots indexed independently of wall time. A shutdown scope
follows its outstanding requests, regardless of the binary version label. -/
namespace WindowCut
def paid (x : Matrix) (r i : Nat) := mass (fun t => x t i) r
def denies (n : Nat) (l : Row) (x : Matrix) (r : Nat) :=
  ∃ i, i<n ∧ l i≤paid x r i

theorem enough {x : Matrix} {n k d : Nat} {l : Row} (hd : 0<d)
    (pos : ∀ i, i<n → 0<l i)
    (cert : carry l d n < d*k) (av : available n k d x) :
    denies n l x d := by
  apply Classical.byContradiction;intro miss
  apply (exactCut n k d l hd pos).mpr cert x av
  intro i lt;apply Nat.lt_of_not_ge
  intro hit;exact miss ⟨i,lt,hit⟩

theorem keep {x : Matrix} {i j : Nat} (le : i≤j) (p : Nat) :
    paid x i p ≤ paid x j p := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction r with
  | zero => exact Nat.le_refl _
  | succ r h => exact Nat.le_trans h (Nat.le_add_right _ _)

-- At most B empty slots before D. In each remaining slot at least k
-- different cells advance. No progress is promised after D.
def clock (d b : Nat) (s : Row) :=
  s 0=0 ∧ (∀ t, s t≤s (t+1) ∧ s (t+1)≤s t+1) ∧ d≤s d + b

theorem slow (d b : Nat) : clock d b (fun t => t-b) := by
  unfold clock;dsimp;exact ⟨by simp,fun _ => by omega,by omega⟩

theorem wall (n k d b : Nat) (l : Row) (time : b<d)
    (pos : ∀ i, i<n → 0<l i) :
    (∀ s x, clock d b s → available n k (d-b) x →
      ∀ t, d≤t → denies n l x (s t)) ↔ carry l (d-b) n < (d-b)*k := by
  have hd : 0<d-b := by omega
  constructor
  · intro g
    apply (exactCut n k _ l hd pos).mp
    intro x av op
    obtain ⟨i,lt,e⟩ := g _ x (slow d b) av d (Nat.le_refl _)
    exact Nat.not_lt_of_le e (op i lt)
  intro h s x c av t le
  obtain ⟨i,lt,e⟩ := enough hd pos h av
  have m : s d≤s t := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans ih (c.2.1 (d+j)).1
  have a := c.2.2
  exact ⟨i,lt,Nat.le_trans e (keep (by omega : d-b≤s t) _)⟩

-- The count at a replacement may saturate or be *more* conservative.
-- The proof does not identify the observer clock with physical time.
theorem changing {X : Type} {n k d b : Nat} {s l : Row} {x : Matrix}
    (time : b<d) (pos : ∀ i, i<n → 0<l i)
    (cert : carry l (d-b) n < (d-b)*k)
    (cl : clock d b s) (av : available n k (d-b) x)
    (world : Nat → X) (credit : X → Nat → Nat)
    (update : ∀ t i, i<n →
      min (l i) (credit (world t) i + (paid x (s (t+1)) i-paid x (s t) i))
        ≤ credit (world (t+1)) i)
    (emit : X → Prop)
    (allPaths : ∀ t, emit (world t) → ∀ i, i<n → credit (world t) i < l i) :
    ∀ t, d≤t → ¬emit (world t) := by
  intro t late e
  obtain ⟨i,lt,p⟩ := (wall _ _ _ _ _ time pos).mpr cert s x cl av t late
  have c : min (l i) (paid x (s t) i) ≤ credit (world t) i := by
    clear late e p
    induction t with
    | zero => simp [cl.1,paid,mass]
    | succ t h => have := update t i lt;omega
  have := allPaths t e i lt;omega

-- Consistency of the k-service contract must also be checked.
theorem possible (n k r : Nat) (hr : 0<r) :
    (∃ x, available n k r x) ↔ k≤n := by
  constructor
  · rintro ⟨x,u,v⟩
    have a := mono (g:=x 0) (h:=fun _ => 1) (n:=n) (fun i b => v 0 i hr b)
    rw [constMass,Nat.mul_one] at a
    exact Nat.le_trans (u 0 hr) a
  intro h
  exact ⟨fun _ _ => 1,fun _ _ => by simpa [constMass] using h,fun _ _ _ _ => Nat.le_refl 1⟩

theorem equalLatency (n k r l : Nat) :
    carry (fun _ => l) r n < r*k ↔ n*min r (l-1)<r*k := by
  change mass (fun _ => min r (l-1)) n < r*k ↔ _
  rw [constMass]
end WindowCut
