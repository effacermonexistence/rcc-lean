import QuorumLab

/- Age is measured from the first endorsement of one parent slot to
   the last instant a rival can still be authorized. The relevant time
   is not when a replacement is announced or a message is received. -/
namespace Retention
open Mobile FaultCuts WitnessCut

-- A lock that survives through delay d counts at equality.
def active (roster : Row) (through : Nat → Nat) (d : Nat) :=
  roster.filter (fun i => decide (d≤through i))

theorem shrinks (roster : Row) (through : Nat → Nat) {d e : Nat} (h : d≤e) :
    size (active roster through e) ≤ size (active roster through d) := by
  apply countSize
  intro i t
  obtain ⟨u,v⟩ := List.mem_filter.mp t
  exact List.mem_filter.mpr ⟨u,decide_eq_true (Nat.le_trans h (of_decide_eq_true v))⟩

-- A delay d spans d+1 exposure epochs, including both endpoints.
def price (b f d : Nat) := b+(d+1)*f
def window (b f d : Nat) := oneWindow b f (d+1) (Nat.zero_lt_succ d)
def robust (xs : Row) (through : Nat → Nat) (a c b f w : Nat) :=
  ∀ d, d≤w → remaining (active xs through d) a c (window b f d)

theorem terminalTest (xs : Row) (through : Nat → Nat) (a c b f w : Nat) :
    robust xs through a c b f w ↔
    a+c+price b f w < size (active xs through w) := by
  have calcAt (d : Nat) :
      remaining (active xs through d) a c (window b f d) ↔
        a+c+price b f d<size (active xs through d) := by
    rw [remainingIff,window,stable];rfl
  constructor
  · exact fun k => (calcAt w).mp (k w (Nat.le_refl _))
  intro h d short
  apply (calcAt d).mpr
  have less := shrinks xs through short
  have cost : (d+1)*f≤(w+1)*f := Nat.mul_le_mul_right f (by omega)
  unfold price at *;omega

theorem uniform (xs : Row) (ttl a c b f w : Nat) :
    robust xs (fun _ => ttl) a c b f w ↔ w≤ttl ∧ a+c+price b f w<size xs := by
  rw [terminalTest]
  by_cases e : w≤ttl
  · have same : active xs (fun _ => ttl) w=xs := by
      unfold active;apply List.filter_eq_self.mpr;intro i _;exact decide_eq_true e
    rw [same];simp [e]
  have none : active xs (fun _ => ttl) w=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i m;exact e (of_decide_eq_true (List.mem_filter.mp m).2)
  rw [none];simp [e,size,ids]

theorem finiteLocks (xs : Row) (through : Nat → Nat) (a c b f : Nat) :
    ¬∀ w, robust xs through a c b f w := by
  have fin (r : Row) : ∃ t, ∀ i, i∈r → through i<t := by
    induction r with
    | nil => exact ⟨0,by simp⟩
    | cons h r ih =>
      obtain ⟨t,p⟩ := ih
      refine ⟨max (through h+1) t,?_⟩
      intro j e;rcases List.mem_cons.mp e with rfl|k
      · omega
      have := p j k;omega
  obtain ⟨t,lt⟩ := fin xs
  intro all
  have o := (terminalTest ..).mp (all t)
  have e : active xs through t=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i h
    obtain ⟨v,w⟩ := List.mem_filter.mp h
    exact Nat.not_le_of_lt (lt i v) (of_decide_eq_true w)
  simp [e,size,ids] at o

-- Even perfect retention fails if the maximal fault model lets an
-- adversary accumulate a fresh loss each epoch forever.
theorem mobileForever (xs : Row) (a c b f : Nat) (pos : 0<f) :
    ¬∀ w, remaining xs a c (window b f w) := by
  intro yes
  have h := yes (size xs)
  rw [remainingIff,window,stable] at h
  have u := Nat.mul_le_mul_left (size xs+1) pos
  rw [Nat.mul_one] at u;omega

-- The finite deadline is not intrinsically necessary if a genuine
-- independent lock persists and failure capacity does not accumulate.
theorem staticSurvives (xs : Row) (a c b : Nat) (enough : a+c+b<size xs) :
    ∀ w, remaining xs a c (window b 0 w) := by
  intro w;rw [remainingIff,window,stable];simpa using enough

-- A new failure group per segment can change the total budget even
-- with the same number of epochs and the same names.
theorem reset (xs : Row) (l : List Nat) (pos : ∀ j, j∈l → 0<j)
    (a c b f : Nat) :
    remaining xs a c ⟨b,f,l,pos⟩ ↔ a+c+(l.length*b+l.sum*f)<size xs :=
  remainingIff .. 

theorem smallCase :
    robust [0,1,2,3] (fun _ => 10) 1 1 0 1 0 ∧
    ¬robust [0,1,2,3] (fun _ => 10) 1 1 0 1 1 ∧
    robust [0,1,2,3] (fun _ => 10) 1 1 1 0 10 := by
  simp only [uniform];decide +kernel
end Retention
