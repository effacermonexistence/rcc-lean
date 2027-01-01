import ReadCut
namespace SampleClock
open ReadCut

-- Old work either has no effect, or lands once by p. The sensor flips
-- at p+q if it lands. Slots are numbered from zero. The budget applies
-- to the entire run, including early readings, not just the tail.
def errors (u : Nat) (v : Bool) (w : Word) :=
  (w.take u).count (some true) + (w.drop u).count (some (!v))
def timed (c : Budget) (n : Nat) (v : Bool) (w : Word) :=
  w.length=n ∧ w.count none≤c.e ∧
  ∃ p q, p≤c.drain ∧ q≤c.lag ∧ errors (p+q) v w ≤ (if v then c.a else c.b)

theorem fewer (w : Word) (x : Option Bool) (i j : Nat) (le : i≤j) :
    (w.drop j).count x ≤ (w.drop i).count x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [←List.drop_drop]
  have h := congrArg (List.count x) (List.take_append_drop m (w.drop i))
  rw [List.count_append] at h
  omega

theorem included (c : Budget) (n : Nat) (v : Bool) (w : Word) (h : timed c n v w) :
    sees c n v w := by
  obtain ⟨size,miss,p,q,a,b,k⟩ := h
  have low := fewer w (some (!v)) (p+q) (start c) (by unfold start;omega)
  have u := fewer w none 0 (start c) (Nat.zero_le _)
  rw [List.drop_zero] at u
  refine ⟨size,Nat.le_trans u miss,?_,?_⟩
  · intro e;subst v;unfold errors at k; simp only [Bool.not_true,if_true] at k low;omega
  intro e;subst v;unfold errors at k;simp at low k;omega

theorem firstZero (c : Budget) (n : Nat) :
    ((clash c n).take (start c)).count (some true) = 0 := by
  by_cases h : start c≤n
  · unfold clash;dsimp only
    rw [Nat.min_eq_right h,List.take_append_of_le_length (by simp)]
    simp [List.count_replicate]
  rw [List.take_of_length_le (by rw [lengthClash];omega)]
  simp [clash,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h),List.count_replicate]

theorem prefixNone (c : Budget) (n : Nat) :
    ((clash c n).take (start c)).count none = 0 := by
  by_cases h : start c≤n
  · unfold clash;dsimp only
    rw [Nat.min_eq_right h,List.take_append_of_le_length (by simp)]
    simp [List.count_replicate]
  rw [List.take_of_length_le (by rw [lengthClash];omega)]
  simp [clash,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h),List.count_replicate]

theorem attainable (c : Budget) (n : Nat) (low : n<cost c) (v : Bool) :
    timed c n v (clash c n) := by
  have h := (common c n low v).2
  refine ⟨lengthClash c n,?_,c.drain,c.lag,Nat.le_refl _,Nat.le_refl _,?_⟩
  · have k := congrArg (List.count (none : Option Bool))
      (List.take_append_drop (start c) (clash c n))
    rw [List.count_append,prefixNone,Nat.zero_add] at k
    exact k ▸ h.1
  unfold errors
  change ((clash c n).take (start c)).count (some true) + _ ≤ _
  rw [firstZero,Nat.zero_add]
  cases v
  · exact h.2.2 rfl
  exact h.2.1 rfl

-- An irreversible policy sees only the prefix it has received.
-- It may wait, decide at time 0, or decide early. All decisions on
-- prefixes (if any) must agree with the required action.
abbrev Policy := Word → Option Bool
def onTime (c : Budget) (n : Nat) (f : Policy) :=
  ∀ v w, timed c n v w →
    (∃ u : Word, u <+: w ∧ f u = some (!v)) ∧
    ∀ u : Word, u <+: w → ∀ r, f u = some r → r=(!v)

def atDeadline (c : Budget) (n : Nat) (w : Word) : Option Bool :=
  if w.length=n then some (redo c w) else none

theorem ready (c : Budget) (n : Nat) (high : cost c≤n) :
    onTime c n (atDeadline c n) := by
  intro v w h
  have good := decode c n high v w (included c n v w h)
  constructor
  · exact ⟨w,List.prefix_rfl,by simp [atDeadline,h.1,good]⟩
  rintro u ⟨z,rfl⟩ r hr
  unfold atDeadline at hr
  split at hr
  · next k =>
      have m := h.1
      rw [List.length_append] at m
      have e : z=[] := List.length_eq_zero_iff.mp (by omega)
      subst z
      simp at good
      exact (Option.some.inj hr).symm.trans good
  contradiction

theorem online (c : Budget) (n : Nat) :
    (∃ f, onTime c n f) ↔ cost c≤n := by
  constructor
  · rintro ⟨f,h⟩
    apply Nat.le_of_not_gt
    intro low
    obtain ⟨u,k,t⟩ := (h true _ (attainable c n low true)).1
    exact Bool.false_ne_true ((h false _ (attainable c n low false)).2 u k _ t)
  exact fun hi => ⟨_,ready c n hi⟩

-- Each usable retry is sent at the decision, then takes at most δ ticks.
-- The last possible delay must also be affordable on the lost path.
def within (c : Budget) (limit δ : Nat) (f : Policy) :=
  ∀ v w, timed c limit v w →
    (∃ u : Word, u <+: w ∧ f u = some (!v) ∧ (v=false → u.length+δ≤limit)) ∧
    ∀ u : Word, u <+: w → ∀ r, f u = some r → r=(!v)
end SampleClock
