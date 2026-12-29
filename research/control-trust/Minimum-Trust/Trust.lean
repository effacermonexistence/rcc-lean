import Relay
namespace Trust
-- Worlds may describe entire adaptive fault histories. One policy must work
-- in every world compatible with the purchased warranties.
variable {W C P : Type}
structure Model (W C P : Type) where
  holds : C → W → Prop
  price : C → Nat
  success : P → W → Prop
  feasible : ∃ w, ∀ c, holds c w
namespace Model
variable (m : Model W C P)
def cost (L : List C) := (L.map m.price).sum
def robust (L : List C) (p : P) := ∀ w, (∀ c ∈ L, m.holds c w) → m.success p w
def budget (b : Nat) := ∃ L p, m.cost L ≤ b ∧ m.robust L p

theorem witness (L : List C) : ∃ w, ∀ c ∈ L, m.holds c w := by
  obtain ⟨w,h⟩ := m.feasible
  exact ⟨w,fun c _ => h c⟩

theorem hitting (L : List C) (p : P) :
    m.robust L p ↔ ∀ w, ¬m.success p w → ∃ c ∈ L, ¬m.holds c w := by
  classical
  unfold robust
  constructor
  · intro h w bad
    apply Classical.byContradiction
    intro fail
    exact bad (h w (fun c mem => Classical.byContradiction (fun no => fail ⟨c,mem,no⟩)))
  · intro h w all
    apply Classical.byContradiction
    intro bad
    obtain ⟨c,mem,no⟩ := h w bad
    exact no (all c mem)
theorem exact (b : Nat) :
    m.budget b ↔ ∃ L p, m.cost L ≤ b ∧ ∀ w, ¬m.success p w → ∃ c ∈ L, ¬m.holds c w := by
  simp only [budget,hitting]

theorem noAssumption : (∃ p, m.robust [] p) ↔ ∃ p, ∀ w, m.success p w := by
  simp [robust]
theorem positive (pos : ∀ c, 0 < m.price c) :
    m.budget 0 ↔ ∃ p, ∀ w, m.success p w := by
  rw [← m.noAssumption]
  constructor
  · rintro ⟨L,p,b,h⟩
    cases L with
    | nil => exact ⟨p,h⟩
    | cons c l => simp [cost] at b;have := pos c;omega
  · rintro ⟨p,h⟩
    exact ⟨[],p,by simp [cost],h⟩
theorem free (L : List C) (complete : ∀ c, c ∈ L ↔ m.price c=0) :
    m.budget 0 ↔ ∃ p, m.robust L p := by
  have cheap (l : List C) : m.cost l=0 ↔ ∀ c ∈ l, m.price c=0 := by
    induction l with
    | nil => simp [cost]
    | cons a l ih => simp [cost] at ih ⊢;exact fun _ => by assumption
  constructor
  · rintro ⟨l,p,b,h⟩
    have z := (cheap l).mp (by omega)
    exact ⟨p,fun w a => h w (fun c e => a c ((complete c).mpr (z c e)))⟩
  · rintro ⟨p,h⟩
    exact ⟨L,p,Nat.le_of_eq ((cheap L).mpr (fun c => (complete c).mp)),h⟩

theorem essential [DecidableEq C] (L : List C) (p : P) (ok : m.robust L p) (c : C) :
    ¬m.robust (L.filter (fun j => decide (j ≠ c))) p ↔
      ∃ w, ¬m.success p w ∧ ¬m.holds c w ∧ ∀ j ∈ L, j ≠ c → m.holds j w := by
  classical
  simp only [robust,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro no
    obtain ⟨w,a⟩ := Classical.not_forall.mp no
    have b := Classical.not_imp.mp a
    refine ⟨w,b.2,?_,fun j h n => b.1 j ⟨h,n⟩⟩
    intro hc
    apply b.2
    apply ok w
    intro j h
    by_cases e : j=c
    · exact e.symm ▸ hc
    · exact b.1 j ⟨h,e⟩
  · rintro ⟨w,b,_,all⟩ h
    exact b (h w (fun j z => all j z.1 z.2))
end Model

variable {S X A : Type}
def models (d : W → Authority.Plant S X A) (hold : C → W → Prop)
    (fee : C → Nat) (h : ∃ w, ∀ c, hold c w) : Model W C (X → A) :=
  ⟨hold,fee,fun p w => (d w).Wins p,h⟩
theorem cannotFree (d : W → Authority.Plant S X A) (hold : C → W → Prop)
    (fee : C → Nat) (h : ∃ w, ∀ c, hold c w) (pos : ∀ c, 0 < fee c)
    (bad : ∃ w, (∀ s, ∃ x, (d w).see false s x ∧ (d w).see true s x) ∨
      (∀ s a b, ∃ t, (d w).effect s a t ∧ (d w).effect s b t)) :
    ¬(models d hold fee h).budget 0 := by
  intro zero
  obtain ⟨p,good⟩ := ((models d hold fee h).positive pos).mp zero
  obtain ⟨w,b⟩ := bad
  cases b with
  | inl e => exact (d w).noInformation e ⟨p,good w⟩
  | inr e => exact (d w).noPhysical e ⟨p,good w⟩
end Trust
