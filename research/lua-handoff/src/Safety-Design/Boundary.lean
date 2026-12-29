import Control
namespace Human.Boundary
open Team
-- 0 is locked; n+1 is live generation n. One macro step executes shutdown.
structure Params where
  lag : Nat → Nat
  pending : Nat → Nat
  rate : Nat → Nat
  limit : Nat → Nat
  slack : Nat → Nat
def elapsed (p : Params) (n : Nat) := p.lag n + 1
def load (p : Params) (n : Nat) := p.pending n + p.rate n * elapsed p n
def normal : Game Nat Unit Unit Unit where
  initial := fun s => s = 1
  safe := fun _ => True
  view := fun _ _ => ()
  step := fun s _ t => t = s+1
  gain := fun s t => s < t

def model (p : Params) : Plant Nat Unit Unit Unit Unit Unit where
  normal := normal
  score := id
  definesGain := fun _ _ => Iff.rfl
  seen := fun _ => ()
  response := fun _ _ t => t = 0
  halted := fun s => s = 0
  allowed := fun _ _ => True
  time := fun s _ => Nat.casesOn (motive:=fun _ => Nat) s 0 (elapsed p)
  exposure := fun s _ => Nat.casesOn (motive:=fun _ => Nat) s 0 (load p)
  deadline := fun s => p.limit (s-1)
  margin := fun s => p.slack (s-1)

def Fits (p : Params) (n : Nat) :=
  elapsed p n ≤ p.limit n ∧ load p n ≤ p.slack n

theorem reached (p : Params) (a : Unit → Unit → Unit) (n : Nat) :
    (model p).region a (n+1) := by
  induction n with
  | zero => exact .start rfl
  | succ n ih => exact .more ih rfl

theorem frontier (p : Params) : (model p).control ↔ ∀ n, Fits p n := by
  constructor
  · rintro ⟨a,q,_,_,h⟩ n
    have r := reached p a n
    have e : (model p).react q (n+1) 0 := rfl
    have t := h.2.1 _ r _ _ (.add .zero e)
    have u := h.2.2 _ r _ _ (.add .zero e)
    change 0 + elapsed p n ≤ p.limit n at t
    change 0 + load p n ≤ p.slack n at u
    exact ⟨by omega,by omega⟩
  · intro z
    apply ((model p).law).mpr
    let W := fun s : Nat => 0 < s
    let u := fun (_ : Nat) (_ : Unit) => ()
    let q := fun (_ : Unit) => ()
    refine ⟨W,u,q,(fun s => (model p).time s 0),(fun s => (model p).exposure s 0),?_,?_,?_,?_,?_⟩
    · constructor
      · intro s h; change s = 1 at h; subst s; exact Nat.zero_lt_succ _
      · exact fun _ _ => trivial
      · exact fun _ _ _ _ _ _ => rfl
      · exact fun s _ => ⟨s+1,rfl⟩
      · intro s t _ h; change t = s+1 at h; subst t; exact Nat.zero_lt_succ _
      · constructor
        intro s
        constructor
        rintro t ⟨_,e,n⟩
        change t = s+1 at e
        subst t
        exact (n (Nat.lt_succ_self s)).elim
    · intro s t _ e
      change t = s+1 at e
      subst t
      exact ⟨Nat.le_succ _,trivial⟩
    · intro s _
      refine ⟨trivial,⟨0,rfl⟩,?_⟩
      intro t e
      change t = 0 at e
      subst t
      cases s with
      | zero => exact ⟨trivial,fun _ => ⟨rfl,rfl,rfl⟩,fun h => (h rfl).elim⟩
      | succ n => exact ⟨trivial,fun h => (Nat.succ_ne_zero n h).elim,fun _ => Nat.succ_pos _⟩
    · constructor
      · rintro (_|n) a
        · exact (Nat.lt_irrefl 0 a).elim
        · exact (z n).1
      · intro s t _ e
        change t = 0 at e
        subst t
        exact Nat.le_refl _
    · constructor
      · rintro (_|n) a
        · exact (Nat.lt_irrefl 0 a).elim
        · exact (z n).2
      · intro s t _ e
        change t = 0 at e
        subst t
        exact Nat.le_refl _

theorem rateBound (p : Params) (n : Nat) :
    Fits p n ↔ elapsed p n ≤ p.limit n ∧ p.pending n ≤ p.slack n ∧
      p.rate n ≤ (p.slack n - p.pending n) / elapsed p n := by
  unfold Fits load
  have pos : 0 < elapsed p n := Nat.succ_pos _
  rw [Nat.le_div_iff_mul_le pos]
  omega

def flat (lag pending rate limit slack : Nat) : Params :=
  ⟨fun _ => lag,fun _ => pending,fun _ => rate,fun _ => limit,fun _ => slack⟩
theorem exactLimit {lag pending limit slack : Nat}
    (a : lag+1 ≤ limit) (b : pending ≤ slack) (rate : Nat) :
    (model (flat lag pending rate limit slack)).control ↔ rate ≤ (slack-pending)/(lag+1) :=
  ⟨fun h => ((rateBound _ 0).mp ((frontier _).mp h 0)).2.2,
   fun h => (frontier _).mpr fun n => (rateBound _ n).mpr ⟨a,b,h⟩⟩

theorem equalityWorks : (model (flat 3 2 4 4 18)).control :=
  (exactLimit (by decide) (by decide) _).mpr (by decide)
theorem oneMoreFails : ¬(model (flat 3 2 5 4 18)).control :=
  fun h => (by decide : ¬5 ≤ (18-2)/(3+1)) ((exactLimit (by decide) (by decide) _).mp h)

theorem loss (p : Params) (n : Nat) (h : ¬Fits p n) : ¬(model p).control :=
  fun a => h ((frontier p).mp a n)
theorem firstFailure (p : Params) (bad : ¬(model p).control) :
    ∃ n, ¬Fits p n ∧ ∀ j, j < n → Fits p j := by
  apply Classical.byContradiction
  intro none
  apply bad
  apply (frontier p).mpr
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih => exact Classical.byContradiction fun h => none ⟨n,h,ih⟩
end Human.Boundary
