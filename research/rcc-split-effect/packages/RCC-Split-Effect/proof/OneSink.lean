import SidePrice
namespace OneSink

/- History is ghost state, never a decision input. "retired" is a
   durable terminal cut on a key, not merely a sender's stop request.
   Fresh and delayed offers, including retries at a new replica, all
   use this same linearization point and immutable identity. -/
structure State (K : Type) where
  effects : K → Nat
  spent : K → Bool
  retired : K → Bool

variable {K : Type}
def initial (K : Type) : State K :=
  ⟨fun _ => 0,fun _ => false,fun _ => false⟩

def fire (s : State K) (i : K) : Bool := !s.retired i && !s.spent i
def invariant (s : State K) : Prop :=
  (∀ i, s.effects i≤1) ∧
    ∀ i, s.retired i=false → (s.spent i).toNat=s.effects i

def transfer (s t : State K) :=
  (∀ i, t.effects i=s.effects i) ∧
  (∀ i, s.retired i=true → t.retired i=true) ∧
  (∀ i, t.retired i=false → t.spent i=s.spent i)

theorem start : invariant (initial K) :=
  ⟨fun _ => Nat.zero_le _,fun _ _ => rfl⟩

-- Restoration may drop a spent record only behind a persistent
-- terminal fence. No external copy may retain an independent writer.
theorem migrate {s t : State K} (valid : invariant s) (h : transfer s t) :
    invariant t := by
  constructor
  · intro i;rw [h.1];exact valid.1 i
  intro i active
  have prior : s.retired i=false := by
    apply Bool.eq_false_iff.mpr
    intro x
    have v := h.2.1 i x
    rw [active] at v;contradiction
  rw [h.2.2 i active,h.1];exact valid.2 i prior

-- Exact for a handoff with unchanged past and no re-opening. Both
-- duplicate prevention and service of an unspent live request matter.
theorem keepIff (s t : State K) (valid : invariant s)
    (past : ∀ i, t.effects i=s.effects i)
    (closed : ∀ i, s.retired i=true → t.retired i=true) :
    invariant t ↔ transfer s t := by
  refine ⟨?_,migrate valid⟩
  intro ok
  refine ⟨past,closed,?_⟩
  intro i active
  have old : s.retired i=false := by
    apply Bool.eq_false_iff.mpr
    intro h;have v := closed i h;rw [active] at v;contradiction
  have a := valid.2 i old
  have b := ok.2 i active
  rw [past] at b
  cases e : s.spent i <;> cases f : t.spent i <;> simp [e,f] at a b ⊢ <;> omega

variable [DecidableEq K]
def applyOnce (s : State K) (k : K) : State K where
  effects i := s.effects i + (if i=k then (fire s k).toNat else 0)
  spent i := s.spent i || (decide (i=k) && fire s k)
  retired := s.retired

theorem exact (s : State K) :
    invariant s ↔ (∀ i, s.effects i≤1) ∧
      (∀ i, s.retired i=false → (applyOnce s i).effects i=1) := by
  have part (i : K) (v : s.retired i=false) :
      (s.spent i).toNat=s.effects i ↔ (applyOnce s i).effects i=1 := by
    cases e : s.spent i <;> simp [applyOnce,fire,v,e] <;> omega
  exact and_congr_right (fun _ =>
    ⟨fun h i v => (part i v).mp (h i v),fun h i v => (part i v).mpr (h i v)⟩)

theorem attempt (s : State K) (ok : invariant s) (k : K) :
    invariant (applyOnce s k) := by
  constructor
  · intro i
    by_cases a : i=k
    · subst i
      cases h : s.retired k with
      | false => exact Nat.le_of_eq (((exact s).mp ok).2 k h)
      | true => simpa [applyOnce,fire,h] using ok.1 k
    simpa [applyOnce,a] using ok.1 i
  intro i live
  change s.retired i=false at live
  by_cases e : i=k
  · subst i
    rw [((exact s).mp ok).2 k live]
    cases h : s.spent k <;> simp [applyOnce,fire,live,h]
  simpa [applyOnce,e] using ok.2 i live

inductive Step : State K → State K → Prop where
  | offer (s : State K) (i : K) : Step s (applyOnce s i)
  | handoff {s t : State K} (h : transfer s t) : Step s t

inductive Chain : State K → State K → Prop where
  | nil (s) : Chain s s
  | next {s t u} : Chain s t → Step t u → Chain s u

theorem safe {s t : State K} (h : Chain s t) (seed : invariant s) : invariant t := by
  induction h with
  | nil => exact seed
  | next _ op ih =>
    cases op with
    | offer i => exact attempt _ ih i
    | handoff h => exact migrate ih h

theorem nondecreasing {s t : State K} (h : Chain s t) (i : K) :
    s.effects i ≤ t.effects i := by
  induction h with
  | nil => exact Nat.le_refl _
  | next _ op ih =>
    cases op with
    | offer j => exact Nat.le_trans ih (Nat.le_add_right ..)
    | handoff h => rw [h.1 i];exact ih

-- Any one live delivery attempt is sufficient. A network offering no
-- such attempt has no unconditional exactly-once liveness guarantee.
theorem delivered {x y : State K} (i : K) (prior : Chain (initial K) x)
    (live : x.retired i=false) (after : Chain (applyOnce x i) y) :
    y.effects i=1 := by
  have good := safe prior start
  have one := ((exact x).mp good).2 i live
  exact Nat.le_antisymm ((safe after (attempt _ good i)).1 i)
    (Nat.le_trans (Nat.le_of_eq one.symm) (nondecreasing after i))

theorem closed {x y : State K} (i : K) (h : Chain x y)
    (v : x.retired i=true) : y.retired i=true ∧ y.effects i=x.effects i := by
  induction h with
  | nil => exact ⟨v,rfl⟩
  | next _ op ih =>
    cases op with
    | offer j =>
      refine ⟨ih.1,?_⟩
      by_cases same : i=j
      · subst j;simpa [applyOnce,fire,ih.1] using ih.2
      simpa [applyOnce,same] using ih.2
    | handoff e => exact ⟨e.2.1 _ ih.1,(e.1 i).trans ih.2⟩

-- If the actual closure at T is observed only in the sender, this
-- premise has not been established at the shared receiver.
theorem noLater {x y : State K} (i : K) (h : Chain x y)
    (v : x.retired i=true) : fire y i=false := by
  simp [fire,(closed i h v).1]
end OneSink
