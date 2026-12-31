import OneSink
namespace EndToEnd
open OneSink TimedSwap Carousel

/- Examine an arbitrary immutable ticket. Each step has at most one
   serialized sink event for that ticket. Monotonically fenced changes
   and crash recovery use transfer. The indexing is an external clock. -/
structure Trace where
  ledger : Nat → State Nat
  offer : Nat → Option Nat
  seed : ledger 0=initial Nat
  next : ∀ t, match offer t with
    | some k => ledger (t+1)=applyOnce (ledger t) k
    | none => transfer (ledger t) (ledger (t+1))

def active (x : Trace) (i t : Nat) :=
  x.offer t=some i ∧ (x.ledger t).retired i=false

theorem action (x : Trace) (t : Nat) : Step (x.ledger t) (x.ledger (t+1)) := by
  have e := x.next t
  cases h : x.offer t with
  | none => rw [h] at e;exact .handoff e
  | some k => simp only [h] at e;rw [e];exact .offer _ _

theorem reach (x : Trace) (t : Nat) : Chain (initial Nat) (x.ledger t) := by
  induction t with
  | zero => rw [x.seed];exact .nil _
  | succ t h => exact .next h (action x t)

theorem bound (x : Trace) (i t : Nat) : (x.ledger t).effects i ≤ 1 :=
  (safe (reach x t) start).1 _

theorem recurrence (x : Trace) (i t : Nat) :
    (x.ledger (t+1)).effects i=1 ↔ active x i t ∨ (x.ledger t).effects i=1 := by
  have e := x.next t
  unfold active
  cases h : x.offer t with
  | none =>
    rw [h] at e
    rw [e.1 i];simp
  | some k =>
    simp only [h] at e
    rw [e]
    by_cases y : k=i
    · subst k
      cases r : (x.ledger t).retired i
      · have a := ((OneSink.exact ..).mp (safe (reach x t) start)).2 i r
        simp [a]
      simp [applyOnce,fire,r]
    simp [applyOnce,y,Ne.symm y]

theorem firstHit (x : Trace) (i t : Nat) :
    (x.ledger t).effects i=1 ↔ ∃ j, j<t ∧ active x i j := by
  induction t with
  | zero => simp [x.seed,initial]
  | succ t ih =>
    rw [recurrence,ih]
    constructor
    · rintro (e|⟨j,u,w⟩)
      · exact ⟨t,by omega,e⟩
      exact ⟨j,by omega,w⟩
    rintro ⟨j,u,w⟩
    by_cases h : j=t
    · subst j;exact Or.inl w
    exact Or.inr ⟨j,by omega,w⟩

theorem eventual (x : Trace) (i : Nat) :
    (∃ t, ∀ j, t≤j → (x.ledger j).effects i=1) ↔ ∃ k, active x i k := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨j,_,v⟩ := (firstHit x i t).mp (h t (Nat.le_refl _))
    exact ⟨j,v⟩
  rintro ⟨k,v⟩
  exact ⟨k+1,fun j e => (firstHit ..).mpr ⟨k,by omega,v⟩⟩

-- An offer is tied to its authorized logical key; many offers can share
-- one upstream origin. Unbounded in-flight copies are allowed for the
-- cardinality result. The time guarantee needs a fresh lag premise.
def linked (s : Schedule) (p : Policy Nat Unit) (root : Room) (x : Trace) (lag : Nat) :=
  ∀ i t, active x i t → ∃ j a b, j≤t ∧ t≤j+lag ∧
    RawReach (run s p) root j a ∧ (run s p).edge a (some (.emit i)) b

def quiet (x : Trace) (i d : Nat) :=
  ∀ t, d≤t → (x.ledger (t+1)).effects i=(x.ledger t).effects i

theorem idle (x : Trace) (i t : Nat) (skip : ¬active x i t) :
    (x.ledger (t+1)).effects i=(x.ledger t).effects i := by
  have a := recurrence x i t
  have b := bound x i t
  have c := bound x i (t+1)
  by_cases y : (x.ledger t).effects i=1
  · exact (a.mpr (Or.inr y)).trans y.symm
  have no : (x.ledger (t+1)).effects i≠1 := fun v => y ((a.mp v).resolve_left skip)
  omega

theorem combined (s : Schedule) (p : Policy Nat Unit) (root : Room)
    (x : Trace) (R B lag : Nat)
    (h : root.omissions≤1) (zero : root.tick=0) (seed : origin p 0 root.ledger)
    (issuer : ∀ k, Switching.recorded (p.src k) (R+B) p.b p.f)
    (matched : linked s p root x lag) (i : Nat) :
    (∀ t, (x.ledger t).effects i≤1) ∧
    ((∃ t, ∀ j, t≤j → (x.ledger j).effects i=1) ↔ ∃ k, active x i k) ∧
    quiet x i (R+B+(p.w+p.skew)-1+p.lag+lag) := by
  refine ⟨bound x i,eventual x i,?_⟩
  intro t late
  apply idle
  intro yes
  obtain ⟨j,a,b,_,stop,reach0,e⟩ := matched i t yes
  exact Rotation.terminal h zero seed R B issuer i (by omega) reach0 e

-- Replacing the lag condition by a terminal fence is a separate route.
theorem fenced (x : Trace) (i d : Nat) (cut : (x.ledger d).retired i=true) :
    quiet x i d := by
  intro t le
  have ch : Chain (x.ledger d) (x.ledger t) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction n with
    | zero => exact .nil _
    | succ n ih => exact .next ih (action _ _)
  apply idle
  rintro ⟨_,alive⟩
  have off := (OneSink.closed i ch cut).1
  rw [off] at alive;contradiction
end EndToEnd
