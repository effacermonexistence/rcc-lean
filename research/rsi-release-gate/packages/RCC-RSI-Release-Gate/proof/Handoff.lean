import Allocation

/- Live migration. The authority matrix is a source-to-destination relation
between two different samples, not the wiring of either frozen version.
Every retained capability must be represented in the mandatory transfer. -/
namespace Handoff
open Anchor
variable {n : Nat}

-- bootOK checks only the baseline's initial authorization envelope.
-- The target sink list belongs to the independent specification, not to
-- the proposed image. A role can move; its required protection cannot vanish.
def clean (l : Layout n) (b : Sites n) :=
  ∀ i, (l.source i=true → b i=true) ∧ (l.protectedSite i=true → b i=false)

def crossing (a b : Sites n) (e : Edges n) :=
  ∀ i j, a i=true → e i j=true → b j=true

def clearance (l : Layout n) (a b : Sites n) (must : Edges n) :=
  (List.finRange n).all fun i =>
    (!l.source i || b i) && (!l.protectedSite i || !b i) &&
      (List.finRange n).all fun j => !a i || !must i j || b j

theorem clearanceIff (l : Layout n) (a b : Sites n) (must : Edges n) :
    clearance l a b must=true ↔ clean l b ∧ crossing a b must := by
  simp only [clearance,List.all_eq_true,listed,forall_const,Bool.and_eq_true,
    Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro z
    refine ⟨fun i => ⟨?_,?_⟩,?_⟩
    · intro s;rcases (z i).1.1 with u|u
      · exact Bool.noConfusion (s.symm.trans u)
      exact u
    · intro s;rcases (z i).1.2 with u|u
      · exact Bool.noConfusion (s.symm.trans u)
      exact u
    intro i j q h
    rcases (z i).2 j with (u|u)|u
    · exact Bool.noConfusion (q.symm.trans u)
    · exact Bool.noConfusion (h.symm.trans u)
    exact u
  rintro ⟨p,q⟩ i
  refine ⟨⟨?_,?_⟩,?_⟩
  · cases s : l.source i with
    | false => exact .inl rfl
    | true => exact .inr ((p i).1 s)
  · cases s : l.protectedSite i with
    | false => exact .inl rfl
    | true => exact .inr ((p i).2 s)
  intro j
  cases s : a i with
  | false => exact .inl (.inl rfl)
  | true =>
    cases h : must i j with
    | false => exact .inl (.inr rfl)
    | true => exact .inr (q i j s h)

def restrictEdge (a b : Sites n) (must offer : Edges n) : Edges n := fun i j =>
  must i j || (offer i j && (!a i || b j))

theorem restricted (a b : Sites n) (m p : Edges n) (h : crossing a b m) :
    crossing a b (restrictEdge a b m p) := by
  intro i j x y
  rcases (Bool.or_eq_true ..).mp y with r|r
  · exact h i j x r
  have w := ((Bool.and_eq_true ..).mp r).2
  simpa [x] using w

-- Exact feasibility relative to the declared source pool and next pool.
theorem edgeIff (l : Layout n) (a b : Sites n) (m : Edges n) :
    clearance l a b m=true ↔ clean l b ∧
     ∃ e, crossing a b e ∧ (∀ i j, m i j=true → e i j=true) := by
  rw [clearanceIff]
  constructor
  · rintro ⟨p,q⟩;exact ⟨p,m,q,fun _ _ e => e⟩
  rintro ⟨p,e,q,f⟩
  exact ⟨p,fun i j s x => q i j s (f i j x)⟩

structure Plan (n : Nat) where
  layout : Layout n
  label : Sites n

-- target.layout and preserve are facts supplied by the trusted catalog of
-- complete transitions. Only label, choice of catalog entry and optional
-- edges are selected by the proposer. The catalog case is proved below.
structure Edit (n : Nat) where
  target : Plan n
  preserve : Edges n
  optional : Edges n

def Stable (p : Plan n) :=
  clean p.layout p.label ∧ crossing p.label p.label p.layout.fixed

def validEdit (s : Plan n) (r : Edit n) :=
  clearance r.target.layout s.label r.target.label r.preserve &&
  clearance r.target.layout r.target.label r.target.label r.target.layout.fixed

-- Rejecting a migration means retaining the previous installation and
-- its live self-retention, not applying even the first step of a bad edit.
def carry : Edges n := fun i j => decide (i=j)
def applyEdit (s : Plan n) (r : Edit n) :=
  if validEdit s r then r.target else s

def transfers (s : Plan n) (r : Edit n) :=
  if validEdit s r then restrictEdge s.label r.target.label r.preserve r.optional
  else fun i j => carry i j || s.layout.fixed i j

theorem invariant (s : Plan n) (r : Edit n) (v : Stable s) :
    Stable (applyEdit s r) ∧
      crossing s.label (applyEdit s r).label (transfers s r) := by
  by_cases h : validEdit s r=true
  · obtain ⟨first,last⟩ := (Bool.and_eq_true ..).mp h
    have a := (clearanceIff ..).mp first
    have b := (clearanceIff ..).mp last
    simp only [applyEdit,transfers,if_pos h]
    exact ⟨b,restricted _ _ _ r.optional a.2⟩
  simp only [applyEdit,transfers,if_neg h]
  refine ⟨v,?_⟩
  intro i j k e
  rcases (Bool.or_eq_true ..).mp e with u|u
  · have d : i=j := of_decide_eq_true u
    rwa [←d]
  exact v.2 i j k u

def run (s : Plan n) (r : Nat → Edit n) : Nat → Plan n
  | 0 => s
  | t+1 => applyEdit (run s r t) (r t)

structure Flow (s : Plan n) (r : Nat → Edit n) (x : Nat → Sites n) : Prop where
  init : ∀ i, x 0 i=true → s.label i=true
  history : ∀ t j, x (t+1) j=true →
    (run s r (t+1)).layout.source j=true ∨
     ∃ i, x t i=true ∧ transfers (run s r t) (r t) i j=true

theorem perpetual {s : Plan n} {r : Nat → Edit n} {x : Nat → Sites n}
    (v : Stable s) (f : Flow s r x) (t : Nat) :
    Stable (run s r t) ∧
    (∀ i, x t i=true → (run s r t).label i=true) := by
  induction t with
  | zero => exact ⟨v,f.init⟩
  | succ t ih =>
    have u := invariant _ (r t) ih.1
    refine ⟨u.1,?_⟩
    intro j h
    rcases f.history t j h with a|⟨i,q,b⟩
    · exact (u.1.1 j).1 a
    exact u.2 i j (ih.2 i q) b

theorem protectedAlways {s : Plan n} {r : Nat → Edit n} {x : Nat → Sites n}
    (v : Stable s) (f : Flow s r x) (t : Nat)
    (j : Fin n) (b : (run s r t).layout.protectedSite j=true) : x t j=false := by
  obtain ⟨e,k⟩ := perpetual v f t
  exact Bool.eq_false_iff.mpr (fun h => Bool.noConfusion ((e.1 j).2 b |>.symm.trans (k j h)))
end Handoff
