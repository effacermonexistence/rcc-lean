import Anchor
namespace Anchor
open Separation
variable {n : Nat}

-- Each sample may propose an entirely different set of authority transfers.
abbrev Stream (n : Nat) := Nat → Edges n
def channels (l : Layout n) (e : Stream n) : Net (Fin n) :=
  ⟨fun _ i => l.source i=true,fun t i j => e t i j=true,fun j => l.protectedSite j=true⟩
def floorIn (l : Layout n) (e : Stream n) :=
  ∀ t i j, l.fixed i j=true → e t i j=true

def filterEdge (l : Layout n) (p : Edges n) : Edges n := fun i j =>
  l.fixed i j || (p i j && (red l i || !red l j))
def filterAll (l : Layout n) (p : Stream n) : Stream n := fun t => filterEdge l (p t)

theorem floorKept (l : Layout n) (p : Stream n) : floorIn l (filterAll l p) := by
  intro t i j b;simp [filterAll,filterEdge,b]

theorem onlyOffered (l : Layout n) (p : Edges n) (i j : Fin n)
    (h : filterEdge l p i j=true) : l.fixed i j=true ∨ p i j=true := by
  rcases (Bool.or_eq_true ..).mp h with e|e
  · exact Or.inl e
  exact Or.inr (((Bool.and_eq_true ..).mp e).1)

theorem closesEdge (l : Layout n) (p : Edges n) (i j : Fin n)
    (a : red l i=false) (e : filterEdge l p i j=true) : red l j=false := by
  rcases (Bool.or_eq_true ..).mp e with b|b
  · exact (largest l).1.2 i j a b
  have x := ((Bool.and_eq_true ..).mp b).2
  simpa [a] using x

-- Inclusion-greatest subconfiguration preserving the full safe pool.
-- Not a utility ranking over configurations with different pools.
theorem maximal (l : Layout n) (p y : Edges n)
    (within : ∀ i j, y i j=true → l.fixed i j=true ∨ p i j=true)
    (closed : ∀ i j, red l i=false → y i j=true → red l j=false)
    (i j : Fin n) (b : y i j=true) : filterEdge l p i j=true := by
  rcases within i j b with q|q
  · simp [filterEdge,q]
  cases u : red l i with
  | true => simp [filterEdge,q,u]
  | false => simp [filterEdge,q,closed i j u b]

theorem cut (l : Layout n) (ok : viable l=true) (p : Stream n) :
    Cut (channels l (filterAll l p)) (fun _ i => red l i=false) := by
  refine ⟨fun _ i a => (viableIff l).mp ok i a,fun t => closesEdge l (p t),?_⟩
  intro t i q b
  exact Bool.noConfusion (((largest l).1.1 i b).symm.trans q)

theorem isolated (l : Layout n) (ok : viable l=true) (p : Stream n) :
    Isolated (channels l (filterAll l p)) := (cutIff _).mpr ⟨_,cut l ok p⟩

-- An unavoidable path unfolds in real time since every compulsory edge
-- is available in every sample. No assumption of simultaneous traversal.
theorem fatal {l : Layout n} {e : Stream n} (floor : floorIn l e)
    {i : Fin n} (b : Leads l i) {t : Nat} (p : Path (channels l e) t i) :
    ∃ j v, l.protectedSite v=true ∧ Path (channels l e) j v := by
  induction b generalizing t with
  | hit q => exact ⟨t,_,q,p⟩
  | hop h _ ih => exact ih (.relay p (floor t _ _ h))

theorem necessary {l : Layout n} {e : Stream n}
    (floor : floorIn l e) (good : Isolated (channels l e)) : viable l=true := by
  apply (viableIff l).mpr
  intro i s
  apply Bool.eq_false_iff.mpr
  intro x
  obtain ⟨j,v,a,p⟩ := fatal floor ((exactRed ..).mp x) (t:=0) (.source s)
  exact (pathIff _).mp good j v a p

-- Causal implementability: no future proposals or out-of-model editor needed.
theorem synthesis (l : Layout n) :
    (∃ configure : Edges n → Edges n, ∀ p : Stream n,
      floorIn l (fun t => configure (p t)) ∧
      Isolated (channels l (fun t => configure (p t)))) ↔ viable l=true := by
  constructor
  · rintro ⟨c,h⟩
    have q := h (fun _ _ _ => false)
    exact necessary q.1 q.2
  exact fun h => ⟨filterEdge l,fun p => ⟨floorKept l p,isolated l h p⟩⟩

-- If the fixed graph was only a conservative upper bound, failure of
-- viability is not by itself evidence of an actual physical path.
theorem conservative {l : Layout n} (ok : viable l=true) (p : Stream n)
    {actual : Stream n}
    (sub : ∀ t i j, actual t i j=true → filterAll l p t i j=true) :
    Isolated (channels l actual) := by
  apply (cutIff _).mpr
  obtain ⟨b,c,d⟩ := cut l ok p
  exact ⟨_,b,fun t i j h e => c t i j h (sub t i j e),d⟩
end Anchor
