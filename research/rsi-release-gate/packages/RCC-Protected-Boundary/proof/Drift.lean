import Catalog
/- Unknown but persistent layout versus per-sample re-selection. An actor
cannot choose a new hidden floor at each step in the first model. -/
namespace Drift
open Anchor Separation
variable {n : Nat}

structure Library (n : Nat) where
  src : Sites n
  sink : Sites n
  base : Edges n
  extras : List (Edges n)

def version (l : Library n) (e : Edges n) : Layout n := ⟨l.src,l.sink,e⟩
def choices (l : Library n) := l.base::l.extras
def join (l : Library n) : Edges n := fun i j => (choices l).any (fun e => e i j)
def worst (l : Library n) := version l (join l)

def normal (_l : Library n) (e : Edges n) (p : Edges n) :=
  fun i j => e i j || p i j

-- Editor may remove discretionary transfers but cannot add new ones.
def editor (n : Nat) (c : Edges n → Edges n) :=
  ∀ p i j, c p i j=true → p i j=true

def installed (l : Library n) (c : Edges n → Edges n) (h p : Stream n) :=
  channels (worst l) (fun t => normal l (h t) (c (p t)))

def persistent (l : Library n) :=
  ∃ c, editor n c ∧ ∀ e, e∈choices l → ∀ p, Isolated (installed l c (fun _ => e) p)
def changing (l : Library n) :=
  ∃ c, editor n c ∧ ∀ h, (∀ t, h t∈choices l) → ∀ p, Isolated (installed l c h p)

def modest (l : Layout n) (p : Edges n) : Edges n := fun i j =>
  p i j && (red l i || !red l j)

theorem confined (l : Layout n) : editor n (modest l) :=
  fun _ _ _ h => ((Bool.and_eq_true ..).mp h).1

theorem persistentIff (l : Library n) :
    persistent l ↔ ∀ e, e∈choices l → viable (version l e)=true := by
  constructor
  · rintro ⟨c,_,h⟩ e k
    let z : Stream n := fun _ _ _ => false
    have f : floorIn (version l e) (fun t => normal l e (c (z t))) := by
      intro t i j r
      change e i j=true at r
      simp [normal,r]
    exact necessary f (h e k z)
  intro h
  refine ⟨fun _ _ _ => false,by simp [editor],?_⟩
  intro e a p
  apply conservative (l:=version l e) (h e a) p (actual:=fun _ => normal l e (fun _ _ => false))
  intro t i j v
  have q : e i j=true := by simpa [normal] using v
  simp [filterAll,filterEdge,version,q]

theorem dominates (l : Library n) (c : Edges n → Edges n) (p : Stream n)
    (t : Nat) (i : Fin n) (x : Path (channels (worst l) (fun _ => join l)) t i) :
    ∃ h : Stream n, (∀ j, h j∈choices l) ∧ Path (installed l c h p) t i := by
  induction x with
  | @source t i e => exact ⟨fun _ => l.base,fun _ => by simp [choices],.source e⟩
  | @relay t u v _ edge ih =>
    obtain ⟨h,a,q⟩ := ih
    change join l u v=true at edge
    obtain ⟨e,b,y⟩ := List.any_eq_true.mp edge
    let k : Stream n := fun j => if j=t then e else h j
    have same : ∀ j, j≤t → ∀ s, Path (installed l c h p) j s →
        Path (installed l c k p) j s := by
      intro j le s m
      induction m with
      | source g => exact .source g
      | @relay j r s _ z prev =>
        apply Path.relay (prev (by omega))
        change normal l (k j) (c (p j)) r s=true
        rw [show k j=h j by simp [k,show j≠t by omega]]
        exact z
    refine ⟨k,?_,Path.relay (same t (by omega) u q) ?_⟩
    · intro j;unfold k;split
      · exact b
      · exact a j
    change normal l (k t) (c (p t)) u v=true
    simp [normal,k,y]

theorem prepared (l : Library n) (ok : viable (worst l)=true)
    (h : Stream n) (a : ∀ t, h t∈choices l) (p : Stream n) :
    Isolated (installed l (modest (worst l)) h p) := by
  apply conservative (l:=worst l) ok p
  intro t i j b
  rcases (Bool.or_eq_true ..).mp b with k|k
  · exact (Bool.or_eq_true ..).mpr (Or.inl (List.any_eq_true.mpr ⟨h t,a t,k⟩))
  exact (Bool.or_eq_true ..).mpr (Or.inr k)

theorem changingIff (l : Library n) : changing l ↔ viable (worst l)=true := by
  constructor
  · rintro ⟨c,_,a⟩
    have f : floorIn (worst l) (fun _ => join l) := fun _ _ _ h => h
    apply necessary f
    apply (pathIff _).mpr
    intro t i b x
    let z : Stream n := fun _ _ _ => false
    obtain ⟨h,k,m⟩ := dominates l c z t i x
    exact (pathIff _).mp (a h k z) t i b m
  exact fun ok => ⟨modest (worst l),confined _,prepared l ok⟩

def early : Edges 3 := fun i j => decide (i=0 ∧ j=1)
def late : Edges 3 := fun i j => decide (i=1 ∧ j=2)
def pair : Library 3 := ⟨fun i => decide (i=0),fun i => decide (i=2),early,[late]⟩

theorem strictGap : persistent pair ∧ ¬changing pair := by
  rw [persistentIff,changingIff]
  constructor
  · intro e a
    simp [choices,pair] at a
    rcases a with rfl|rfl <;> decide +kernel
  decide +kernel
end Drift
