import HistoryBinding
namespace Horizon
open Refinement Anchor
variable {n : Nat} {S U Y : Type}

-- A shortest reachable-state test suffices when *all* concrete state is
-- accounted for, not just when the exposed register width is known.
def byDepth (m : Machine (Fin n) S U Y) (x : Fin n) (k : Nat) (i : Fin n) :=
  ∃ h : List U, h.length≤k ∧ after m x h=i
noncomputable def marked (m : Machine (Fin n) S U Y) (x : Fin n) (k : Nat) : Sites n := by
  classical
  exact fun i => decide (byDepth m x k i)

theorem seen (m : Machine (Fin n) S U Y) (x : Fin n) (k : Nat) (i : Fin n) :
    marked m x k i=true ↔ byDepth m x k i := by
  classical
  simp [marked]

theorem increase {a b : Sites n} (inc : ∀ i, a i=true → b i=true)
    {y : Fin n} (aa : a y=false) (bb : b y=true) : size a < size b := by
  unfold size
  apply strictCount _ y.val y.isLt
  · simpa [bits] using aa
  · simpa [bits] using bb
  intro j h
  simpa [bits,h] using inc ⟨j,h⟩

theorem short (m : Machine (Fin n) S U Y) (x : Fin n) (history : List U) :
    ∃ k : List U, k.length<n ∧ after m x k=after m x history := by
  apply Classical.byContradiction;intro bad
  have grow : ∀ j, j<n → size (marked m x j)<size (marked m x (j+1)) := by
    intro j jn
    have inc : ∀ y, marked m x j y=true → marked m x (j+1) y=true := by
      intro y e
      obtain ⟨k,u,p⟩ := (seen ..).mp e
      exact (seen ..).mpr ⟨k,by omega,p⟩
    have h : ¬∀ y, byDepth m x (j+1) y → byDepth m x j y := by
      intro no
      have capped : ∀ v : List U, byDepth m x j (after m x v) := by
        intro v
        induction v with
        | nil => exact ⟨[],by simp,rfl⟩
        | cons u v ih =>
          obtain ⟨k,l,p⟩ := ih
          exact no _ ⟨u::k,by simp;omega,by rw [after,after,p]⟩
      obtain ⟨k,l,e⟩ := capped history
      exact bad ⟨k,by omega,e⟩
    apply Classical.byContradiction
    intro small
    apply h
    intro y hy
    cases e : marked m x j y with
    | true => exact (seen ..).mp e
    | false => exact False.elim (small (increase inc e ((seen ..).mpr hy)))
  have first : size (fun _ : Fin n => false)<size (marked m x 0) :=
    increase (by simp) (y:=x) rfl ((seen ..).mpr ⟨[],by simp,rfl⟩)
  have bound : ∀ j, j≤n → j<size (marked m x j) := by
    intro j
    induction j with
    | zero => intro;omega
    | succ j ih =>
      intro k;have b := ih (by omega);have a := grow j (by omega);omega
  have v := bound n (by omega)
  exact Nat.not_lt_of_ge (Window.bounded (bits (marked m x n)) n) v

def tested {X : Type} (m : Machine X S U Y) (spec : S → U → S × Y) (d : Nat) :=
  ∀ x, m.start x → ∀ h : List U, h.length<d → ∀ u,
    observed m (after m x h) u=spec (m.view (after m x h)) u

theorem cutoff (m : Machine (Fin n) S U Y) (spec : S → U → S × Y) :
    allRuns m spec ↔ tested m spec n := by
  rw [localIff]
  constructor
  · intro ok x a h _ u
    exact ok _ ⟨x,h,a,rfl⟩ u
  rintro ok y ⟨x,h,b,rfl⟩ u
  obtain ⟨k,l,v⟩ := short m x h
  rw [← v]
  exact ok x b k l u

-- Tight: a saturating counter with n+1 states agrees on all tests of
-- length at most n, and emits unexpectedly on the next input.
def counter (n : Nat) : Machine (Fin (n+1)) Unit Unit Bool where
  start i := i.val=0
  view _ := ()
  step i _ := ⟨min (i.val+1) n,by omega⟩
  event i _ := decide (i.val=n)

def blank (_ _ : Unit) := ((),false)
theorem distance (n : Nat) (x : Fin (n+1)) (a : x.val=0) (h : List Unit) :
    (after (counter n) x h).val=min h.length n := by
  induction h with
  | nil => simp [after,a]
  | cons u h ih =>
    rw [after]
    change min ((after (counter n) x h).val+1) n=_
    rw [ih,List.length_cons];omega

theorem sharp (n : Nat) :
    tested (counter n) blank n ∧ ¬allRuns (counter n) blank := by
  constructor
  · intro x a h l u
    have d := distance n x a h
    have k : (after (counter n) x h).val≠n := by omega
    apply Prod.ext
    · rfl
    exact decide_eq_false k
  intro all
  let h := List.replicate n ()
  let i : Fin (n+1) := ⟨0,by omega⟩
  have d : (after (counter n) i h).val=n := by
    rw [distance n i rfl];simp [h]
  have q := congrArg Prod.snd ((cutoff (counter n) blank).mp all i rfl h
      (by simp [h]) ())
  change decide ((after (counter n) i h).val=n)=false at q
  simp [d] at q
end Horizon
