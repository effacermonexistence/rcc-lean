import Reset
namespace Window.Cap
open Meter Meter.Clock
variable {K : Type} (f : Nat → K) (C : Pool) (t h : Nat)

-- Earliest mismatch for each timer simultaneously deals with all pairs
-- using that timer, even though those pairs may have different deadlines.
def miss (u j : Nat) := f (u-j) ≠ f (t-j)

theorem earliest : ∃ e : Nat → Nat,∀ u j,miss f t u j →
    e u ≤ j ∧ miss f t u (e u) := by
  have w (u) : ∃ d,∀ j,miss f t u j → d ≤ j ∧ miss f t u d := by
    by_cases a : ∃ j,miss f t u j
    · obtain ⟨d,p,q⟩ := Info.attain _ a
      exact ⟨d,fun j r => ⟨q j r,p⟩⟩
    exact ⟨0,fun j r => False.elim (a ⟨j,r⟩)⟩
  exact Classical.axiomOfChoice w

def contains (R : List Nat) := ∀ u a,C u a → u∈R

theorem compress (R : List Nat) (all : contains C R) (L : List Nat)
    (bad : blocks f C t h L) :
    ∃ B : List Nat,B.length≤R.length ∧ blocks f C t h B := by
  obtain ⟨e,v⟩ := earliest f t
  refine ⟨R.map e,by simp,?_⟩
  intro x y a
  obtain ⟨j,_,b⟩ := bad _ _ a
  have r : j<x := Classical.byContradiction fun w => b (fun q => False.elim (w q))
  obtain ⟨⟨c,s⟩,⟨d,p,_⟩,_⟩ := a
  by_cases g : miss f t x j
  · obtain ⟨l,m⟩ := v _ _ g
    exact ⟨e x,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,all x c s,rfl⟩),
      fun z => m (z (by omega)).1⟩
  have o : miss f t y j := fun z => b (fun _ => ⟨Classical.byContradiction g,z⟩)
  obtain ⟨l,m⟩ := v _ _ o
  exact ⟨e y,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y,all y d p,rfl⟩),
      fun z => m (z (by omega)).2⟩

theorem saturate (R : List Nat) (all : contains C R) :
    inherits f C t h R.length ↔ ∀ k,inherits f C t h k := by
  refine ⟨?_,fun a => a _⟩
  intro v k
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,L,_,b⟩ := (threshold _ _ _ _ _).mp bad
  exact (threshold _ _ _ _ _).mpr ⟨x,compress f C t h R all L b⟩ v

theorem tight (n : Nat) :
    ∃ R : List Nat,R.length=n ∧ contains (Reset.pool n) R ∧
      ∀ k, (¬inherits lastBit (Reset.pool n) (n+2) 0 k ↔ R.length≤k) := by
  refine ⟨(List.range n).map (fun i => i+2),by simp,?_,by simpa using Reset.exactPeak n⟩
  rintro t j ⟨_,_,_⟩
  exact List.mem_map.mpr ⟨t-2,List.mem_range.mpr (by omega),by omega⟩
theorem full (a : inherits f C t h (t-1)) : Good (eye f) C t h := by
  rcases (allCuts f C t h _).mp ((Window.exact f C t h _).mp a) with z|b
  · exact .settled z
  obtain ⟨u,i,v,j,x,y,_,r,q,w,p⟩ :=
    b ((List.range (t-1)).map Nat.succ) (by simp)
  have l (d) (g : d<u) := p d (by
    by_cases z : d=0
    · exact List.mem_cons.mpr (.inl z)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨d-1,List.mem_range.mpr (by omega),by omega⟩)) g
  exact fromPair f ⟨u,i,v,j,x,y,w,⟨r,fun d b => (l d b).1⟩,
    q,fun d b => (l d b).1.trans (l d b).2.symm⟩

theorem every (a : Good (eye f) C t h) (k) : inherits f C t h k :=
  fun _ _ _ M p s w => transfer _ a M p s (fun i j c => (w i j c).1)

theorem finiteCut (R : List Nat) (all : contains C R) :
    inherits f C t h (min R.length (t-1)) ↔ Good (eye f) C t h := by
  refine ⟨?_,fun a => every _ _ _ _ a _⟩
  intro w
  apply full
  cases Nat.le_total R.length (t-1) with
  | inl b =>
    rw [Nat.min_eq_left b] at w
    exact (saturate _ _ _ _ R all).mp w _
  | inr b => rwa [Nat.min_eq_right b] at w
end Window.Cap
