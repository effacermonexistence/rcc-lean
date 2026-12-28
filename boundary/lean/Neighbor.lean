import SideInformation

/-!
A fixed local question, not "guess an entire world" or "predict a future
input": what is the first bit of the immediate neighbor at the SAME tick T?
The target and world dynamics remain fixed when the observation time changes.
-/
namespace RCC.Sync.Neighbor
open RCC.Sync RCC.Sync.Line

def changeOne (f : Field) (r i : Int) : Cell :=
  if i = r then (!(f i).1,(f i).2) else f i

theorem xorDiff (a b c d : Bool) (h : a ≠ b) (e : c = d) : (a ^^ c) ≠ (b ^^ d) := by
  subst d
  cases a <;> cases b <;> cases c <;> simp_all

/-- Change one initial bit. The difference travels to the left boundary
of the cone at the maximal speed. There is no cancellation at the front. -/
theorem front (f : Field) (r : Int) (T : Nat) (x : Int) (position : x + T = r) :
    (atTick lattice f T x).1 ≠ (atTick lattice (changeOne f r) T x).1 ∧
    (atTick lattice f T x).2 = (atTick lattice (changeOne f r) T x).2 := by
  induction T generalizing x with
  | zero =>
    have h : x = r := by omega
    subst x
    simp [atTick,changeOne]
  | succ t ih =>
    obtain ⟨diff,eq⟩ := ih (x+1) (by omega)
    have left : atTick lattice f t (x-1) = atTick lattice (changeOne f r) t (x-1) := by
      apply propagates
      intro y bound
      simp [lattice,distance] at bound
      have ne : y ≠ r := by omega
      simp [changeOne,ne]
    exact ⟨xorDiff _ _ _ _ diff eq,congrArg Prod.fst left⟩

def neighbor (T : Nat) (f : Field) := (atTick lattice f T 1).1
def here (T : Nat) (f : Field) := atTick lattice f T 0
def twin (T : Nat) (f : Field) := changeOne f ((T : Int) + 1)

/-- For EVERY initial field, not just one bad pair: identical full past
cone, different NOW at x=1, and the difference arrives locally at T+1. -/
theorem twinAtEveryWorld (T : Nat) (f : Field) :
    cone lattice 0 T f = cone lattice 0 T (twin T f) ∧
    neighbor T f ≠ neighbor T (twin T f) ∧
    (here (T+1) f).1 ≠ (here (T+1) (twin T f)).1 := by
  refine ⟨(coneIff _ _ _ _ _).mpr ?_,
    (front f ((T : Int)+1) T 1 (by omega)).1,
    (front f ((T : Int)+1) (T+1) 0 (by omega)).1⟩
  intro y bound
  simp [lattice,distance] at bound
  have ne : y ≠ (T : Int) + 1 := by omega
  simp [twin,changeOne,ne]

/-- No causal computation of any size can always answer this fixed query.
A response at one of the two worlds must be wrong, not necessarily both. -/
theorem forcedPair (T : Nat) (f : Field) (rule : (Event lattice 0 T → Cell) → Bool) :
    rule (cone lattice 0 T f) ≠ neighbor T f ∨
    rule (cone lattice 0 T (twin T f)) ≠ neighbor T (twin T f) := by
  obtain ⟨same,diff,_⟩ := twinAtEveryWorld T f
  by_cases h : rule (cone lattice 0 T f) = neighbor T f
  · exact Or.inr fun e => diff (h.symm.trans ((congrArg rule same).trans e))
  · exact Or.inl h

theorem noInstant (T : Nat) : ¬ Syncs (cone lattice 0 T) (neighbor T) := by
  intro ok
  let f : Field := fun _ => (false,false)
  obtain ⟨same,diff,_⟩ := twinAtEveryWorld T f
  exact diff ((syncCriterion _ _).mp ok f _ same)

/-- T = t+1. The second bit at x=1 at T is the first bit sent from x=0
at t. Subtract that known bit by XOR from the first bit received at T+1. -/
theorem delayedDecoder (t : Nat) (f : Field) :
    ((here (t+2) f).1 ^^ (here t f).1) = neighbor (t+1) f := by
  have rel : (atTick lattice f (t+1) 1).2 = (here t f).1 := by
    change (atTick lattice f t (1-1)).1 = (atTick lattice f t 0).1
    rfl
  change (((atTick lattice f (t+1) 1).1 ^^ (atTick lattice f (t+1) 1).2) ^^
    (here t f).1) = (atTick lattice f (t+1) 1).1
  rw [rel,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

/-- Simultaneous discrimination fails even with the full cone. One tick
later two strictly local samples suffice to recover that SAME old bit.
This does not synchronize the new present. -/
theorem oneTick (t : Nat) :
    ¬ Syncs (cone lattice 0 (t+1)) (neighbor (t+1)) ∧
    Syncs (fun f => (here t f,here (t+2) f)) (neighbor (t+1)) ∧
    ¬ Syncs (cone lattice 0 (t+2)) (neighbor (t+2)) :=
  ⟨noInstant _,⟨fun z => some (z.2.1 ^^ z.1.1),fun f => congrArg some (delayedDecoder t f)⟩,
   noInstant _⟩

end RCC.Sync.Neighbor

#print axioms RCC.Sync.Neighbor.xorDiff
#print axioms RCC.Sync.Neighbor.front
#print axioms RCC.Sync.Neighbor.twinAtEveryWorld
#print axioms RCC.Sync.Neighbor.forcedPair
#print axioms RCC.Sync.Neighbor.noInstant
#print axioms RCC.Sync.Neighbor.delayedDecoder
#print axioms RCC.Sync.Neighbor.oneTick
