import SplitPlant
namespace Restart
open SplitPlant ReadCut SampleClock

-- n counts completed recovery rounds. The next version may change all
-- budgets or the log. The plant, identity and admissibility contract stay.
structure Run where
  state : Nat → State
  cycle : Nat → Cycle
  budget : Nat → Budget
  reports : Nat → Word
  seed : exposure (state 0) ≤ 1
  observed : ∀ n, admissible (state n) (cycle n) (budget n) (reports n)
  next : ∀ n, state (n+1)=execute (state n) (cycle n) (budget n) (reports n)

theorem possible (x : State) (r : Cycle) (c : Budget) :
    ∃ w, admissible x r c w := by
  let v := fact x r
  let w : Word := List.replicate (cost c) (some v)
  have l : w.length=cost c := List.length_replicate
  refine ⟨w,by omega,rfl,?_,0,0,Nat.zero_le _,Nat.zero_le _,?_⟩
  · simp [w,List.count_replicate]
  change errors (0+0) v w ≤ (if v then c.a else c.b)
  simp [w,errors,List.count_replicate]

theorem invariant (z : Run) (n : Nat) : exposure (z.state n)≤1 := by
  induction n with
  | zero => exact z.seed
  | succ n ih => rw [z.next];exact safe ih (z.observed n)
theorem unit (z : Run) (n : Nat) : (z.state n).paid≤1 :=
  Nat.le_trans (Nat.le_add_right ..) (invariant z n)

theorem historical (z : Run) (n : Nat) :
    (z.state n).paid=1 ↔ (z.state 0).paid=1 ∨ ∃ j, j<n ∧ hit (z.state j) (z.cycle j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b := unit z n
    have a := unit z (n+1)
    have rule := progress (z.observed n)
    rw [←z.next] at rule
    constructor
    · intro k
      rcases rule.mp (by omega) with g|e
      · rcases ih.mp (by omega) with h|⟨i,l,w⟩
        · exact .inl h
        exact .inr ⟨i,by omega,w⟩
      exact .inr ⟨n,by omega,e⟩
    intro g
    have p : 0<(z.state (n+1)).paid := by
      apply rule.mpr
      rcases g with h|⟨i,l,u⟩
      · have eq := ih.mpr (.inl h);omega
      by_cases v : i=n
      · subst i;exact .inr u
      have eq := ih.mpr (.inr ⟨i,by omega,u⟩);omega
    omega

theorem eventual (z : Run) :
    (∃ t, ∀ n, t≤n → (z.state n).paid=1) ↔
      (z.state 0).paid=1 ∨ ∃ j, hit (z.state j) (z.cycle j) := by
  constructor
  · rintro ⟨t,h⟩
    rcases (historical z t).mp (h t (Nat.le_refl _)) with k|⟨j,_,g⟩
    · exact .inl k
    exact .inr ⟨j,g⟩
  rintro (p|⟨j,k⟩)
  · exact ⟨0,fun n _ => (historical z n).mpr (.inl p)⟩
  exact ⟨j+1,fun n ge => (historical z n).mpr (.inr ⟨j,ge,k⟩)⟩

def quiet (z : Run) (d : Nat) :=
  ∀ n, d≤n → (z.state (n+1)).paid=(z.state n).paid

theorem stopped (z : Run) (d : Nat)
    (off : ∀ j, d≤j → (z.cycle j).permission=false) : quiet z (d+1) := by
  intro n le
  cases n with
  | zero => omega
  | succ k =>
    have a := (closed (z.state k) (z.cycle k) (z.budget k) (z.reports k) (off k (by omega))).2
    rw [←z.next] at a
    rw [z.next (k+1),(closed _ _ _ _ (off _ (by omega))).1]
    simp [settled,a]

theorem fenced (z : Run) (d : Nat)
    (off : ∀ j, d≤j → (z.cycle j).permission=false)
    (cut : ∀ j, d≤j → (z.cycle j).finishOld=false) : quiet z d := by
  intro n le
  rw [z.next];exact (frozen _ _ _ _ (off _ le) (cut _ le)).1

-- A valid example reaches the extra round, with no new dispatch.
def drain : Cycle := ⟨true,false,.lost,false⟩
def pending : State := ⟨0,true,false⟩
def oneWord : Word := [some true]
def done : State := ⟨1,false,false⟩
def draining : Run where
  state := fun n => if n=0 then pending else done
  cycle := fun _ => drain
  budget := fun _ => silent
  reports := fun _ => oneWord
  seed := by decide
  observed := by
    intro n
    cases n <;> exact ⟨Nat.le_refl _,rfl,by decide,0,0,by decide,by decide,Nat.le_refl 0⟩
  next := by intro n;cases n <;> rfl

theorem lastEffect :
    (∀ n, (draining.cycle n).permission=false) ∧ ¬quiet draining 0 ∧ quiet draining 1 := by
  exact ⟨fun _ => rfl,fun h => Nat.noConfusion (h 0 (Nat.le_refl _)),
    stopped draining 0 (fun _ _ => rfl)⟩

-- Relate *completed* round-boundary history to the prior atomic
-- specification. This projection is not stored by the client.
def project (x : State) : OneSink.State Unit :=
  ⟨fun _ => x.paid,fun _ => decide (x.paid=1),fun _ => false⟩

theorem simulation (z : Run) (n : Nat) :
    project (z.state (n+1)) =
      if (z.state (n+1)).paid=(z.state n).paid then project (z.state n)
      else OneSink.applyOnce (project (z.state n)) () := by
  have left := unit z n
  have right := unit z (n+1)
  have h := monotone (z.state n) (z.cycle n) (z.budget n) (z.reports n)
  rw [←z.next] at h
  split
  · next e => simp only [project,e]
  next e =>
    have a : (z.state n).paid=0 := by omega
    have b : (z.state (n+1)).paid=1 := by omega
    simp [project,a,b,OneSink.applyOnce,OneSink.fire]

theorem transfer (z : Run) (n : Nat) :
    OneSink.Chain (project (z.state 0)) (project (z.state n)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [simulation]
    split
    · exact ih
    exact .next ih (.offer _ _)
end Restart
