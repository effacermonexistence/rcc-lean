import PromiseGap
namespace DecisionSignal
open Horizon ConeTree
abbrev Signal := Option Bool

-- Both outcomes have positive evidence. Blanks do not mean loss.
def showAfter (d : Nat) (b : Bool) : Stream Signal :=
  fun t => if t<d then none else some b
def withDelay (D : Nat → Prop) : Language Signal :=
  fun b x => ∃ d, D d ∧ x=showAfter d b
def anyDelay := withDelay (fun _ => True)
def cap (h : Nat) := withDelay (fun d => d≤h)

def readLast : Reader Signal
  | 0, _ => none
  | n+1, v => v ⟨n,Nat.lt_succ_self _⟩

theorem atTick (d k : Nat) (b : Bool) :
    readLast (k+1) (view (showAfter d b) (k+1)) =
    (if k<d then none else some b) := rfl

theorem readerSound (D : Nat → Prop) : sound (withDelay D) readLast := by
  rintro b _ ⟨d,_,rfl⟩ n a h
  cases n with
  | zero => contradiction
  | succ n =>
    rw [atTick] at h
    split at h
    · contradiction
    exact (Option.some.inj h).symm

theorem eventual (D : Nat → Prop) : online (withDelay D) := by
  refine ⟨_,readerSound D,?_⟩
  rintro b _ ⟨d,_,rfl⟩
  exact ⟨d+1,by simp [atTick]⟩

theorem same (d n : Nat) (h : n≤d) :
    view (showAfter d true) n=view (showAfter d false) n := by
  funext k
  have u : k.val<d := by omega
  simp [view,showAfter,u]

theorem price (D : Nat → Prop) (n : Nat) :
    byN (withDelay D) n ↔ ∀ d, D d → d<n := by
  constructor
  · intro p d g
    apply Nat.lt_of_not_ge
    intro e
    exact (common _ _).mp p ⟨_,_,⟨d,g,rfl⟩,⟨d,g,rfl⟩,same d n e⟩
  intro ok
  refine ⟨_,readerSound D,?_⟩
  rintro b _ ⟨d,g,rfl⟩
  have v := ok d g
  cases n with
  | zero => omega
  | succ n => rw [atTick,if_neg (by omega)]

theorem noUniform : ¬bounded anyDelay := by
  rintro ⟨n,h⟩
  exact Nat.lt_irrefl n ((price _ n).mp h n trivial)

theorem capPrice (h n : Nat) : byN (cap h) n ↔ h+1≤n := by
  rw [cap,price]
  exact ⟨fun u => u h (Nat.le_refl _),fun z d e => by omega⟩

theorem finiteChoices : thin anyDelay := by
  intro n x
  refine ⟨[none,some true,some false],?_⟩
  intro y _ _
  cases y n with
  | none => simp
  | some b => cases b <;> simp

theorem missingLimit : ¬closed anyDelay := by
  intro c
  exact noUniform ((collapses finiteChoices c).mp (onlineOffline (eventual _)))

-- Reveal the (unbounded) delay in the first coordinate. The resulting
-- two trace classes are closed but initial branching is no longer finite.
abbrev Symbol := Nat × Signal
def ticket (d : Nat) (b : Bool) : Stream Symbol :=
  fun k => (d,showAfter d b k)
def stated : Language Symbol := fun b x => ∃ d, x=ticket d b

theorem closedStated : closed stated := by
  intro b x h
  refine ⟨(x 0).1,?_⟩
  funext i
  obtain ⟨_,⟨d,rfl⟩,eq⟩ := h (i+1)
  have at0 : ticket d b 0 = x 0 := congrFun eq ⟨0,by omega⟩
  have key : (x 0).1=d := congrArg Prod.fst at0.symm
  rw [key]
  exact (congrFun eq ⟨i,by omega⟩).symm

theorem fullStated : offline stated := by
  apply (full _).mpr
  rintro ⟨_,⟨d,rfl⟩,⟨z,h⟩⟩
  have eq : d=z := congrArg Prod.fst (congrFun h 0)
  subst z
  have bad := congrFun h d
  simp [ticket,showAfter] at bad

theorem noBoundStated : ¬bounded stated := by
  rintro ⟨n,h⟩
  apply (common _ _).mp h
  refine ⟨_,_,⟨n,rfl⟩,⟨n,rfl⟩,?_⟩
  funext i
  simp [view,ticket,showAfter,i.isLt]

theorem unboundedAlphabet : ¬thin stated :=
  fun f => noBoundStated ((collapses f closedStated).mp fullStated)

-- Two arbitrarily long finite campaigns can agree up to a chosen
-- cutoff, with one campaign admitting a later legal report.
theorem unseen (h : Nat) :
    byN (cap h) (h+1) ∧ ¬byN (cap (h+1)) (h+1) ∧
    ∀ d b, d≤h → cap (h+1) b (showAfter d b) := by
  rw [capPrice,capPrice]
  exact ⟨Nat.le_refl _,by omega,fun d _ k => ⟨d,by omega,rfl⟩⟩
end DecisionSignal
