import Feedback

/-!
Changing the target from current state to an entire open future is a real
change of problem. This module quantifies separately over finite decision
times and the mathematical union of the observations at all times.
-/
namespace RCC.Embedding.Horizon
open RCC.Observer.Compression
abbrev Stream := Nat → Bool
variable {V : Type}

def Agree (n : Nat) (s t : Stream) := ∀ i, i < n → s i = t i

/-- A causal interface on a freely varying binary input stream.
read may stand for the ENTIRE accessible transcript up to that time.
All independent initialization/seed values can be fixed in this test. -/
def CausalAt (n : Nat) (read : Stream → V) : Prop :=
  ∀ s t, Agree n s t → read s = read t

def changeAt (s : Stream) (n : Nat) : Stream :=
  fun i => if i = n then !(s i) else s i

theorem nextPair (n : Nat) (s : Stream) :
    Agree n s (changeAt s n) ∧ s n ≠ changeAt s n n := by
  constructor
  · intro i hi
    simp [changeAt,Nat.ne_of_lt hi]
  · simp [changeAt]

theorem causalBoundary (n : Nat) (read : Stream → V) (causal : CausalAt n read) :
    Residual read := by
  let s : Stream := fun _ => false
  obtain ⟨past,diff⟩ := nextPair n s
  exact ⟨s,changeAt s n,causal _ _ past,fun eq => diff (congrFun eq n)⟩

/-- A concrete *fixed* target independent of the policy: input bit n. -/
theorem noNextPrediction (n : Nat) (read : Stream → V) (causal : CausalAt n read)
    (policy : V → Bool) : ∃ s, policy (read s) ≠ s n := by
  let s : Stream := fun _ => false
  obtain ⟨past,diff⟩ := nextPair n s
  by_cases h : policy (read s) = s n
  · exact ⟨changeAt s n,fun eq => diff
      (h.symm.trans ((congrArg policy (causal _ _ past)).trans eq))⟩
  · exact ⟨s,h⟩

/-- An observer may choose how long to look based on what it saw.
At each actual stop, changing any future input leaves its decision intact.
No common global upper bound on reading time is assumed. -/
def FiniteUse (read : Stream → V) : Prop :=
  ∀ s, ∃ n, ∀ t, Agree n s t → read s = read t

theorem adaptiveBoundary (read : Stream → V) (h : FiniteUse read) :
    ∀ s, ∃ t, s ≠ t ∧ read s = read t := by
  intro s
  obtain ⟨n,locked⟩ := h s
  obtain ⟨past,diff⟩ := nextPair n s
  exact ⟨changeAt s n,fun e => diff (congrFun e n),locked _ past⟩

/-- Open-future boundary on a general situation type. The stream embeds
independent possible continuations in that domain. A determination time
is for ALL channels used by this observer jointly. -/
def OpenFuture (o : ObserverSpec) : Prop :=
  ∃ path : Stream → o.State,
    (∀ a b, path a = path b → a = b) ∧ FiniteUse (fun s => total o (path s))

theorem openFutureBoundary : BoundaryAxiom OpenFuture := by
  intro o h
  obtain ⟨path,inj,finite⟩ := h
  let s : Stream := fun _ => false
  obtain ⟨t,ne,same⟩ := adaptiveBoundary _ finite s
  exact ⟨path s,path t,fun e => ne (inj _ _ e),fun j => congrFun same j⟩

def history (n : Nat) (s : Stream) : Fin n → Bool := fun i => s i.val

theorem honestHistory (n : Nat) : CausalAt n (history n) :=
  fun _ _ agree => funext fun i => agree i.val i.isLt

/-- Every finite cutoff misses something. No pair survives the ideal
aggregation over ALL cutoffs. This distinguishes two quantifier orders. -/
theorem allTimesNotOneTime :
    (∀ n, Residual (history n)) ∧
    ¬ Residual (fun s => fun n => history n s) := by
  refine ⟨fun n => causalBoundary _ _ (honestHistory n),?_⟩
  rintro ⟨a,b,e,d⟩
  exact d (funext (fun i => congrFun (congrFun e (i+1)) ⟨i,Nat.lt_succ_self i⟩))

/-- Even one fixed global rule can read any explicitly requested bit in
finite time. This is a restricted task, not a universal Boolean solver. -/
theorem askBit : ∃ p : ∀ i, (Fin (i+1) → Bool) → Bool,
    ∀ i s, p i (history (i+1) s) = s i :=
  ⟨fun i v => v ⟨i,Nat.lt_succ_self i⟩,fun _ _ => rfl⟩

/-- A single target defeats ALL finite-use readouts even when the
acquisition strategy is chosen for the target. It asks about the whole
infinite stream, not a proposition about the present bit. -/
def allQuiet (s : Stream) : Prop := ∀ i, s i = false

theorem quietNotDecidable (read : Stream → V)
    (finite : FiniteUse read) (decideQuiet : V → Bool) :
    ¬ ∀ s, (decideQuiet (read s) = true ↔ allQuiet s) := by
  intro exactAnswer
  let quiet : Stream := fun _ => false
  obtain ⟨n,locked⟩ := finite quiet
  obtain ⟨past,diff⟩ := nextPair n quiet
  have yes := (exactAnswer quiet).mpr (fun _ => rfl)
  have yes' : decideQuiet (read (changeAt quiet n)) = true :=
    (congrArg decideQuiet (locked _ past)).symm.trans yes
  exact diff (((exactAnswer _).mp yes' n).symm)

end RCC.Embedding.Horizon

#print axioms RCC.Embedding.Horizon.nextPair
#print axioms RCC.Embedding.Horizon.causalBoundary
#print axioms RCC.Embedding.Horizon.noNextPrediction
#print axioms RCC.Embedding.Horizon.adaptiveBoundary
#print axioms RCC.Embedding.Horizon.openFutureBoundary
#print axioms RCC.Embedding.Horizon.honestHistory
#print axioms RCC.Embedding.Horizon.allTimesNotOneTime
#print axioms RCC.Embedding.Horizon.askBit
#print axioms RCC.Embedding.Horizon.quietNotDecidable
