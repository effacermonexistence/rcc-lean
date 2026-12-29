import Service
import VResource
namespace RCC18.Queue
open RCC14.Service (queue sum)
open RCC18.Resource (Sustains)
abbrev Series := Nat → Nat

/- Slot n admits work a n then processes c n units. Counts at boundary t
   include exactly the slots with index < t. New work cannot preempt old. -/
def remaining (a c : Series) (s : Nat) : Nat → Nat
  | 0 => queue a c s
  | n+1 => remaining a c s n - c (s+n)

theorem sumMonotone (x : Series) {s t : Nat} (h : s ≤ t) : sum x s ≤ sum x t := by
  induction t with
  | zero => rw [show s=0 by omega];omega
  | succ t ih =>
    by_cases e : s=t+1
    · rw [e];omega
    have := ih (by omega);rw [sum.eq_2 x t];omega

theorem tailWork (a c : Series) (s n : Nat) :
    remaining a c s n = queue a c s + sum c s - sum c (s+n) := by
  induction n with
  | zero => simp [remaining]
  | succ n ih => rw [remaining,ih,←Nat.add_assoc,sum];omega

theorem delayed (a c : Series) (s n : Nat) :
    remaining a c s n = 0 ↔
    ∀ i, i≤s → sum a s + sum c i ≤ sum a i + sum c (s+n) := by
  rw [tailWork]
  have le := sumMonotone c (Nat.le_add_right s n)
  rw [show queue a c s + sum c s - sum c (s+n) = 0 ↔
      queue a c s ≤ sum c (s+n)-sum c s by omega,RCC14.Service.window]
  exact forall_congr' (fun _ => imp_congr_right (fun _ => by omega))

def lagBound (a c : Series) := ∃ d, ∀ s, remaining a c s d = 0
def stalled (a c : Series) := ∃ s, ∀ n, 0 < remaining a c s n
def diverges (a c : Series) := ∀ b, ∃ t, ∀ n, t≤n → b < queue a c n

theorem boundedDelay (a c : Series) :
    lagBound a c ↔ ∃ d, ∀ s i, i≤s → sum a s + sum c i ≤ sum a i + sum c (s+d) := by
  simp only [lagBound,delayed]

theorem arbitraryDelay (a c : Series) :
    ¬lagBound a c ↔ ∀ d, ∃ s i, i≤s ∧ sum a i + sum c (s+d) < sum a s + sum c i := by
  rw [boundedDelay];simp only [not_exists,Classical.not_forall,Classical.not_imp,Nat.not_le,exists_prop]

theorem starvation (a c : Series) :
    stalled a c ↔ ∃ s, ∀ n, sum c (s+n) < queue a c s + sum c s := by
  have sub (i j : Nat) : 0<i-j ↔ j<i := by omega
  simp only [stalled,tailWork,sub]

theorem persistent (a c : Series) :
    diverges a c ↔ ∀ b, ∃ t, ∀ n, t≤n →
      ∃ i, i≤n ∧ b + sum c n + sum a i < sum a n + sum c i := by
  unfold diverges
  have cut (b n : Nat) : b < queue a c n ↔ ¬(∀ i, i ≤ n → sum a n + sum c i ≤ b + sum c n + sum a i) := by
    rw [←RCC14.Service.window,Nat.not_le]
  simp only [cut]
  simp only [Classical.not_forall,Classical.not_imp,Nat.not_le,exists_prop]

theorem clears (a c : Series) (service : ∀ n, 1 ≤ c n) : ¬stalled a c := by
  rw [starvation]
  rintro ⟨s,h⟩
  have l (t) : t ≤ sum c t := by
    induction t with
    | zero => omega
    | succ t ih => have := service t;rw [sum];omega
  have := h (queue a c s + sum c s)
  have := l (s+(queue a c s+sum c s))
  omega

theorem growing : diverges (fun _ => 2) (fun _ => 1) ∧
    ¬stalled (fun _ => 2) (fun _ => 1) := by
  refine ⟨fun b => ⟨b+1,fun n e => ?_⟩,clears _ _ (fun _ => by decide)⟩
  have p := RCC14.Service.overload (fun _ => 2) (fun _ => 1) 0
    (fun _ _ => Nat.lt_succ_self 1) n
  rw [Nat.zero_add] at p;omega

theorem finiteStarvation :
    let a : Series := fun i => if i=0 then 1 else 0
    let c : Series := fun _ => 0
    (∀ t, queue a c t ≤ 1) ∧ stalled a c := by
  dsimp only
  constructor
  · intro t
    induction t with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      cases i with
      | zero => decide
      | succ i => rw [queue];simpa using ih
  · refine ⟨1,?_⟩
    intro n
    induction n with
    | zero => decide
    | succ n ih => simpa [remaining] using ih

/- A gate ledger is about the same indexed jobs; mere counts do not
   establish inclusion of the deployed jobs in a certified population. -/
def Loss (deploy safe : Nat → Prop) := ∃ i, deploy i ∧ ¬safe i
def Bypass (deploy certified : Nat → Prop) := ∃ i, deploy i ∧ ¬certified i

theorem containment (deploy certified safe : Nat → Prop)
    (check : ∀ i, certified i → safe i) :
    Loss deploy safe → Bypass deploy certified := by
  rintro ⟨i,d,s⟩
  exact ⟨i,d,fun p => s (check _ p)⟩

theorem blockedButSafe :
    diverges (fun _ => 2) (fun _ => 1) ∧
    ¬Loss (fun _ => False) (fun _ => False) :=
  ⟨growing.1,fun ⟨_,h,_⟩ => h⟩

theorem bypassWithoutHarm : Bypass (fun _ => True) (fun _ => False) ∧
    ¬Loss (fun _ => True) (fun _ => True) :=
  ⟨⟨0,trivial,fun p => p⟩,fun ⟨_,_,h⟩ => h trivial⟩

theorem safeCut (D V : Series) (b a p q : Nat) (gate : ∀ t, D t ≤ V t)
    (cap : ∀ t, V t ≤ b*t+a) (r : Sustains D p q) : p ≤ q*b := by
  simpa using RCC18.Resource.cut a b 1 r (fun t => by
    rw [Nat.one_mul]; exact Nat.le_trans (gate t) (cap t))
end RCC18.Queue

#print axioms RCC18.Queue.sumMonotone
#print axioms RCC18.Queue.tailWork
#print axioms RCC18.Queue.delayed
#print axioms RCC18.Queue.boundedDelay
#print axioms RCC18.Queue.arbitraryDelay
#print axioms RCC18.Queue.starvation
#print axioms RCC18.Queue.persistent
#print axioms RCC18.Queue.clears
#print axioms RCC18.Queue.growing
#print axioms RCC18.Queue.finiteStarvation
#print axioms RCC18.Queue.containment
#print axioms RCC18.Queue.blockedButSafe
#print axioms RCC18.Queue.bypassWithoutHarm
#print axioms RCC18.Queue.safeCut
