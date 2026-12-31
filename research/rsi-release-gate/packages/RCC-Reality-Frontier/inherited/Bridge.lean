import Universal
import Alignment
import RateJoint
/- Link the two emergency routes to actual single-lane service words,
   not merely to numeric budget variables. A reading contract is exogenous.
   The released system must freeze new work during emergency handling. -/
namespace JointBridge
open Drain.Code JointRate
variable {I : Type} [DecidableEq I] {L : List I}

theorem blindWords (nd : L.Nodup) (n h b d : Nat) (l : L.length=n+1) :
    relay L b h 1 d ↔ blind n h b≤d := by
  have a : L≠[] := by intro e;rw [e,List.length_nil] at l;omega
  rw [optimal nd a _ _ _ _ (by decide),l,Nat.div_one,Nat.add_sub_cancel,
    duration,Nat.succ_mul,blind]
  omega

theorem seenWords (nd : L.Nodup) (n h b d : Nat) (l : L.length=n+1) :
    relay L b h (n+1) d ↔ b≤d := by
  have a : L≠[] := by intro e;rw [e,List.length_nil] at l;omega
  rw [optimal nd a _ _ _ _ (by omega),l,Nat.add_sub_cancel,
    Nat.div_eq_of_lt (Nat.lt_succ_self _),duration,Nat.one_mul]
  omega

def routes (L : List I) (h d c v b : Nat) :=
  relay L b h 1 d ∨ (b≤v ∧ c≤d ∧ relay L b h L.length (d-c))

theorem physicalStop (nd : L.Nodup) (n h b d c v : Nat) (l : L.length=n+1) :
    routes L h d c v b ↔ CanStop n h d c v b := by
  rw [routes,l,blindWords nd _ _ _ _ l,seenWords nd _ _ _ _ l,CanStop]
  omega

def issued (L : List I) (h d c : Nat) (g r v : Trace) :=
  ∀ t,routes L h d c (v t) (peak g r t) ∧ routes L h d c (v t) (peak g r t-r t)
theorem physicalRate (nd : L.Nodup) (n h d c : Nat) (l : L.length=n+1)
    (g r v : Trace) : issued L h d c g r v ↔ Safe n h d c g r v := by
  unfold issued Safe
  simp only [physicalStop nd n _ _ _ _ _ l]

theorem physicalWindow (nd : L.Nodup) (n h d c : Nat) (l : L.length=n+1)
    (g r v : Trace) :
    issued L h d c g r v ↔
     ∀ t s,s≤t → cum g (t+1)+cum r s ≤ cum g s+cum r t+limit n h d c (v t) := by
  rw [physicalRate nd n _ _ _ l,interval_iff]

theorem physicalMenu (m : Nat) (pos : 1≤m) (P : Nat → Bool) :
    ∃ F : Trace,F 0=0 ∧ Rising F ∧ (∀ x,F x≤2*m-1) ∧
      ∀ q,issued [false,true] 0 (2*m) 1 (steady q) (boost m) (fun t => F (t*q)) ↔
      q≤m ∧ (2*q≤m+1 ∨ P q=true) := by
  obtain ⟨F,u,v,w,p⟩ := represent m pos P
  refine ⟨F,u,v,w,?_⟩
  intro q
  rw [physicalRate (by decide) 1 _ _ _ rfl,p]

-- A bounded repair first, with every intermediate prefix checked.
-- 'created' and 'moved' count pressure brought into the protected domain.
-- 'repaired' is cumulative effective drain (no credit for unused capacity).
structure Prep where
  phases : Nat
  created : Trace
  moved : Trace
  repaired : Trace
  tolerance : Trace
  elapsed : Trace
  harm : Trace
  finalLoad : Nat
  symbols : Nat

def guard (f h d : Nat) (p : Prep) :=
  ∀ i,i≤p.phases → f+p.created i+p.moved i ≤ p.repaired i+p.tolerance i ∧
    p.elapsed i ≤ d ∧ p.harm i ≤ h
def prepared (L : List I) (f h d : Nat) (p : Prep) :=
  guard f h d p ∧ relay L p.finalLoad (h-p.harm p.phases) p.symbols (d-p.elapsed p.phases)

theorem prepIff (nd : L.Nodup) (ne : L≠[]) (f h d : Nat) (p : Prep)
    (pos : 0<p.symbols) :
    prepared L f h d p ↔ guard f h d p ∧
     p.elapsed p.phases + duration ((L.length-1)/p.symbols+1)
       p.finalLoad (h-p.harm p.phases)≤d := by
  rw [prepared,optimal nd ne _ _ _ _ pos]
  apply and_congr_right;intro g
  have := (g _ (Nat.le_refl _)).2.1
  omega

-- Eight lanes, workload 3, reserve 1. One fault is moved into the
-- live domain before repair stabilizes. A drop of one in the transient
-- margin need not change the post-repair machine at all.
def trial (margin durationTicks : Nat) : Prep where
  phases := 2
  created _ := 0
  moved i := if i=0 then 0 else 1
  repaired i := if i=2 then 1 else 0
  tolerance i := if i=1 then margin else 1
  elapsed i := if i=0 then 0 else if i=1 then 1 else durationTicks
  harm _ := 0
  finalLoad := 3
  symbols := 8
def lanes := [0,1,2,3,4,5,6,7]
theorem demo (m c : Nat) :
    prepared lanes 1 1 5 (trial m c) ↔ 2≤m ∧ c≤2 := by
  rw [prepIff (by decide) (by decide) _ _ _ _ (by change 0<8;decide)]
  have eq : duration ((lanes.length-1)/8+1) 3 (1-0)=3 := by decide
  change guard 1 1 5 (trial m c) ∧ c+duration ((lanes.length-1)/8+1) 3 (1-0)≤5 ↔ _
  rw [eq]
  constructor
  · rintro ⟨g,r⟩
    have t := (g 1 (by change 1≤2;decide)).1
    simp [trial] at t
    omega
  rintro ⟨a,b⟩
  refine ⟨?_,by omega⟩
  intro i e
  simp only [trial] at e ⊢
  split <;> split <;> split <;> simp <;> omega

theorem repairWindow :
    ¬relay lanes 3 1 1 5 ∧ prepared lanes 1 1 5 (trial 2 2) ∧
    ¬prepared lanes 1 1 5 (trial 1 2) ∧ ¬prepared lanes 1 1 5 (trial 2 3) := by
  rw [optimal (by decide) (by decide) _ _ _ _ (by decide),demo,demo,demo]
  decide
end JointBridge

namespace JointSystem
open Drain Drain.Machine Endo Endo.Deploy Endo.Robust
variable {V X A U E Z S M O : Type}
-- Lift the physical action test through the actual robust online invariant.
theorem atEveryInterruption [Nonempty E] [Nonempty M]
    (B : Arena V U E) (J : V → Plant X A) (r : X → A) (c H : Nat)
    (T : Nat → Nat) (d : Nat) (F : Family V Z S) (G : Machine S M O) (D : Nat)
    (pos : 0<d) (weak : ∀ v,down (duty (J v) r c H)) :
    survives B J r c H T d (physical F G (D+1)) ↔
    ∃ W k,region B J r c H T d W k ∧
      ∀ z,∃ a,(∀ u,initial c H d F G (D+1) W k z u → G.ok u a) ∧
        ∀ o,JointOrder.Achieves G (G.child (initial c H d F G (D+1) W k z) a o) := by
  rw [interfaceIff _ _ _ _ _ _ _ _ _ _ pos weak]
  apply exists_congr;intro W
  apply exists_congr;intro k
  apply and_congr_right;intro _
  apply forall_congr';intro z
  let L := initial c H d F G (D+1) W k z
  have b : ∀ u,L u → u.ticks≤D+1 := fun _ x => Nat.le_of_eq x.1
  rw [← G.operational L _ b]
  constructor
  · rintro ⟨p,m⟩
    exact ⟨p [],(JointOrder.childTest G L D (p []) b).mp ⟨p,rfl,m⟩⟩
  rintro ⟨a,q⟩
  obtain ⟨p,_,h⟩ := (JointOrder.childTest G L D a b).mpr q
  exact ⟨p,h⟩
end JointSystem
