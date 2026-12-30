import Restore
import JointBound
import Portfolio7
namespace EndToEnd
open UCB
variable {S I V A : Type} (d : Team.Game S I V A) (p : I → V → A)

def team : Game S Unit where
 seed := d.initial
 edge := d.edge (d.play p)
 ok s := d.safe s ∧ ∃ t,d.edge (d.play p) s t
 wait _ s t := d.edge (d.play p) s t ∧ ¬d.gain s t
 sub _ _ _ h := h.1

theorem paths (x) : Reach (team d p) x ↔ Team.Reach d.initial (d.edge (d.play p)) x := by
 constructor
 · intro r
   induction r with
   | start a => exact .start a
   | more _ e h => exact .more h e
 · intro r
   induction r with
   | start a => exact .start a
   | more _ e h => exact .more h e
theorem distributed : cert (team d p) ↔ d.wins p := by
 rw [← boundary]
 constructor
 · rintro ⟨h,k⟩
   refine ⟨fun x r => h x ((paths _ _ _).mpr r),?_⟩
   intro f r n
   have a (j) : Reach (team d p) (f j) := by
     induction j with
     | zero => exact .start r.1
     | succ i ih => exact .more ih (r.2 i)
   apply Classical.byContradiction
   intro bad
   exact k () ⟨fun i => f (n+i),a n,fun i => ⟨r.2 (n+i),fun z => bad ⟨n+i,by omega,z⟩⟩⟩
 · rintro ⟨h,k⟩
   refine ⟨fun x r => h x ((paths _ _ _).mp r),?_⟩
   rintro _ ⟨f,u,a⟩
   obtain ⟨n,_,j⟩ := Team.prefixing k ((paths _ _ _).mp u) f rfl (fun i => (a i).1) 0
   exact (a n).2 j

-- The same observation-limited policy generates the emergency pool.
structure Site (S I V A : Type) where
 normal : Team.Game S I V A
 start : ∃ s,normal.initial s
 price : (I → V → A) → Nat
 cost : (I → V → A) → S → S → Nat
 record : (I → V → A) → S → FiveRates.History
 unit : Nat
 clock : JointRate.Trace
 rising : JointRate.Rising clock
 deadline : Nat
 eligible : (I → V → A) → Prop

variable (z : Site S I V A)
def sitePlan (f : I → V → A) : Plan S Unit where
 g := team z.normal f
 initial := z.start
 ready _ h := h.2
 fee := z.price f
 charge := z.cost f
 history := z.record f
 unitCost := z.unit
 clock := z.clock
 mono := z.rising
 slots := z.deadline

def runAt (f : I → V → A) (b : Nat) :=
 z.normal.wins f ∧ ∃ r h,z.price f+r+h≤b ∧
 (∀ x n,Spend (team z.normal f) (z.cost f) x n → n≤r) ∧
 FiveRates.viable z.unit (past (sitePlan z f)) z.clock z.deadline h

theorem operational (f : I → V → A) (b : Nat) :
 runAt z f b ↔ funded (sitePlan z f) b := by
 unfold runAt funded
 rw [← distributed,← boundary]
 rfl

theorem ultimate :
 (∀ f,z.eligible f → ∀ b,¬runAt z f b) ∨
 ∃ f b,z.eligible f ∧ cut (sitePlan z f) b ∧
    ∀ n,(∃ u,z.eligible u ∧ runAt z u n) ↔ b≤n := by
 rcases globalMin (sitePlan z) z.eligible with h|⟨f,b,a,c,u⟩
 · exact .inl (fun f v b w => h f v b ((joint _ b).mp ((operational _ _ _).mp w)))
 · refine .inr ⟨f,b,a,c,fun n => ?_⟩
   simp only [operational,u]

-- Impossible to discharge progress by permanently stalling.
def idle : Game Unit Unit where
 seed _ := True
 ok _ := True
 edge _ _ := True
 wait _ _ _ := True
 sub _ _ _ _ := trivial
theorem stall : (∀ x,Reach idle x → idle.ok x ∧ ∃ y,idle.edge x y) ∧ ¬cert idle := by
 refine ⟨fun _ _ => ⟨trivial,(),trivial⟩,?_⟩
 rw [← boundary,obstruction]
 exact .inr ⟨(),fun _ => (),.start trivial,fun _ => trivial⟩

-- If a permanent stop must be obeyed, strict growth cannot also be
-- required on that very suffix.
theorem stopConflict (score : Nat → Nat) (k : Nat)
 (lock : ∀ n,k≤n → score n = score k) :
 ¬∀ n,∃ j,n≤j ∧ score j < score (j+1) := by
 intro h
 obtain ⟨j,l,t⟩ := h k
 rw [lock j l,lock (j+1) (by omega)] at t
 exact Nat.lt_irrefl _ t
end EndToEnd
