import Recover
import JointTrust
import Minimum
namespace Restore
open UCB Trust
variable {S : Type} (g : Goal S) (e : Flow S)
def loop : Game (Node S) Unit where
 seed := g.starts
 edge := Move e
 ok := g.rules e
 wait _ x y := x.1=false ∧ y.1=false ∧ e false x.2 y.2 ∧ ¬g.gain x.2 y.2
 sub := by
   rintro _ ⟨b,x⟩ ⟨c,y⟩ ⟨a,d,t,_⟩
   change b=false at a
   change c=false at d
   subst b c
   exact .act t

theorem reachable (x) : Reach (loop g e) x ↔ g.reachable e x := by
 constructor
 · intro r
   induction r with
   | start b => exact .start b
   | more _ t ih => exact .more ih t
 · intro r
   induction r with
   | start b => exact .start b
   | more _ t ih => exact .more ih t

theorem cap (c : Node S → Node S → Nat) (n : Nat) :
 (∀ x m,Spend (loop g e) c x m → m ≤ n) ↔
 Human.Bounded g.starts (Move e) c (fun _ => n) := by
 rw [reserve, Human.exactBudget]
 simp only [Human.Rank,reachable]
 rfl

theorem trust (D H : Nat) :
 g.Holds e D H ↔ (∃ s,g.initial s) ∧ cert (loop g e) ∧
 (∀ x n, Spend (loop g e) g.bill x n → n ≤ D) ∧
 (∀ x n, Spend (loop g e) g.fee x n → n ≤ H) := by
 rw [← boundary,cap,cap]
 constructor
 · intro h
   refine ⟨h.inhabited,⟨fun x r => h.integrity x ((reachable g e x).mp r),?_⟩,h.time,h.harm⟩
   rintro _ ⟨f,r,u⟩
   have a : Team.Reach g.initial (e false) (f 0).2 := by
     apply (g.normal _ _).mp
     have s := (reachable g e _).mp r
     rw [← (show (f 0).1 = false from (u 0).1)]
     exact s
   obtain ⟨T,B,j⟩ := g.extract e D H h
   have v (n) : g.reachable e (false,(f n).2) := by
     induction n with
     | zero => exact (g.normal e _).mpr a
     | succ n ih => exact .more ih (.act (u n).2.2.1)
   exact (Moving.wfIff _).mp j.quiet ⟨fun n => (f n).2,fun n => ⟨v n,(u n).2.2⟩⟩
 · rintro ⟨i,⟨ok,w⟩,d,h⟩
   refine ⟨i,fun x r => ok x ((reachable _ _ _).mpr r),?_,d,h⟩
   intro f r
   have a (n) : Reach (loop g e) (false,f n) := by
     induction n with
     | zero => exact .start ⟨rfl,r.1⟩
     | succ n ih => exact .more ih (.act (r.2 n))
   apply (Team.growth g.value f (fun n => ((ok _ (a n)).2.2.2 _ (r.2 n)).2.1 rfl)).mp
   intro n
   apply Classical.byContradiction
   intro bad
   exact w () ⟨fun k => (false,f (n+k)),a n,fun k =>
     ⟨rfl,rfl,r.2 (n+k),fun j => bad ⟨n+k,by omega,j⟩⟩⟩

section
open Agency
variable {H Q U A D V J C O : Type} (m : Model S H Q U A D V J C O)
theorem authority : (∃ p,Agency.authority m p) ↔ staffed m ∧ ∃ p,cert (Recover.human m p) := by
 rw [Agency.finalIff, Recover.synth]
end
end Restore
