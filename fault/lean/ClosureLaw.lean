import Banks
namespace DriftGuard.Design
open Endo Endo.Change Endo.Robust Endo.Sensors Endo.Example Mutable
variable {I V O U E : Type} {is : List I} (D : Design is V O U E)

-- Independent workloads need not be assigned simultaneous marginal
-- maxima. Each physical check reads the load of its own sites.
def review (s : Nat × V) (w : Nat) :=
  ∃ k,blocked D.B.G D.spec.d s.2 k ∧
    s.1+1+D.spec.d*(k+1)≤D.spec.byTrial s.1 ∧
    D.spec.charge*(D.spec.d*(k+1))≤D.spec.allowance ∧
    2*(D.spec.d*(k+1)+w)+1≤D.trialWidth s

def steady (s : Nat × V) (A : Mask I) (w : Nat) :=
  D.permit s ∧ budget (D.installed s) A w ∧
    (A=D.trialMask s → D.review s w)

def game : Game is (Nat × V) O U E where
  start := (0,D.B.G.root)
  initial := D.init
  view := D.see
  step := D.next
  shock := D.burst
  floor := D.steady
  during := fun s u e => budget (D.transition s u e)
  cap := fun s => (D.installed s).sense
  bounded := by
    intro s m a;have := a.2.1.2.1 rfl;omega
  lower := by
    rintro s A m n l ⟨z,h,b⟩
    refine ⟨z,smallBank _ _ _ _ l h,?_⟩
    intro q
    obtain ⟨k,j,u,v,w⟩ := b q
    exact ⟨k,j,u,v,by omega⟩
  lowerPeak := fun _ _ _ => smallBank _

theorem readyIff (s : Nat × V) (x : Vec I) :
    ready D.expanded D.ports D.spec s.1 (s,x) ↔
    ∀ A,D.steady s A (mass A x is) := by
  constructor
  · rintro ⟨k,b,t,l,q,z,j,r⟩
    have m := (passing (is:=is) (D.installed s) x).mp ⟨q,r⟩
    intro A
    refine ⟨l,m A,?_⟩
    rintro rfl
    exact ⟨k,b,t,z,(sensor _ _).mp j⟩
  intro h
  obtain ⟨q,r⟩ := (passing (is:=is) (D.installed s) x).mpr (fun A => (h A).2.1)
  obtain ⟨k,b,t,z,j⟩ := (h _).2.2 rfl
  exact ⟨k,b,t,(h all).1,q,z,(sensor _ _).mpr j,r⟩

variable (p : O → U)
def installedLaw : Law ((Nat × V) × Vec I) Unit U := fun _ v _ => p (D.see v.1)
theorem paths (s : Nat × V) (x : Vec I) :
    D.game.Path p s x ↔ Visit D.expanded (D.installedLaw p) s.1 (s,x) := by
  constructor
  · intro k;induction k with
    | init => exact .root
    | add _ e ih => exact .next ih () e
  intro z
  have a (i y) (h : Visit D.expanded (D.installedLaw p) i y) :
      D.game.Path p y.1 y.2 := by
    induction h with
    | root => exact .init
    | next _ _ e ih => exact .add ih e
  exact a _ _ z

theorem clock {g y} (a : Visit D.expanded (D.installedLaw p) g y) : y.1.1=g := by
  induction a with
  | root => rfl
  | next _ _ _ ih => exact congrArg Nat.succ ih

-- A transient checkpoint must itself support both demands. We make
-- no inference from the health of a post-repair state about the peak.
def during :=
  ∀ g y,Visit D.expanded (D.installedLaw p) g y →
    ∀ e,passes is (D.transition y.1 (p (D.see y.1)) e)
      ((D.burst y.1 (p (D.see y.1)) e).peak y.2)

-- The first conjunct is the prior execution-level contract. It does
-- NOT include an extra transient handoff checkpoint by definition.
def authority :=
  secure D.expanded D.ports D.spec (D.installedLaw p) ∧ D.during p

theorem law [Nonempty E] : D.authority p ↔ D.game.Safe p := by
  unfold authority
  rw [allEdits _ _ _ _ D.nested]
  constructor
  · rintro ⟨stable,transition⟩ s x l
    have h := (D.paths p s x).mp l
    exact ⟨(D.readyIff _ _).mp (stable _ _ h),
      fun e => (passing _ _).mp (transition _ _ h e)⟩
  intro k
  constructor
  · rintro i ⟨s,x⟩ h
    have a : s.1=i := D.clock _ h
    subst i
    exact (D.readyIff _ _).mpr (k _ _ ((D.paths _ _ _).mpr h)).1
  rintro i ⟨s,x⟩ h e
  have a : s.1=i := D.clock _ h
  subst i
  exact (passing _ _).mpr ((k _ _ ((D.paths _ _ _).mpr h)).2 e)

theorem main [Nonempty E] :
    (∃ q,D.authority q) ↔ D.game.Uniform := by
  rw [←Game.design]
  exact exists_congr (fun q => D.law q)

-- The derived envelope is the least one for this fixed policy,
-- on its reachable modes. It is neither an observed trace nor an
-- exogenously assumed fault cap.
theorem sharp [Nonempty E] (h : D.authority p) :
    ∃ W H,D.game.Cert p W H ∧ D.game.Tight p W H ∧
      ∀ W' H', D.game.Cert p W' H' → ∀ s,W s → ∀ A,H s A≤H' s A := by
  obtain ⟨W,H,z,u⟩ := D.game.extract _ ((D.law p).mp h)
  exact ⟨W,H,z,u,fun _ _ k _ b => (D.game.least _ u k b).2⟩
end DriftGuard.Design
