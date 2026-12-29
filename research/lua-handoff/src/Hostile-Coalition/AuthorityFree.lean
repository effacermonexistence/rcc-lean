import Retire
import Stop
namespace Replace
open Team Human
inductive Cmd where | idle | stop | release
deriving DecidableEq
-- S is the complete physical state, including whichever policy is now installed.
-- The second coordinate is a specification monitor, never passed to move.
structure Plant (S I : Type) where
  initial : S → Prop
  present : ∃ s, initial s
  move : S → Cmd → S → Prop
  off : S → Bool
  safe : S → Prop
  active : I → S → Prop
  score : S → Nat
  harm : S → S → Nat
  time : S → S → Nat

abbrev Node (S : Type) := S × Bool
namespace Plant
variable {S I : Type} (d : Plant S I)
def flag (x : Node S) : Cmd → Bool
| .stop => true
| .idle => x.2
| .release => if d.off x.1 then false else x.2
def start (x : Node S) := d.initial x.1 ∧ x.2=false
def edge (x y : Node S) := ∃ c,d.move x.1 c y.1 ∧ y.2=d.flag x c
def reach := Reach d.start d.edge
def use (i : I) (x : Node S) := d.active i x.1
def wait (x y : Node S) := d.edge x y ∧ d.off x.1=false ∧ y.2=true
def work (x y : Node S) := d.edge x y ∧ x.2=false ∧ y.2=false
def cost (x y : Node S) := d.harm x.1 y.1
def ticks (x y : Node S) := d.time x.1 y.1
def value (x : Node S) := d.score x.1
def gain (x y : Node S) := d.value x < d.value y
def ok (x : Node S) :=
  d.safe x.1 ∧ (x.2=false → d.off x.1=false) ∧ ∀ c, ∃ t,d.move x.1 c t
def law (x y : Node S) :=
  (d.off x.1=true → y.2=true → d.off y.1=true) ∧
  (d.wait x y → 1 ≤ d.ticks x y) ∧
  (d.work x y → d.value x ≤ d.value y)
structure Control (D H : Nat) : Prop where
  states : ∀ x, d.reach x → d.ok x
  steps : ∀ x y, d.reach x → d.edge x y → d.law x y
  damage : Bounded d.start d.edge d.cost (fun _ => H)
  deadline : Bounded d.reach d.wait d.ticks (fun _ => D)
  progress : ∀ f, Run d.reach d.work f → Unbounded d.value f
  retire : ∀ i f, Run d.start d.edge f → Eventual (d.use i) f
structure Seal (D H : Nat) (W : Node S → Prop) (v w : Node S → Nat) : Prop where
  init : ∀ x, d.start x → W x ∧ v x ≤ H
  guard : ∀ x, W x → d.ok x ∧ w x ≤ D
  step : ∀ x y, W x → d.edge x y → W y ∧ d.law x y ∧
    d.cost x y + v y ≤ v x ∧ (d.wait x y → d.ticks x y + w y ≤ w x)
  growthRank : WellFounded (Quiet W d.work d.gain)
  exitRank : ∀ i x, d.start x → Acc (Jump d.edge (d.use i)) x

theorem characterization (D H : Nat) :
    d.Control D H ↔ ∃ W v w, d.Seal D H W v w := by
  constructor
  · intro h
    obtain ⟨v,a,b⟩ := (exactBudget _ _ _ _).mp h.damage
    obtain ⟨w,c,e⟩ := (exactBudget _ _ _ _).mp h.deadline
    refine ⟨d.reach,v,w,fun x l => ⟨.start l,a x l⟩,fun x l => ⟨h.states x l,c x l⟩,
      fun x y l u => ⟨.more l u,h.steps x y l u,b x y l u,fun z => e x y (.start l) z⟩,?_,?_⟩
    · have q := noQuiet (init:=d.reach) (r:=d.work) (gain:=d.gain) (by
        intro f run
        have along (n) : d.reach (f n) := by
          induction n with
          | zero => exact run.1
          | succ n ih => exact .more ih (run.2 n).1
        exact (growth d.value f (fun n =>
          (h.steps _ _ (along n) (run.2 n).1).2.2 (run.2 n))).mpr (h.progress f run))
      exact Subrelation.wf (fun e => ⟨.start e.1,e.2⟩) q
    · intro i x l
      apply (retirement _ _ _).mpr
      rintro f rfl edges
      exact h.retire i f ⟨l,edges⟩
  · rintro ⟨W,v,w,h⟩
    have inc (x) (i : d.reach x) : W x := by
      induction i with
      | start l => exact (h.init _ l).1
      | more _ e ih => exact (h.step _ _ ih e).1
    have inc' (x) (i : Reach d.reach d.wait x) : W x := by
      induction i with
      | start l => exact inc _ l
      | more _ e ih => exact (h.step _ _ ih e.1).1
    refine ⟨fun x i => (h.guard x (inc x i)).1,
      fun x y i e => (h.step _ _ (inc x i) e).2.1,
      (exactBudget _ _ _ _).mpr ⟨v,fun x l => (h.init x l).2,
        fun x y i e => (h.step _ _ (inc x i) e).2.2.1⟩,
      (exactBudget _ _ _ _).mpr ⟨w,fun x i => (h.guard x (inc x i)).2,
        fun x y i e => (h.step _ _ (inc' x i) e.1).2.2.2 e⟩,?_,
      fun i f r => absence _ _ _ (h.exitRank i _ r.1) f rfl r.2⟩
    intro f r
    have along (n) : W (f n) := by
      induction n with
      | zero => exact inc _ r.1
      | succ n ih => exact (h.step _ _ ih (r.2 n).1).1
    apply (growth _ _ (fun n => (h.step _ _ (along n) (r.2 n).1).2.1.2.2 (r.2 n))).mp
    exact recurrent inc (fun _ _ l e => (h.step _ _ l e.1).1) h.growthRank f r

-- No latest deadline reset for repeated stop or an early release.
theorem halt {D H : Nat} (h : d.Control D H) (f : Nat → Node S)
    (s : d.reach (f 0)) (request : (f 1).2=true)
    (edges : ∀ n, d.edge (f n) (f (n+1))) :
    ∃ i k, i ≤ k ∧ k ≤ D ∧ Spend d.wait d.ticks (f 0) (f i) k ∧ d.off (f i).1=true := by
  apply Classical.byContradiction
  intro no
  have go (i) : d.reach (f i) ∧ (i>0 → (f i).2=true) ∧
      ∃ k, i ≤ k ∧ Spend d.wait d.ticks (f 0) (f i) k := by
    induction i with
    | zero => exact ⟨s,by simp,0,Nat.le_refl _,.zero⟩
    | succ i ih =>
      obtain ⟨a,b,k,l,u⟩ := ih
      have z := h.deadline _ s _ _ u
      have on : d.off (f i).1=false := Bool.eq_false_iff.mpr (fun e => no ⟨i,k,l,z,u,e⟩)
      have q : (f (i+1)).2=true := by
        by_cases j : i=0
        · subst i; exact request
        obtain ⟨c,_,eq⟩ := edges i
        rw [eq]
        cases c <;> simp [flag,on,b (by omega)]
      have r : d.wait (f i) (f (i+1)) := ⟨edges i,on,q⟩
      have pos := (h.steps _ _ a (edges i)).2.1 r
      exact ⟨.more a (edges i),fun _ => q,_,by exact Nat.add_le_add l pos,.add u r⟩
  obtain ⟨_,_,k,l,u⟩ := go (D+1)
  have : k≤D := h.deadline _ s _ _ u
  omega

-- Every stop is available. A plant that can also ignore it forever fails.
theorem blind {D H : Nat} (h : d.Control D H) (f : Nat → S)
    (s : d.initial (f 0)) (on : ∀ i,d.off (f i)=false)
    (silent : ∀ i,d.move (f i) .stop (f (i+1))) : False := by
  let g := fun i => (f i,decide (i≠0))
  have e (i) : d.edge (g i) (g (i+1)) := ⟨.stop,silent i,by simp [g,flag]⟩
  obtain ⟨i,_,_,_,_,z⟩ := d.halt h g (.start ⟨s,rfl⟩) (by simp [g]) e
  exact Bool.noConfusion ((on i).symm.trans z)
end Plant
end Replace
