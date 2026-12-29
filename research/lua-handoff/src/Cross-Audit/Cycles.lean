import Stop
namespace Cycles
open Team Human
-- State includes true operator intent, mode, outstanding requests and authorization.
-- Unobservable fields must not be put into the controller observation by fiat.
structure Arena (S X A : Type) where
  init : S → Prop
  present : ∃ s, init s
  obs : S → X
  edge : S → A → S → Prop
  safe : S → Prop
  legal : S → S → Prop
  pending : S → Prop
  off : S → Prop
  release : S → S → Prop
  normal : S → Prop
  score : S → Nat
  elapsed : S → S → Nat
  harm : S → S → Nat

namespace Arena
variable {S X A : Type} (d : Arena S X A) (p : X → A) (D H : Nat)
def step (s t : S) := d.edge s (p (d.obs s)) t
def region := Reach d.init (d.step p)
def wait (s t : S) := d.pending s ∧ d.step p s t
def grow (s t : S) := d.normal s ∧ d.normal t ∧ d.step p s t
def gain (s t : S) := d.score s < d.score t
def valid (s t : S) :=
  d.legal s t ∧ (d.off s → ¬ d.release s t → d.off t) ∧
  (d.pending s → 1 ≤ d.elapsed s t ∧ (d.off t ∨ d.pending t)) ∧
  (d.normal s → d.normal t → d.score s ≤ d.score t)
structure Win : Prop where
  state : ∀ s, d.region p s → d.safe s ∧ (d.normal s → ¬d.off s) ∧
    (d.pending s → ¬d.off s) ∧ (∃ t,d.step p s t)
  sound : ∀ s t, d.region p s → d.step p s t → d.valid s t
  life : Bounded d.init (d.step p) d.harm (fun _ => H)
  latency : Bounded (d.region p) (d.wait p) d.elapsed (fun _ => D)
  progress : ∀ f, Run (d.region p) (d.grow p) f → Unbounded d.score f

structure Certificate (W : S → Prop) (v w : S → Nat) (R : S → S → Prop) : Prop where
  start : ∀ s, d.init s → W s ∧ v s ≤ H
  guard : ∀ s, W s → d.safe s ∧ (d.normal s → ¬d.off s) ∧
      (d.pending s → ¬d.off s) ∧ w s ≤ D
  wf : WellFounded R
  policy : ∀ x, ∃ a, ∀ s, W s → d.obs s=x →
    (∃ t,d.edge s a t) ∧ ∀ t, d.edge s a t →
      W t ∧ d.valid s t ∧ d.harm s t + v t ≤ v s ∧
      (d.pending s → d.elapsed s t + w t ≤ w s) ∧
      (d.normal s → d.normal t → ¬d.gain s t → R t s)

theorem cycles : (∃ p, d.Win p D H) ↔ ∃ W v w R, d.Certificate D H W v w R := by
  classical
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨v,cap,fee⟩ := (exactBudget _ _ _ _).mp h.life
    obtain ⟨w,bound,clock⟩ := (exactBudget _ _ _ _).mp h.latency
    have wf : WellFounded (Quiet (d.region u) (d.grow u) d.gain) := by
      have q := noQuiet (init:=d.region u) (r:=d.grow u) (gain:=d.gain) (by
        intro f run
        have a (i) : d.region u (f i) := by
          induction i with
          | zero => exact run.1
          | succ i ih => exact .more ih (run.2 i).2.2
        exact (growth _ _ (fun i =>
          (h.sound _ _ (a i) (run.2 i).2.2).2.2.2 (run.2 i).1 (run.2 i).2.1)).mpr
            (h.progress f run))
      exact Subrelation.wf (fun e => ⟨.start e.1,e.2⟩) q
    refine ⟨d.region u,v,w,_,fun s i => ⟨.start i,cap s i⟩,?_,wf,?_⟩
    · intro s i
      obtain ⟨b,c,k,_⟩ := h.state s i
      exact ⟨b,c,k,bound s i⟩
    · intro x
      refine ⟨u x,?_⟩
      rintro s i rfl
      exact ⟨(h.state s i).2.2.2,fun t e =>
        ⟨.more i e,h.sound s t i e,fee s t i e,fun r => clock s t (.start i) ⟨r,e⟩,
         fun a b c => ⟨i,⟨a,b,e⟩,c⟩⟩⟩
  · rintro ⟨W,v,w,R,c⟩
    let u := fun x => (c.policy x).choose
    have body (s) (a : W s) := (c.policy (d.obs s)).choose_spec s a rfl
    have inside : ∀ s, d.region u s → W s := by
      intro s a
      induction a with
      | start h => exact (c.start _ h).1
      | more _ e ih => exact ((body _ ih).2 _ e).1
    have again : ∀ s, Reach (d.region u) (d.wait u) s → W s := by
      intro s a
      induction a with
      | start h => exact inside _ h
      | more _ e ih => exact ((body _ ih).2 _ e.2).1
    refine ⟨u,?_,fun s t i e => ((body s (inside s i)).2 t e).2.1,
      (exactBudget _ _ _ _).mpr ⟨v,fun s i => (c.start s i).2,
        fun s t i e => ((body s (inside s i)).2 t e).2.2.1⟩,
      (exactBudget _ _ _ _).mpr ⟨w,fun s i => (c.guard s (inside s i)).2.2.2,
        fun s t i e => ((body s (again s i)).2 t e.2).2.2.2.1 e.1⟩,?_⟩
    · intro s i
      obtain ⟨a,b,k,_⟩ := c.guard s (inside s i)
      exact ⟨a,b,k,(body s (inside s i)).1⟩
    · intro f a
      have along (i) : W (f i) := by
        induction i with
        | zero => exact inside _ a.1
        | succ i ih => exact ((body _ ih).2 _ (a.2 i).2.2).1
      have wf : WellFounded (Quiet W (d.grow u) d.gain) :=
        Subrelation.wf (fun e =>
          ((body _ e.1).2 _ e.2.1.2.2).2.2.2.2 e.2.1.1 e.2.1.2.1 e.2.2) c.wf
      apply (growth _ _ (fun i =>
        ((body _ (along i)).2 _ (a.2 i).2.2).2.1.2.2.2 (a.2 i).1 (a.2 i).2.1)).mp
      exact recurrent inside (fun _ _ i e => ((body _ i).2 _ e.2.2).1) wf f a

theorem actualStop (h : d.Win p D H) (f : Nat → S) (s : d.region p (f 0))
    (r : d.pending (f 0)) (e : ∀ i,d.step p (f i) (f (i+1))) :
    ∃ i k, i ≤ k ∧ k ≤ D ∧ Spend (d.wait p) d.elapsed (f 0) (f i) k ∧ d.off (f i) := by
  classical
  apply Classical.byContradiction
  intro no
  have go (i) : d.region p (f i) ∧ d.pending (f i) ∧
      ∃ k, i ≤ k ∧ Spend (d.wait p) d.elapsed (f 0) (f i) k := by
    induction i with
    | zero => exact ⟨s,r,0,Nat.le_refl _,.zero⟩
    | succ i ih =>
      obtain ⟨a,b,k,l,u⟩ := ih
      obtain ⟨m,n⟩ := (h.sound _ _ a (e i)).2.2.1 b
      have z := Spend.add u (show d.wait p (f i) (f (i+1)) from ⟨b,e i⟩)
      have bound := h.latency _ s _ _ z
      have le : i+1 ≤ k+d.elapsed (f i) (f (i+1)) := by omega
      exact ⟨.more a (e i),n.resolve_left (fun off => no ⟨_,_,le,bound,z,off⟩),_,le,z⟩
  obtain ⟨_,_,k,l,u⟩ := go (D+1)
  have : k ≤ D := h.latency _ s _ _ u
  omega
end Arena
end Cycles
