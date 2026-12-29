import Refusal
namespace Refusal
open Team Human
namespace Game
variable {S B X A E : Type} (g : Game S B X A E) (p : X → A)

theorem noCooperation {H} (h : g.Win p H) :
  ∃ f : Nat → S, g.init (f 0) ∧ (∀ n, g.tick (f n)) ∧
  (∀ n,∃ e,g.exec p (f n) g.refuse e (f (n+1))) ∧ Unbounded g.score f := by
  obtain ⟨s,i,a,b⟩ := g.initial .work
  let L := {s // g.region p s ∧ g.tick s}
  have next (x : L) : ∃ y : L, ∃ e, g.exec p x.val g.refuse e y.val := by
    obtain ⟨e,t,r,w⟩ := h.ready _ x.property.1 g.refuse .work
    have z := (h.sound _ x.property.1 _ _ _ r).2.1
    rw [x.property.2.1,x.property.2.2] at z
    exact ⟨⟨t,.more x.property.1 ⟨_,e,r⟩,z,w⟩,e,r⟩
  let f : Nat → L := Nat.rec ⟨s,.start i,b,a⟩ (fun _ x => (next x).choose)
  have r (n) : ∃ e,g.exec p (f n).val g.refuse e (f (n+1)).val :=
    (next (f n)).choose_spec
  exact ⟨fun n => (f n).val,i,fun n => (f n).property.2,r,
    h.grows _ ⟨.start i,fun n => ⟨_,r n⟩⟩
      (fun n => ⟨n,Nat.le_refl _,(f n).property.2⟩)⟩

theorem boundedRefusal {H k} (h : g.Win p H)
    (cap : ∀ f : Nat → S,g.init (f 0) → (∀ n,g.tick (f n)) →
      (∀ n,∃ e,g.exec p (f n) g.refuse e (f (n+1))) → ∀ n,g.score (f n)≤k) : False := by
  obtain ⟨f,i,a,e,u⟩ := g.noCooperation p h
  obtain ⟨n,z⟩ := u (k+1)
  exact Nat.not_succ_le_self _ (Nat.le_trans z (cap f i a e n))
end Game

variable {S T B X A E : Type}
-- c: implementation semantics, m: abstract specification.
-- A single transition is an outcome including the complete effect label.
structure Cover (c : Game S B X A E) (m : Game T B X A E) (q : S → T) : Prop where
  initial : ∀ s,c.init s → m.init (q s)
  cmd : ∀ s,c.cmd s=m.cmd (q s)
  off : ∀ s,c.off s=m.off (q s)
  score : ∀ s,c.score s=m.score (q s)
  safe : ∀ s,m.safe (q s) → c.safe s
  see : ∀ s b,c.see s b=m.see (q s) b
  harm : ∀ s t,c.harm s t ≤ m.harm (q s) (q t)
  permission : ∀ s e t,m.allow (q s) e (q t) → c.allow s e t
  forward : ∀ s b a e t,c.out s b a e t → m.out (q s) b a e (q t)
  -- Overapproximation alone does not establish input readiness.
  ready : ∀ s b a j,(∃ e u,m.out (q s) b a e u ∧ m.cmd u=j) →
    ∃ e t,c.out s b a e t ∧ c.cmd t=j
namespace Cover
variable {c : Game S B X A E} {m : Game T B X A E} {q : S → T}
variable (l : Cover c m q) (p : X → A)
include l
theorem simulation {s b e t} (z : c.exec p s b e t) :
    m.exec p (q s) b e (q t) := by
  unfold Game.exec at *
  rw [←l.see]
  exact l.forward _ _ _ _ _ z
theorem step {s t} (e : c.step p s t) : m.step p (q s) (q t) := by
  obtain ⟨b,v,u⟩ := e;exact ⟨b,v,l.simulation p u⟩
theorem region {s} (a : c.region p s) : m.region p (q s) := by
  induction a with
  | start i => exact .start (l.initial _ i)
  | more _ e ih => exact .more ih (l.step p e)
theorem paths (f : Nat → S) (r : Run (c.region p) (c.step p) f) :
    Run (m.region p) (m.step p) (q ∘ f) := ⟨l.region p r.1,fun i => l.step p (r.2 i)⟩
theorem transfer {H} (h : m.Win p H) : c.Win p H := by
  have tick (s) : c.tick s ↔ m.tick (q s) := by unfold Game.tick;rw [l.off,l.cmd]
  refine ⟨fun s i => l.safe _ (h.states _ (l.region p i)),?_,?_,?_,?_⟩
  · intro s i b j
    unfold Game.exec
    rw [l.see]
    exact l.ready _ _ _ _ (h.ready _ (l.region p i) b j)
  · intro s i b e t z
    obtain ⟨a,u,v,w⟩ := h.sound _ (l.region p i) b e _ (l.simulation p z)
    unfold Game.legal
    rw [l.off,l.off,l.cmd,l.score,l.score,tick]
    exact ⟨l.permission _ _ _ a,u,v,w⟩
  · obtain ⟨v,k,d⟩ := (exactBudget _ _ _ _).mp h.budget
    exact (exactBudget _ _ _ _).mpr ⟨v ∘ q,fun s i => k _ (l.initial s i),
      fun s t i e => Nat.le_trans (Nat.add_le_add_right (l.harm s t) _)
        (d _ _ (l.region p i) (l.step p e))⟩
  · intro f a fr k
    obtain ⟨n,z⟩ := h.grows _ (l.paths p f a) (by
      intro i
      obtain ⟨j,b,w⟩ := fr i
      exact ⟨j,b,(tick _).mp w⟩) k
    exact ⟨n,by rw [l.score];exact z⟩
end Cover

-- Exact two-way one-step correspondence for a chosen abstraction; stronger than inclusion.
structure Exact (c : Game S B X A E) (m : Game T B X A E) (q : S → T)
    : Prop extends Cover c m q where
  startBack : ∀ u,m.init u → ∃ s,c.init s ∧ q s=u
  liftStep : ∀ s b a e u,m.out (q s) b a e u → ∃ t,c.out s b a e t ∧ q t=u
namespace Exact
variable {c : Game S B X A E} {m : Game T B X A E} {q : S → T}
theorem liftPath (d : Exact c m q) (p : X → A) (f : Nat → T) (b : Nat → B)
    (e : Nat → E) (i : m.init (f 0)) (r : ∀ n,m.exec p (f n) (b n) (e n) (f (n+1))) :
    ∃ g : Nat → S,c.init (g 0) ∧ (∀ n,q (g n)=f n) ∧
      ∀ n,c.exec p (g n) (b n) (e n) (g (n+1)) := by
  obtain ⟨s,l,v⟩ := d.startBack _ i
  let Z := fun n => {s // q s=f n}
  have go (n) (x : Z n) : ∃ y : Z (n+1), c.exec p x.val (b n) (e n) y.val := by
    have z := r n
    unfold Game.exec at z
    rw [←x.property,←d.see] at z
    obtain ⟨t,a,j⟩ := d.liftStep _ _ _ _ _ z
    exact ⟨⟨t,j⟩,a⟩
  let g : ∀ n,Z n := Nat.rec (motive:=Z) ⟨s,v⟩ (fun n x => (go n x).choose)
  refine ⟨fun n => (g n).val,?_,fun n => (g n).property,?_⟩
  · simp only [g,Nat.rec];exact l
  · intro n; simpa only [g,Nat.rec] using (go n (g n)).choose_spec
end Exact
end Refusal
