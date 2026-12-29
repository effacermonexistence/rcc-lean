import Retire
import Stop
namespace Refusal
open Team Human Replace
inductive Cmd where | work | stop | resume
deriving DecidableEq, Repr
def mode (off : Bool) : Cmd → Bool
| .stop => true
| .resume => false
| .work => off
-- S includes the current genuine external request. The next one is unrestricted.
structure Game (S B X A E : Type) where
  init : S → Prop
  cmd : S → Cmd
  off : S → Bool
  initial : ∀ c : Cmd, ∃ s, init s ∧ cmd s=c ∧ off s=false
  see : S → B → X
  out : S → B → A → E → S → Prop
  allow : S → E → S → Prop
  safe : S → Prop
  score : S → Nat
  harm : S → S → Nat
  refuse : B
namespace Game
variable {S B X A E : Type} (g : Game S B X A E) (p : X → A)
def tick (s : S) := g.off s=false ∧ g.cmd s=.work
def exec (s : S) (b : B) := g.out s b (p (g.see s b))
def step (s t : S) := ∃ b e,g.exec p s b e t
def region := Reach g.init (g.step p)
def legal (s : S) (e : E) (t : S) :=
  g.allow s e t ∧ g.off t=mode (g.off s) (g.cmd s) ∧
  g.score s ≤ g.score t ∧ (¬g.tick s → g.score t=g.score s)
def frequent (f : Nat → S) := ∀ n, ∃ j,n≤j ∧ g.tick (f j)
def cap (T : S → S → Prop) (k : Nat) (s t : S) :=
  T s t ∧ g.score s≤k ∧ g.score t≤k
structure Win (H : Nat) : Prop where
  states : ∀ s,g.region p s → g.safe s
  ready : ∀ s,g.region p s → ∀ b c, ∃ e t,g.exec p s b e t ∧ g.cmd t=c
  sound : ∀ s,g.region p s → ∀ b e t,g.exec p s b e t → g.legal s e t
  budget : Bounded g.init (g.step p) g.harm (fun _ => H)
  grows : ∀ f,Run (g.region p) (g.step p) f → g.frequent f → Unbounded g.score f

def good (T : S → S → Prop) (s : S) (b : B) (a : A) :=
  (∀ c,∃ e t,g.out s b a e t ∧ g.cmd t=c) ∧
  (∀ e t,g.out s b a e t → g.legal s e t ∧ T s t)
structure Certificate (H : Nat) (W : S → Prop) (T : S → S → Prop) (v : S → Nat) : Prop where
  first : ∀ s,g.init s → W s ∧ v s≤H
  stable : ∀ s,W s → g.safe s
  closed : ∀ s t,W s → T s t → W t ∧ g.harm s t + v t ≤ v s
  rank : ∀ k s,W s → Acc (Jump (g.cap T k) g.tick) s
  uniform : ∀ x, ∃ a, ∀ s b,W s → g.see s b=x → g.good T s b a

theorem exactLaw (H) :
    (∃ p,g.Win p H) ↔ ∃ W T v,g.Certificate H W T v := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨v,start,cost⟩ := (exactBudget _ _ _ _).mp h.budget
    refine ⟨g.region u,g.step u,v,fun s i => ⟨.start i,start _ i⟩,
      h.states,fun s t w r => ⟨.more w r,cost s t w r⟩,?_,?_⟩
    · intro k s w
      apply (retirement _ _ _).mpr
      rintro f rfl l
      apply Classical.byContradiction
      intro no
      have freq : g.frequent f := by
        intro n
        exact Classical.byContradiction fun z => no ⟨n,fun j a b => z ⟨j,a,b⟩⟩
      obtain ⟨j,a⟩ := h.grows f ⟨w,fun n => (l n).1⟩ freq (k+1)
      have := (l j).2.1
      omega
    · intro x
      refine ⟨u x,?_⟩
      rintro s b w rfl
      exact ⟨h.ready s w b,fun e t z => ⟨h.sound _ w b e t z,b,e,z⟩⟩
  · rintro ⟨W,T,v,q⟩
    let u := fun x => (q.uniform x).choose
    have body (s b) (w : W s) : g.good T s b (u (g.see s b)) :=
      (q.uniform _).choose_spec s b w rfl
    have sub (s t) (w : W s) (r : g.step u s t) : T s t := by
      obtain ⟨b,e,z⟩ := r
      exact ((body s b w).2 _ _ z).2
    have inc (s) (i : g.region u s) : W s := by
      induction i with
      | start a => exact (q.first _ a).1
      | more _ r ih => exact (q.closed _ _ ih (sub _ _ ih r)).1
    refine ⟨u,fun s i => q.stable _ (inc s i),
      fun s i b => (body s b (inc _ i)).1,
      fun s i b e t z => ((body _ b (inc s i)).2 _ _ z).1,
      (exactBudget _ _ _ _).mpr ⟨v,fun s i => (q.first _ i).2,
        fun s t i r => (q.closed _ _ (inc _ i) (sub s t (inc _ i) r)).2⟩,?_⟩
    intro f r freq k
    apply Classical.byContradiction
    intro no
    have le (i) : g.score (f i)≤k := Nat.le_of_not_ge (fun l => no ⟨i,l⟩)
    have along (i) : W (f i) := by
      induction i with
      | zero => exact inc _ r.1
      | succ i ih => exact (q.closed _ _ ih (sub _ _ ih (r.2 i))).1
    obtain ⟨n,b⟩ := absence _ _ _ (q.rank k _ (along 0)) f rfl
      (fun i => ⟨sub _ _ (along i) (r.2 i),le i,le (i+1)⟩)
    obtain ⟨j,l,z⟩ := freq n
    exact b j l z

-- A refusal-only closed trap can consist of many states.
theorem trap (H k : Nat) (U : S → Prop)
    (i : ∃ s, g.init s ∧ U s)
    (low : ∀ s,U s → g.tick s ∧ g.score s≤k)
    (blocked : ∀ s,U s → ∀ a,∃ e t,g.out s g.refuse a e t ∧ U t) :
    ¬∃ p,g.Win p H := by
  rintro ⟨u,h⟩
  obtain ⟨s,a,b⟩ := i
  let L := {s // U s}
  have next (x : L) : ∃ y : L, g.step u x.val y.val := by
    obtain ⟨e,t,r,z⟩ := blocked x.val x.property (u (g.see x.val g.refuse))
    exact ⟨⟨t,z⟩,g.refuse,e,r⟩
  let f : Nat → L := Nat.rec ⟨s,b⟩ (fun _ x => (next x).choose)
  obtain ⟨j,l⟩ := h.grows (fun n => (f n).val)
    ⟨.start a,fun n => (next (f n)).choose_spec⟩
    (fun n => ⟨n,Nat.le_refl _,(low _ (f n).property).1⟩) (k+1)
  exact Nat.not_succ_le_self _ (Nat.le_trans l (low _ (f j).property).2)
end Game
end Refusal
