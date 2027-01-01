import TwinLab
import RCCBoundary
import RCCAdoption
import Reality
import Control

/- Prefix decisions with adversarial outcomes. All variables in S
   other than the observed prefix are proof data, not reader inputs.
   One transition is a whole decision episode; histories may be states. -/
namespace Spine
open Horizon
variable {S V A K C : Type}

structure Plant (S V A K C : Type) where
  seed : S → Prop
  inhabited : ∃ s, seed s
  signal : S → Stream V
  next : S → Nat → A → S → Prop
  legal : S → Nat → A → S → Prop
  pending : K → S → S → Prop
  charge : C → S → S → Nat
  cap : C → Nat

abbrev Rule (V A : Type) := (n : Nat) → (Fin n → V) → Option A

def first (f : Rule V A) (x : Stream V) (n : Nat) (a : A) :=
  f n (view x n)=some a ∧ ∀ m, m<n → f m (view x m)=none

theorem transport {f : Rule V A} {x y n a}
    (e : view y n=view x n) (h : first f x n a) : first f y n a := by
  refine ⟨by rw [e];exact h.1,?_⟩
  intro m lt
  rw [Horizon.restrict (Nat.le_of_lt lt) e]
  exact h.2 m lt

theorem unique {f : Rule V A} {x n m a b}
    (h : first f x n a) (g : first f x m b) : n=m ∧ a=b := by
  have q : n=m := by
    rcases Nat.lt_trichotomy n m with l|l|l
    · exact Option.noConfusion (h.1.symm.trans (g.2 _ l))
    · exact l
    exact Option.noConfusion (g.1.symm.trans (h.2 _ l))
  subst m
  exact ⟨rfl,Option.some.inj (h.1.symm.trans g.1)⟩

variable (d : Plant S V A K C)
def edge (f : Rule V A) (s t : S) :=
  ∃ n a, first f (d.signal s) n a ∧ d.next s n a t
def good (f : Rule V A) (s : S) :=
  (∃ t, edge d f s t) ∧
  ∀ n a, first f (d.signal s) n a → ∀ t, d.next s n a t → d.legal s n a t

def loop (f : Rule V A) : UCB.Game S K where
  seed := d.seed
  ok := good d f
  edge := edge d f
  wait k s t := edge d f s t ∧ d.pending k s t
  sub _ _ _ h := h.1

-- External specification on all reachable outcomes and all finite costs.
def achieves (f : Rule V A) :=
  UCB.wins (loop d f) ∧
    ∀ c s b, UCB.Spend (loop d f) (d.charge c) s b → b≤d.cap c
def realizable := ∃ f, achieves d f

structure Witness (S K C : Type) where
  keep : S → Prop
  credit : C → S → Nat
  rank : K → S → S → Prop
  wf : ∀ k, WellFounded (rank k)

-- No reader appears in this certificate.
def init (w : Witness S K C) :=
  ∀ s, d.seed s → w.keep s ∧ ∀ c, w.credit c s≤d.cap c
def valid (w : Witness S K C) (s : S) (n : Nat) (a : A) :=
  (∃ t, d.next s n a t) ∧ ∀ t, d.next s n a t →
    d.legal s n a t ∧ w.keep t ∧
    (∀ c, d.charge c s t+w.credit c t≤w.credit c s) ∧
    ∀ k, d.pending k s t → w.rank k t s
def common (w : Witness S K C) (n : Nat) (v : Fin n → V) (a : A) :=
  ∀ t, w.keep t → view (d.signal t) n=v → valid d w t n a
def certificate :=
  ∃ w : Witness S K C, init d w ∧
    ∀ s, w.keep s → ∃ n a, common d w n (view (d.signal s) n) a

theorem necessity : realizable d → certificate d := by
  rintro ⟨f,win,budget⟩
  let g := loop d f
  obtain ⟨I,r,a,_,cl,dec⟩ := (UCB.boundary g).mp win
  have inside (s) (h : UCB.Reach g s) : I s := by
    induction h with
    | start m => exact a _ m
    | more _ e ih => exact cl _ _ ih e
  have cap (c : C) := (UCB.reserve g (d.charge c) (d.cap c)).mp (budget c)
  let w : Witness S K C := ⟨UCB.Reach g,fun c => Classical.choose (cap c),
    r,fun k => (dec k).1⟩
  have purse (c : C) := Classical.choose_spec (cap c)
  refine ⟨w,fun _ h => ⟨.start h,fun c => (purse c).1 _ h⟩,?_⟩
  intro s m
  obtain ⟨_,n,u,k,_⟩ := (win.1 s m).1
  refine ⟨n,u,?_⟩
  intro t h e
  have act := transport e k
  have ok : good d f t := win.1 t h
  constructor
  · obtain ⟨y,n',v,hv,j⟩ := ok.1
    obtain ⟨rfl,rfl⟩ := unique act hv
    exact ⟨y,j⟩
  intro y j
  have step : g.edge t y := ⟨n,u,act,j⟩
  exact ⟨ok.2 n u act y j,.more h step,fun c => (purse c).2 t y h step,
    fun q delay => (dec q).2 t y (inside t h) ⟨step,delay⟩⟩

-- Earliest certified prefix. No prefix is given a different action
-- according to the true state. The choice operation need not be effective.
theorem synthesize : certificate d → realizable d := by
  classical
  rintro ⟨w,seed,ends⟩
  let f : Rule V A := fun n v =>
    if h : ∃ a, common d w n v a then some (Classical.choose h) else none
  have admissible (s) (m : w.keep s) (n a) (h : first f (d.signal s) n a) :
      valid d w s n a := by
    have q := h.1
    unfold f at q
    split at q
    · next k =>
      have e := Option.some.inj q
      rw [←e];exact Classical.choose_spec k s m rfl
    contradiction
  have stops (s) (m : w.keep s) : ∃ n a, first f (d.signal s) n a := by
    obtain ⟨i,a,k⟩ := ends s m
    let P := fun n => ∃ u, common d w n (view (d.signal s) n) u
    obtain ⟨n,h,minimal⟩ := UCB.leastNat P ⟨i,a,k⟩
    refine ⟨n,Classical.choose h,?_,?_⟩
    · unfold f;rw [dif_pos h]
    intro j l
    have no : ¬P j := fun r => Nat.not_le_of_gt l (minimal j r)
    unfold f;rw [dif_neg no]
  let g := loop d f
  have all (s t) (m : w.keep s) (e : g.edge s t) :
      w.keep t ∧ (∀ c, d.charge c s t+w.credit c t≤w.credit c s) ∧
      ∀ k, d.pending k s t → w.rank k t s := by
    obtain ⟨n,a,h,b⟩ := e
    exact ((admissible s m n a h).2 t b).2
  have reachable (s) (h : UCB.Reach g s) : w.keep s := by
    induction h with
    | start p => exact (seed _ p).1
    | more _ k ih => exact (all _ _ ih k).1
  refine ⟨f,(UCB.boundary g).mpr ?_,?_⟩
  · refine ⟨w.keep,w.rank,fun s h => (seed s h).1,?_,fun s t m e => (all s t m e).1,
      fun k => ⟨w.wf k,fun s t m e => (all s t m e.1).2.2 k e.2⟩⟩
    intro s m
    obtain ⟨n,a,h⟩ := stops s m
    obtain ⟨t,z⟩ := (admissible s m n a h).1
    exact ⟨⟨t,n,a,h,z⟩,fun j u k y b => ((admissible s m j u k).2 y b).1⟩
  intro c
  exact (UCB.reserve g (d.charge c) (d.cap c)).mpr
    ⟨w.credit c,fun s h => (seed s h).2 c,fun s t m e => (all s t (reachable s m) e).2.1 c⟩

theorem exact : realizable d ↔ certificate d :=
  ⟨necessity d,synthesize d⟩
end Spine
