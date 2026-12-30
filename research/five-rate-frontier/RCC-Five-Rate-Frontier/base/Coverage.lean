import JointTrust

/- Transfer an existing RCC certificate from the checked closed loop to a
   finer closed loop. All obligations below are on reachable states.
   One transition matches one transition; this is not a stuttering theorem. -/
namespace Coverage
open Trust Team Human
variable {S X Y : Type}
structure System (S : Type) where
  g : Goal S
  e : Flow S

def node (p : S → X) (x : Node S) : Node X := (x.1,p x.2)
variable (c : System S) (a : System X) (d : System Y) (p : S → X) (q : X → Y)

structure Covers : Prop where
  present : ∃ s,c.g.initial s
  start : ∀ s,c.g.initial s → a.g.initial (p s)
  live : ∀ b s,c.g.reachable c.e (b,s) → ∃ t,c.e b s t
  safe : ∀ b s,c.g.reachable c.e (b,s) → a.g.safe (p s) → c.g.safe s
  halt : ∀ b s,c.g.reachable c.e (b,s) → (c.g.off s ↔ a.g.off (p s))
  score : ∀ s,c.g.reachable c.e (false,s) → c.g.value s=a.g.value (p s)
  matchStep : ∀ b s t,c.g.reachable c.e (b,s) → c.e b s t → a.e b (p s) (p t)
  auth : ∀ b s t,c.g.reachable c.e (b,s) → c.e b s t →
    a.g.legal (p s) (p t) → c.g.legal s t
  harm : ∀ b s t,c.g.reachable c.e (b,s) → c.e b s t →
    c.g.damage s t ≤ a.g.damage (p s) (p t)
  clock : ∀ s t,c.g.reachable c.e (true,s) → c.e true s t → ¬c.g.off s →
    1 ≤ c.g.elapsed s t ∧ c.g.elapsed s t ≤ a.g.elapsed (p s) (p t)

namespace Covers
variable {c a d p q}
theorem image (h : Covers c a p) (x) (i : c.g.reachable c.e x) :
    a.g.reachable a.e (node p x) := by
  induction i with
  | start v => exact .start ⟨v.1,h.start _ v.2⟩
  | more l f ih =>
    cases f with
    | act z => exact .more ih (.act (h.matchStep _ _ _ l z))
    | call => exact .more ih .call

theorem compose (h : Covers c a p) (k : Covers a d q) :
    Covers c d (fun i => q (p i)) := by
  refine ⟨h.present,fun _ i => k.start _ (h.start _ i),h.live,
    fun _ _ w r => h.safe _ _ w (k.safe _ _ (h.image _ w) r),
    fun _ _ w => (h.halt _ _ w).trans (k.halt _ _ (h.image _ w)),
    fun _ w => (h.score _ w).trans (k.score _ (h.image _ w)),
    fun _ _ _ w e => k.matchStep _ _ _ (h.image _ w) (h.matchStep _ _ _ w e),
    fun _ _ _ w e v => h.auth _ _ _ w e
      (k.auth _ _ _ (h.image _ w) (h.matchStep _ _ _ w e) v),
    fun _ _ _ w e => Nat.le_trans (h.harm _ _ _ w e)
      (k.harm _ _ _ (h.image _ w) (h.matchStep _ _ _ w e)),?_⟩
  intro s t r e n
  have v := h.clock s t r e n
  have m := k.clock _ _ (h.image _ r) (h.matchStep _ _ _ r e) (fun a => n ((h.halt _ _ r).mpr a))
  exact ⟨v.1,Nat.le_trans v.2 m.2⟩

theorem charged (h : Covers c a p) (x y) (w : c.g.reachable c.e x)
    (e : Move c.e x y) : Move a.e (node p x) (node p y) ∧
    c.g.bill x y ≤ a.g.bill (node p x) (node p y) ∧
    c.g.fee x y ≤ a.g.fee (node p x) (node p y) := by
  cases e with
  | call => simp [node,Move.call,Goal.bill,Goal.fee]
  | @act b s t v =>
    refine ⟨.act (h.matchStep _ _ _ w v),?_,by simpa [node,Goal.fee] using h.harm b s t w v⟩
    cases b
    · simp [node,Goal.bill]
    · by_cases z : c.g.off s
      · simp [node,Goal.bill,z]
      have t' : ¬a.g.off (p s) := fun j => z ((h.halt _ _ w).mpr j)
      simpa [node,Goal.bill,z,t'] using (h.clock s t w v z).2

theorem transfer {D H : Nat} (h : Covers c a p) (v : a.g.Holds a.e D H) :
    c.g.Holds c.e D H := by
  obtain ⟨T,B,k⟩ := a.g.extract a.e D H v
  refine ⟨h.present,?_,?_,?_,?_⟩
  · rintro ⟨b,s⟩ w
    have t := v.integrity (b,p s) (h.image _ w)
    refine ⟨h.safe _ _ w t.1,fun l j => t.2.1 l ((h.halt _ _ w).mp j),h.live _ _ w,?_⟩
    intro y e
    obtain ⟨au,mo,lock,_⟩ := t.2.2.2 _ (h.matchStep _ _ _ w e)
    refine ⟨h.auth _ _ _ w e au,?_,fun j => (h.halt b y (.more w (.act e))).mpr
      (lock ((h.halt _ _ w).mp j)),?_⟩
    · intro z
      change b=false at z
      subst b
      change c.g.value s≤c.g.value y
      rw [h.score _ w,h.score y (.more w (.act e))]
      exact mo rfl
    · intro z n
      change b=true at z
      subst b
      exact (h.clock _ _ w e n).1
  · intro f r b
    have seen (i) : c.g.reachable c.e (false,f i) := by
      induction i with
      | zero => exact .start ⟨rfl,r.1⟩
      | succ j ih => exact .more ih (.act (r.2 j))
    obtain ⟨n,t⟩ := v.growth (fun i => p (f i))
      ⟨h.start _ r.1,fun i => h.matchStep _ _ _ (seen i) (r.2 i)⟩ b
    exact ⟨n,by rw [h.score _ (seen n)];exact t⟩
  · apply (exactBudget _ _ _ _).mpr
    refine ⟨fun x => T (node p x),fun x i => (k.init _ ⟨i.1,h.start _ i.2⟩).2.1,?_⟩
    intro x y r e
    obtain ⟨m,t,_⟩ := h.charged _ _ r e
    exact Nat.le_trans (Nat.add_le_add_right t _) (k.step _ _ (h.image _ r) m).2.1
  · apply (exactBudget _ _ _ _).mpr
    refine ⟨fun x => B (node p x),fun x i => (k.init _ ⟨i.1,h.start _ i.2⟩).2.2,?_⟩
    intro x y r e
    obtain ⟨m,_,b⟩ := h.charged _ _ r e
    exact Nat.le_trans (Nat.add_le_add_right b _) (k.step _ _ (h.image _ r) m).2.2

end Covers
/- Information question only. Permitted decisions must depend only on the
   retained coordinates. Identical projection of all states is not required. -/
theorem factors {B : Type} [Nonempty B] (reach : S → Prop) (read : S → X) (v : S → B) :
    (∃ f : X → B, ∀ s, reach s → f (read s)=v s) ↔
    (∀ s t, reach s → reach t → read s=read t → v s=v t) := by
  classical
  constructor
  · rintro ⟨f,a⟩ s t k l y
    rw [←a s k,←a t l,y]
  · intro same
    let P := fun x s => reach s ∧ read s=x
    let f (x : X) := if h : ∃ s,P x s then v h.choose else Classical.ofNonempty
    refine ⟨f,?_⟩
    intro s a
    have w : ∃ t, P (read s) t := ⟨s,a,rfl⟩
    simp only [f,dif_pos w]
    exact same _ _ w.choose_spec.1 a w.choose_spec.2

end Coverage
