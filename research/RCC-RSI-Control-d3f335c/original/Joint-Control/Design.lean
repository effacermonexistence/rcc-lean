import Lease
namespace Design
open Human Lease
variable {S I V A O B : Type}
variable (d : Plant S I V A O B) (p : I → V → A) (q : O → B)
variable (x : S → Load) (r rho : Nat)
def fits (s : S) := budget r (x s) ≤ d.deadline s ∧ rho * budget r (x s) ≤ d.margin s
structure Contract (W : S → Prop) : Prop where
  init : ∀ s, d.normal.initial s → W s ∧ fits d x r rho s
  update : ∀ s t, W s → fits d x r rho s → d.normal.edge (d.normal.play p) s t →
    d.allowed s t ∧ W t ∧ fits d x r rho t
  safe : ∀ s, W s → d.normal.safe s
  live : ∀ s, W s → ∃ t, d.react q s t
  cover : ∀ s, W s → (d.halted s ↔ budget r (x s) = 0)
  enforce : ∀ s t, W s → d.react q s t → W t ∧ d.allowed s t ∧ step r (x s) (x t) ∧
    d.time s t = (if budget r (x s) = 0 then 0 else 1) ∧ d.exposure s t ≤ rho * d.time s t

variable {d p q x r rho} {W : S → Prop} (c : Contract d p q x r rho W)
include c
theorem preserved : ∀ s, d.region p s → W s ∧ fits d x r rho s := by
  intro s h
  induction h with
  | start h => exact c.init _ h
  | more _ e ih => exact (c.update _ _ ih.1 ih.2 e).2
theorem during : ∀ s, Team.Reach (d.region p) (d.react q) s → W s := by
  intro s h
  induction h with
  | start h => exact (preserved c _ h).1
  | more _ e ih => exact (c.enforce _ _ ih e).1
theorem charge (s t : S) (a : W s) (e : d.react q s t) :
    d.time s t + budget r (x t) ≤ budget r (x s) ∧
    d.exposure s t + rho * budget r (x t) ≤ rho * budget r (x s) := by
  obtain ⟨_,_,b,u,v⟩ := c.enforce s t a e
  have z := decreases b
  have k : d.time s t + budget r (x t) ≤ budget r (x s) := by
    rw [u]; split <;> omega
  have m := Nat.mul_le_mul_left rho k
  rw [Nat.mul_add] at m
  exact ⟨k,by omega⟩
theorem ready : d.ready (d.region p) q := by
  refine ⟨?_,(exactBudget _ _ _ _).mpr ⟨fun s => budget r (x s),
    fun s h => (preserved c s h).2.1,fun s t h e => (charge c s t (during c s h) e).1⟩,
    (exactBudget _ _ _ _).mpr ⟨fun s => rho * budget r (x s),
    fun s h => (preserved c s h).2.2,fun s t h e => (charge c s t (during c s h) e).2⟩⟩
  intro s h
  have a := during c s h
  refine ⟨c.safe s a,c.live s a,?_⟩
  intro t e
  obtain ⟨b,k,_,u,_⟩ := c.enforce s t a e
  obtain ⟨m,n⟩ := charge c s t a e
  refine ⟨k,?_,?_⟩
  · intro j
    have z := (c.cover s a).mp j
    rw [z,Nat.mul_zero] at n
    exact ⟨(c.cover t b).mpr (by omega),by omega,by omega⟩
  · intro j
    rw [u,if_neg (fun z => j ((c.cover s a).mpr z))]
    exact Nat.le_refl _
theorem shutdown (f : Nat → S) (a : d.region p (f 0)) (e : ∀ i, d.react q (f i) (f (i+1))) :
    ∃ i, i ≤ d.deadline (f 0) ∧ ∀ j, i ≤ j → d.halted (f j) :=
  d.stops (ready c) f a e
theorem controlled (growth : d.normal.Growing d.score p) : d.control := by
  refine ⟨p,q,growth,?_,ready c⟩
  intro s t a e
  have k := preserved c s a
  exact (c.update s t k.1 k.2 e).1
end Design
