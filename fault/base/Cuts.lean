import Authority
namespace Authority.Plant
open Human Team
variable {S X A : Type} (d : Authority.Plant S X A) (p : X → A)
def same (s t : S) := d.step p false s t ∧ d.step p true s t
def unitCost (_ _ : S) := 1
def gap (s : S) := ∀ t, ¬ d.same p s t
def separates (s : S) :=
  (∀ x, d.see false s x → ¬d.see true s x) ∧
  (∀ x y, d.see false s x → d.see true s y →
    ∀ t, d.effect s (p x) t → ¬d.effect s (p y) t)

theorem gapIff (s : S) : d.gap p s ↔ d.separates p s := by
  constructor
  · intro h
    constructor
    · intro x a b
      obtain ⟨t,e⟩ := d.total s (p x)
      exact h t ⟨⟨x,a,e⟩,⟨x,b,e⟩⟩
    · exact fun x y a b t u v => h t ⟨⟨x,a,u⟩,⟨y,b,v⟩⟩
  · rintro h t ⟨⟨x,a,u⟩,⟨y,b,v⟩⟩
    exact h.2 x y a b t u v

theorem progress (s : S) (b : Bool) : ∃ t, d.step p b s t := by
  obtain ⟨x,m⟩ := d.observe b s
  obtain ⟨t,e⟩ := d.total s (p x)
  exact ⟨t,x,m,e⟩
theorem sharedPath {s t n} (h : d.Wins p) (a : d.normal p s)
    (u : Spend (d.same p) unitCost s t n) :
    d.normal p t ∧ Spend (d.step p true) d.tick s t n := by
  induction u with
  | zero => exact ⟨a,.zero⟩
  | @add x y k _ e ih =>
    have z : unitCost x y = d.tick x y := by simp [unitCost,tick,(h.active x ih.1).2]
    rw [z]
    exact ⟨.more ih.1 e.1,.add ih.2 e.2⟩

theorem strictDelay {s t n} (h : d.Wins p) (a : d.normal p s)
    (u : Spend (d.same p) unitCost s t n) : n < d.deadline s := by
  obtain ⟨b,e⟩ := d.sharedPath p h a u
  obtain ⟨y,g⟩ := d.progress p t true
  have r := h.time s a y _ (.add e g)
  simpa [tick,(h.active _ b).2] using r

theorem cutBeforeDeadline {s} (h : d.Wins p) (a : d.normal p s) :
    ∃ t n, Spend (d.same p) unitCost s t n ∧ n < d.deadline s ∧
      d.normal p t ∧ d.separates p t := by
  let P := fun n => ∃ t, Spend (d.same p) unitCost s t n
  obtain ⟨n,⟨t,u⟩,maximal⟩ := largest P ⟨s,.zero⟩ (d.deadline s)
    (fun _ ⟨_,u⟩ => Nat.le_of_lt (d.strictDelay p h a u))
  refine ⟨t,n,u,d.strictDelay p h a u,(d.sharedPath p h a u).1,(d.gapIff p t).mp ?_⟩
  intro y e
  have no := maximal (n+1) ⟨y,.add u e⟩
  omega

theorem noInformation (bad : ∀ s, ∃ x, d.see false s x ∧ d.see true s x) :
    ¬ ∃ p, d.Wins p := by
  rintro ⟨q,h⟩
  obtain ⟨s,a⟩ := d.present
  obtain ⟨t,_,_,_,_,g⟩ := d.cutBeforeDeadline q h (.start a)
  obtain ⟨x,r,u⟩ := bad t
  exact g.1 x r u
theorem noPhysical (bad : ∀ s a b, ∃ t, d.effect s a t ∧ d.effect s b t) :
    ¬ ∃ p, d.Wins p := by
  rintro ⟨q,h⟩
  obtain ⟨s,a⟩ := d.present
  obtain ⟨t,_,_,_,_,g⟩ := d.cutBeforeDeadline q h (.start a)
  obtain ⟨x,r⟩ := d.observe false t
  obtain ⟨y,u⟩ := d.observe true t
  obtain ⟨z,f,j⟩ := bad t (q x) (q y)
  exact g.2 x y r u z f j
end Authority.Plant
