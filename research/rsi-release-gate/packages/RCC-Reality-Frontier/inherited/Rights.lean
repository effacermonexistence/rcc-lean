import Apparent
namespace Rights
open HistoryLaw
variable {S Q U A D V J C O : Type}
local notation "X" => Agency.State S (List U) Q
variable (g : Plant S Q U A D V J C O)
-- 'allow' can be an intersection over admissible norms at that point.
-- The judge of this predicate need not be the running policy.
variable (allow : Agency.State S (List U) Q → U → J → Prop)
def respects (p : V → D) :=
  staffed g ∧ physical g p ∧ ∀ x,Here g p x → ∀ u a j o s,
    edge g p x u a j o s → allow x u j

def move (B : X → Prop) (r : X → X → Prop) (x : X) (u : U) (d : D) :=
  g.healthy x.real ∧ g.access x.real u ∧
  (∀ a,∃ j o s,g.step x.real u a d j o s) ∧
  ∀ a j o s,g.step x.real u a d j o s →
    g.process x.real u a d j o s ∧ (∀ c,g.direct u=some c → g.cmd j=c) ∧
    g.spec.ok x.duty (g.cmd j) o ∧ allow x u j ∧ B (post g x u j o s) ∧
    (g.spec.wait x.duty (g.cmd j) o → r (post g x u j o s) x)
def certificate :=
  staffed g ∧ ∃ (B : X → Prop) (r : X → X → Prop),
    (∀ s q,g.start s q → B ⟨s,[],q⟩) ∧ WellFounded r ∧
    ∀ v,∃ d,∀ x u,B x → g.visible x.real u=v → move g allow B r x u d

theorem synthesize : (∃ p,respects g allow p) ↔ certificate g allow := by
  constructor
  · rintro ⟨p,l,⟨ok,term⟩,rights⟩
    let r := fun y x => Here g p x ∧ delay g p x y
    refine ⟨l,Here g p,r,fun _ _ h => .init h,(Moving.wfIff r).mpr ?_,?_⟩
    · rintro ⟨f,m⟩;exact term ⟨f,(m 0).1,fun i => (m i).2⟩
    intro v
    refine ⟨p v,?_⟩
    rintro x u t rfl
    have a := ok x t u
    refine ⟨a.1,a.2.1,a.2.2.1,?_⟩
    intro i j o s h
    have b := a.2.2.2 i j o s h
    exact ⟨b.1,b.2.1,b.2.2,rights x t u i j o s h,
      Here.step (a:=i) t h,fun h' => ⟨t,u,i,j,o,s,h,h',rfl⟩⟩
  rintro ⟨l,B,r,s,w,h⟩
  let p := fun v => (h v).choose
  have rule (x : X) (u) (b : B x) : move g allow B r x u (choose g p x u) :=
    (h _).choose_spec _ _ b rfl
  have inv (x : X) (t : Here g p x) : B x := by
    induction t with
    | init e => exact s _ _ e
    | @step x u a j o z _ e ih => exact ((rule x u ih).2.2.2 a j o z e).2.2.2.2.1
  refine ⟨p,l,⟨?_,?_⟩,?_⟩
  · intro x b u
    have k := rule x u (inv x b)
    refine ⟨k.1,k.2.1,k.2.2.1,?_⟩
    intro i j o z t
    have a := k.2.2.2 i j o z t
    exact ⟨a.1,a.2.1,a.2.2.1⟩
  · rintro ⟨f,q,t⟩
    have next (i) (b : B (f i)) : B (f (i+1)) ∧ r (f (i+1)) (f i) := by
      obtain ⟨u,a,j,o,z,e,k,d⟩ := t i
      rw [d]
      have y := ((rule _ u b).2.2.2 a j o z e).2.2.2.2
      exact ⟨y.1,y.2 k⟩
    have all (n) : B (f n) := by
      induction n with
      | zero => exact inv _ q
      | succ n ih => exact (next n ih).1
    exact (Moving.wfIff r).mp w ⟨f,fun i => (next i (all i)).2⟩
  exact fun x b u i j o z t => ((rule x u (inv x b)).2.2.2 i j o z t).2.2.2.1

theorem exactSpecial (p : V → D) (f : Ref U J) :
    respects g (fun x u j => j=f x.ref u) p ↔ serves g p f := by
  rw [removeGhost]
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  constructor
  · rintro a _ u j ⟨x,h,rfl,i,o,z,e⟩;exact a _ h u i j o z e
  exact fun t x h u i j o z e => t _ u j ⟨x,h,rfl,i,o,z,e⟩

-- If a robust intersection is empty at a reachable context, abstention
-- must be explicitly acceptable; stalling is not free.
theorem nonempty (p : V → D) (s : respects g allow p) (x : X)
    (h : Here g p x) (u : U) : ∃ j,allow x u j ∧ ∀ c,g.direct u=some c → g.cmd j=c := by
  obtain ⟨a⟩ := s.1.1
  have v := s.2.1.1 x h u
  obtain ⟨j,o,z,e⟩ := v.2.2.1 a
  exact ⟨j,s.2.2 x h u a j o z e,(v.2.2.2 a j o z e).2.1⟩

-- One must discharge each outstanding request, not merely avoid an
-- infinite consecutive run of waits. This trace can keep an older job open.
theorem interleave :
    (∀ n : Nat, ¬(n%2=0 ∧ (n+1)%2=0)) ∧
    (∀ k : Nat, ∃ n, k≤n ∧ n%2=0) := by
  exact ⟨fun _ => by omega,fun k => ⟨2*k,by omega,by omega⟩⟩
end Rights
