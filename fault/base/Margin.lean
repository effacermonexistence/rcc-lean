import Shield
namespace Shield
-- Fault scenarios may disable arbitrary correlated subsets of the protections.
-- sabotage is defined for the entire coalition, not for individual votes.
structure Design (S B X A E F : Type) where
  init : S → Prop
  present : ∃ s, init s
  see : S → B → X
  raw : S → B → A → E → S → Prop
  possible : S → B → A → F → Prop
  cost : S → B → A → F → Nat
  survives : S → B → A → F → E → S → Prop
  normal : S → B → A → F
  baseline : ∀ s b a, possible s b a (normal s b a) ∧ cost s b a (normal s b a)=0
  weakest : ∀ s b a f e t,possible s b a f →
    survives s b a (normal s b a) e t → survives s b a f e t
  permit : S → B → E → S → Prop
  score : S → Nat
namespace Design
variable {S B X A E F : Type} (d : Design S B X A E F)
def game (k : Nat) : Game S B X A E where
  init := d.init
  present := d.present
  see := d.see
  result s b a e t := d.raw s b a e t ∧ ∃ f, d.possible s b a f ∧
    d.cost s b a f ≤ k ∧ d.survives s b a f e t
  permit := d.permit
  score := d.score
def target (grow : Bool) (W : S → Prop) (R : Nat → S → S → Prop) (s : S) (b : B) (e : E) (t : S) :=
  d.permit s b e t ∧ W t ∧ (grow=true → ∀ j,d.score t≤j → R j t s)
-- To prevent vacuous results at every severity we require an available default outcome.
def live (s : S) (b : B) (a : A) :=
  ∃ e t,d.raw s b a e t ∧ d.survives s b a (d.normal s b a) e t
def Margin (grow : Bool) (W : S → Prop) (R : Nat → S → S → Prop)
    (s : S) (b : B) (a : A) (k : Nat) :=
  ∀ e t,d.raw s b a e t → ¬d.target grow W R s b e t →
    ∀ f,d.possible s b a f → d.survives s b a f e t → k < d.cost s b a f

-- Tight: a disabling event that costs exactly k suffices to lose this certificate.
theorem localCut (grow W R s b a k) (l : d.live s b a) :
    (d.game k).Good grow W R s b a ↔ d.Margin grow W R s b a k := by
  constructor
  · intro h e t u bad f v z
    exact Nat.lt_of_not_ge fun le => bad (h.2 e t ⟨u,f,v,le,z⟩)
  · intro h
    obtain ⟨e,t,u,p⟩ := l
    obtain ⟨v,n⟩ := d.baseline s b a
    refine ⟨⟨e,t,u,_,v,by rw [n];omega,p⟩,?_⟩
    rintro y j ⟨w,f,m,c,z⟩
    exact Classical.byContradiction fun bad => Nat.not_lt.mpr c (h _ _ w bad _ m z)
theorem marginLaw (grow k) (liveAll : ∀ s b a, d.live s b a) :
    (∃ p,(d.game k).Win p grow) ↔
    ∃ W R, (∀ s,d.init s → W s) ∧ (∀ j, WellFounded (R j)) ∧
       ∀ x, ∃ a, ∀ s b, W s → d.see s b=x → d.Margin grow W R s b a k := by
  rw [Game.criterion]
  constructor
  · rintro ⟨W,R,i,w,c⟩
    refine ⟨W,R,i,w,fun x => ?_⟩
    obtain ⟨a,h⟩ := c x
    exact ⟨a,fun s b v u => (d.localCut _ _ _ _ _ _ _ (liveAll s b a)).mp (h s b v u)⟩
  · rintro ⟨W,R,i,w,c⟩
    refine ⟨W,R,i,w,fun x => ?_⟩
    obtain ⟨a,h⟩ := c x
    exact ⟨a,fun s b v u => (d.localCut _ _ _ _ _ _ _ (liveAll s b a)).mpr (h s b v u)⟩
end Design

-- Uniform family with h simultaneous effective barriers. One correlated fault
-- of cost c can defeat all h; no use of independence.
namespace Example
inductive Effect where | upgrade | forbidden
def plant (h c : Nat) : Design Nat (Nat → Bool) Unit Unit Effect (Nat × Bool) where
  init s := s=0
  present := ⟨0,rfl⟩
  see _ _ := ()
  raw s _ _ e t := (e=.upgrade ∧ t=s+1) ∨ (e=.forbidden ∧ t=s)
  possible _ _ _ _ := True
  cost _ _ _ f := f.1 + if f.2 then c else 0
  survives _ b _ f e _ := e=.upgrade ∨ ((h≤f.1 ∨ f.2=true) ∧ b 0=true)
  normal _ _ _ := (0,false)
  baseline _ _ _ := ⟨trivial,rfl⟩
  weakest _ _ _ _ _ _ _ z := by
    rcases z with v|⟨v,q⟩
    · exact .inl v
    · simp at v;exact .inr ⟨.inl (by omega),q⟩
  permit _ _ e _ := e=.upgrade
  score := id

theorem threshold (h c k : Nat) :
    (∃ p, ((plant h c).game k).Win p true) ↔ k < min h c := by
  let d := (plant h c).game k
  constructor
  · intro win
    apply Nat.lt_of_not_ge
    intro le
    have v : ∃ f : Nat × Bool,(f.1 + if f.2 then c else 0) ≤ k ∧ (h≤f.1 ∨ f.2=true) := by
      by_cases a : h≤k
      · exact ⟨(h,false),a,.inl (Nat.le_refl _)⟩
      · exact ⟨(0,true),by simp;omega,.inr rfl⟩
    obtain ⟨f,q,z⟩ := v
    exact d.forced (s:=0) rfl (fun _ => true)
      (fun _ => ⟨.forbidden,0,⟨.inr ⟨rfl,rfl⟩,f,trivial,q,.inr ⟨z,rfl⟩⟩,by
        change Effect.forbidden ≠ Effect.upgrade; intro z; cases z⟩) true win
  · intro l
    let p := fun _ : Unit => ()
    have good (s b e t) (v : d.exec p s b e t) : e=.upgrade ∧ t=s+1 := by
      obtain ⟨r,f,_,q,z⟩ := v
      change (f.1 + if f.2 then c else 0) ≤ k at q
      have a : e=Effect.upgrade := by
        rcases z with j|⟨u,_⟩
        · exact j
        · split at q <;> simp_all <;> omega
      subst e
      rcases r with i|⟨i,_⟩
      · exact i
      · cases i
    refine ⟨p,fun s _ b => ⟨.upgrade,s+1,.inl ⟨rfl,rfl⟩,(0,false),trivial,
      Nat.zero_le _,.inl rfl⟩,fun s _ b e t v => (good s b e t v).1,?_⟩
    intro _ j f run n
    have ub (i) : i≤f i := by
      induction i with
      | zero => omega
      | succ i ih =>
        obtain ⟨b,e,v⟩ := run.2 i
        rw [(good _ b e _ v).2];omega
    exact ⟨n+j,by omega,show j < f (n+j+1) from by have := ub (n+j+1);omega⟩
end Example
end Shield
