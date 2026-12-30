import Unbounded
namespace UCB
-- State can include fixed-world tags, history and protected obligations.
-- A design includes a particular executable protocol if required.
structure Game (S K : Type) where
  seed : S → Prop
  ok : S → Prop
  edge : S → S → Prop
  wait : K → S → S → Prop
  sub : ∀ k s t, wait k s t → edge s t

variable {S K : Type} (g : Game S K)
inductive Reach : S → Prop
| start {x} : g.seed x → Reach x
| more {x y} : Reach x → g.edge x y → Reach y

def wins :=
 (∀ x, Reach g x → g.ok x) ∧
 ∀ k, ¬∃ f : Nat → S, Reach g (f 0) ∧ ∀ n, g.wait k (f n) (f (n+1))

def cert :=
 ∃ (I : S → Prop) (r : K → S → S → Prop),
 (∀ x, g.seed x → I x) ∧ (∀ x, I x → g.ok x) ∧
 (∀ x y, I x → g.edge x y → I y) ∧
 ∀ k, WellFounded (r k) ∧ ∀ x y, I x → g.wait k x y → r k y x

theorem boundary : wins g ↔ cert g := by
 constructor
 · rintro ⟨a,b⟩
   refine ⟨Reach g,fun k y x => Reach g x ∧ g.wait k x y,
     fun _ u => .start u,a,fun _ _ u e => .more u e,fun k => ⟨?_,fun _ _ u e => ⟨u,e⟩⟩⟩
   apply (Moving.wfIff _).mpr
   rintro ⟨f,h⟩
   exact b k ⟨f,(h 0).1,fun n => (h n).2⟩
 · rintro ⟨I,r,i,o,c,d⟩
   have inv (x) (a : Reach g x) : I x := by
     induction a with
     | start u => exact i _ u
     | more _ e ih => exact c _ _ ih e
   refine ⟨fun x h => o x (inv x h),?_⟩
   rintro k ⟨f,h,l⟩
   have inside (n) : I (f n) := by
     induction n with
     | zero => exact inv _ h
     | succ n ih => exact c _ _ ih (g.sub k _ _ (l n))
   exact (Moving.wfIff _).mp (d k).1 ⟨f,fun n => (d k).2 _ _ (inside n) (l n)⟩

def fault :=
 (∃ x, Reach g x ∧ ¬g.ok x) ∨
 ∃ k, ∃ f : Nat → S, Reach g (f 0) ∧ ∀ n, g.wait k (f n) (f (n+1))

theorem obstruction : ¬ wins g ↔ fault g := by
 classical
 constructor
 · intro h
   apply Classical.byContradiction
   intro b
   exact h ⟨fun x a => Classical.byContradiction (fun z => b (.inl ⟨x,a,z⟩)),fun k t => b (.inr ⟨k,t⟩)⟩
 · rintro (⟨x,a,b⟩|⟨k,t⟩) h
   · exact b (h.1 x a)
   · exact h.2 k t

theorem leastNat (P : Nat → Prop) (h : ∃ n,P n) :
    ∃ n,P n ∧ ∀ j,P j → n ≤ j := by
 obtain ⟨n,a⟩ := h
 induction n using Nat.strongRecOn with
 | ind n ih =>
   by_cases u : ∃ j,j<n ∧ P j
   · obtain ⟨j,l,v⟩ := u
     exact ih j l v
   · exact ⟨n,a,fun j v => Nat.le_of_not_gt (fun l => u ⟨j,l,v⟩)⟩

-- Heterogeneous portfolios may even have different state types.
structure Family (D : Type) where
  state : D → Type
  duties : D → Type
  game : ∀ d, Game (state d) (duties d)
  allowed : D → Prop
  price : D → Nat

variable {D : Type} (F : Family D)
def within (b : Nat) := ∃ d, F.allowed d ∧ F.price d ≤ b ∧ wins (F.game d)
theorem budget (b : Nat) :
 within F b ↔ ∃ d, F.allowed d ∧ F.price d ≤ b ∧ cert (F.game d) := by
 simp only [within,boundary]
theorem impossible (b : Nat) :
 ¬within F b ↔ ∀ d, F.allowed d → F.price d ≤ b → fault (F.game d) := by
 simp only [within,not_exists,not_and,obstruction]

theorem unified :
 (∀ d, F.allowed d → fault (F.game d)) ∨
 ∃ d, F.allowed d ∧ cert (F.game d) ∧
   (∀ b, within F b ↔ F.price d ≤ b) ∧
   (∀ e, F.allowed e → F.price e < F.price d → fault (F.game e)) := by
 by_cases h : ∃ b, within F b
 · obtain ⟨n,⟨d,a,l,w⟩,m⟩ := leastNat (within F) h
   refine Or.inr ⟨d,a,(boundary _).mp w,fun b =>
     ⟨fun u => Nat.le_trans l (m b u),fun v => ⟨d,a,v,w⟩⟩,?_⟩
   intro e y t
   apply (obstruction _).mp
   intro z
   exact (Nat.not_le_of_gt t) (Nat.le_trans l (m _ ⟨e,y,Nat.le_refl _,z⟩))
 · exact Or.inl (fun d a => (obstruction _).mp (fun w => h ⟨_,d,a,Nat.le_refl _,w⟩))

-- A finite cumulative path charge has an exact local potential.
inductive Spend (c : S → S → Nat) : S → Nat → Prop
| zero {x} : g.seed x → Spend c x 0
| add {x y n} : Spend c x n → g.edge x y → Spend c y (n+c x y)

theorem reserve (c : S → S → Nat) (B : Nat) :
 (∀ x n, Spend g c x n → n ≤ B) ↔
 ∃ M : S → Nat, (∀ x,g.seed x → M x ≤ B) ∧
 ∀ x y, Reach g x → g.edge x y → c x y + M y ≤ M x := by
 constructor
 · intro h
   let P := fun x r => ∃ n, Spend g c x n ∧ n+r=B
   have a (x) (u : Reach g x) : ∃ n,Spend g c x n := by
     induction u with
     | start i => exact ⟨_,.zero i⟩
     | more _ e ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.add p e⟩
   have l (x) : ∃ r, Reach g x → P x r ∧ ∀ j,P x j → r≤j := by
     by_cases b : Reach g x
     · obtain ⟨n,t⟩ := a x b
       obtain ⟨r,u⟩ := leastNat (P x) ⟨B-n,n,t,Nat.add_sub_of_le (h x n t)⟩
       exact ⟨r,fun _ => u⟩
     · exact ⟨0,fun u => False.elim (b u)⟩
   refine ⟨fun x => (l x).choose,fun x s => ((l x).choose_spec (.start s)).2 B ⟨0,.zero s,by omega⟩,?_⟩
   intro x y r e
   obtain ⟨n,t,eq⟩ := ((l x).choose_spec r).1
   have j := h _ _ (.add t e)
   have k := ((l y).choose_spec (.more r e)).2 (B-(n+c x y)) ⟨_,.add t e,Nat.add_sub_of_le j⟩
   change c x y + (l y).choose ≤ (l x).choose
   omega
 · rintro ⟨M,i,d⟩ x n s
   suffices Reach g x ∧ n + M x ≤ B by omega
   induction s with
   | zero u => exact ⟨.start u,by simpa using i _ u⟩
   | add _ e ih => have := d _ _ ih.1 e; exact ⟨.more ih.1 e,by omega⟩
end UCB
