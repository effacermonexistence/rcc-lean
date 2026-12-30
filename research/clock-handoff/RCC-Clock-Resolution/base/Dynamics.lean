import Foundations
import Renewal
namespace Dynamic
variable {S D : Type}
structure Game (S D : Type) where
 ok : S → D → Prop
 step : S → D → S → Prop
def Can (g : Game S D) (X : S → Prop) (s : S) :=
 ∃ d, g.ok s d ∧ (∃ t, g.step s d t) ∧ ∀ t, g.step s d t → X t
def Win (g : Game S D) (s : S) :=
 ∃ X : S → Prop, X s ∧ ∀ u, X u → Can g X u

theorem transfer {E : Type} (g : Game S D) (f : Game S E)
 (h : ∀ X s, Can g X s → Can f X s) (s : S) : Win g s → Win f s := by
 rintro ⟨X,a,b⟩
 exact ⟨X,a,fun u hu => h X u (b u hu)⟩

theorem fixed (g : Game S D) (s : S) : Win g s ↔ Can g (Win g) s := by
 constructor
 · rintro ⟨X,h,hx⟩
   obtain ⟨d,a,b,c⟩ := hx s h
   exact ⟨d,a,b,fun t ht => ⟨X,c t ht,hx⟩⟩
 · intro hs
   let U := fun t => t = s ∨ Win g t
   refine ⟨U,Or.inl rfl,?_⟩
   intro t ht
   rcases ht with rfl | ⟨X,a,b⟩
   · obtain ⟨d,h,k,z⟩ := hs
     exact ⟨d,h,k,fun _ e => Or.inr (z _ e)⟩
   · obtain ⟨d,h,k,z⟩ := b t a
     exact ⟨d,h,k,fun _ e => Or.inr ⟨X,z _ e,b⟩⟩

-- Even after perfect observation: every allowed choice can be forced out.
theorem lostIff (g : Game S D) (s : S) :
 ¬ Win g s ↔ ∀ d, g.ok s d → (∃ t, g.step s d t) →
   ∃ t, g.step s d t ∧ ¬ Win g t := by
 rw [fixed]
 constructor
 · intro hn d hd live
   apply Classical.byContradiction
   intro bad
   exact hn ⟨d,hd,live,fun t e => Classical.byContradiction (fun k => bad ⟨t,e,k⟩)⟩
 · rintro h ⟨d,x,y,z⟩
   obtain ⟨t,e,ht⟩ := h d x y
   exact ht (z t e)

def Survive (g : Game S D) : Nat → S → Prop
 | 0 => fun _ => True
 | n+1 => Can g (Survive g n)

theorem finiteUpper (g : Game S D) (s : S) (n : Nat) :
 Win g s → Survive g n s := by
 induction n generalizing s with
 | zero => exact fun _ => trivial
 | succ n ih =>
   intro h
   obtain ⟨d,a,b,c⟩ := (fixed g s).mp h
   exact ⟨d,a,b,fun t e => ih t (c t e)⟩

theorem stabilize (g : Game S D) (n : Nat)
 (h : ∀ u, Survive g n u → Survive g (n+1) u) (s : S) :
 Win g s ↔ Survive g n s :=
 ⟨finiteUpper g s n,fun a => ⟨Survive g n,a,h⟩⟩

def Boundary (g : Nat → Game S D) (s : S) (r : Nat) :=
 Win (g r) s ∧ ∀ k, Win (g k) s → k ≤ r

-- One-sided margin bound under a shifted predecessor simulation.
theorem shiftBound (g h : Nat → Game S D) (s : S) (r u loss : Nat)
 (old : Boundary g s r) (new : Boundary h s u)
 (sim : ∀ k X t, Can (g (k+loss)) X t → Can (h k) X t) : r ≤ u+loss := by
 by_cases hl : loss ≤ r
 · have a : Win (g (r-loss+loss)) s := by rw [Nat.sub_add_cancel hl]; exact old.1
   have z := new.2 (r-loss) (transfer _ _ (sim (r-loss)) s a)
   omega
 · omega

-- Exact change of least sufficient resource on adjacent update versions.
def MinCost (P : Nat → Prop) (c : Nat) := P c ∧ ∀ k, P k → c ≤ k
theorem costJump (p q : Nat → Prop) (a b : Nat)
 (_x : MinCost p a) (y : MinCost q b) (mono : ∀ i j, i ≤ j → q i → q j) :
 a < b ↔ ¬ q a := by
 constructor
 · exact fun h u => Nat.not_le_of_gt h (y.2 a u)
 · intro h
   exact Nat.lt_of_not_ge (fun k => h (mono b a k y.1))

-- Counterexample: arbitrary finite lookahead succeeds, no infinite policy.
def timer : Game (Option Nat) Nat where
 ok s _ := s ≠ some 0
 step s d t := match s with
 | none => t = some d
 | some k => t = some (k-1)
theorem countdown (n : Nat) : Survive timer n (some n) := by
 induction n with
 | zero => trivial
 | succ n ih =>
   refine ⟨0,by simp [timer],⟨some n,rfl⟩,?_⟩
   intro t e
   change t = some n at e
   exact e.symm ▸ ih
theorem finiteOnly : (∀ n, Survive timer n none) ∧ ¬ Win timer none := by
 constructor
 · intro n
   cases n with
   | zero => trivial
   | succ n =>
     refine ⟨n,by simp [timer],⟨some n,rfl⟩,?_⟩
     intro t e
     change t = some n at e
     exact e.symm ▸ countdown n
 · have lose : ∀ n, ¬ Win timer (some n) := by
     intro n
     induction n with
     | zero =>
       rintro h
       obtain ⟨_,a,_⟩ := (fixed _ _).mp h
       exact a rfl
     | succ n ih =>
       intro h
       obtain ⟨_,_,_,c⟩ := (fixed _ _).mp h
       exact ih (c (some n) rfl)
   intro h
   obtain ⟨d,_,_,c⟩ := (fixed _ _).mp h
   exact lose d (c (some d) rfl)
end Dynamic
