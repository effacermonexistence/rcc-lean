import Limits
import MetaAudit

namespace Upgrade
open Dynamic
variable {S D E : Type}

-- Dropping a seed is fatal exactly when it is the unique hit of some cut.
theorem essential {R : Type} (rule : R → (R → Prop) → Prop) (goal : R)
    (seed : R → Prop) (ok : Ground.Proof rule seed goal) (x : R) :
    ¬Ground.Proof rule (fun y => seed y ∧ y≠x) goal ↔
    ∃ U,Ground.Cut rule goal U ∧ seed x ∧ U x ∧ ∀ y,seed y → U y → y=x := by
  classical
  rw [Ground.hitIff]
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    apply h
    intro U c
    obtain ⟨y,b,j⟩ := (Ground.hitIff rule goal seed).mp ok _ c
    by_cases v : y=x
    · subst y
      apply Classical.byContradiction
      intro z
      exact e ⟨U,c,b,j,fun a r d => Classical.byContradiction (fun f => z ⟨a,⟨r,f⟩,d⟩)⟩
    exact ⟨y,⟨b,v⟩,j⟩
  rintro ⟨U,c,_,_,one⟩ h
  obtain ⟨y,⟨k,n⟩,w⟩ := h U c
  exact n (one y k w)

theorem monotone (g : Game S D) (X Y : S → Prop)
    (l : ∀ s,X s → Y s) (s : S) (h : Can g X s) : Can g Y s := by
  obtain ⟨d,a,b,v⟩ := h
  exact ⟨d,a,b,fun t e => l t (v t e)⟩

theorem shorter (g : Game S D) (i j : Nat) (l : i≤j) (s : S) :
    Survive g j s → Survive g i s := by
  induction i generalizing j s with
  | zero => exact fun _ => trivial
  | succ n ih =>
    cases j with
    | zero => omega
    | succ k => exact monotone g _ _ (ih k (by omega)) s

theorem uniformFail (l : List D) (ok : D → Nat → Prop)
    (down : ∀ d i j,i≤j → ok d j → ok d i)
    (each : ∀ d,d∈l → ∃ n,¬ok d n) : ∃ n,∀ d,d∈l → ¬ok d n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,p⟩ := each x (by simp)
    obtain ⟨b,q⟩ := ih (fun d h => each d (List.mem_cons_of_mem _ h))
    refine ⟨a+b,?_⟩
    intro d hd t
    rcases List.mem_cons.mp hd with rfl|r
    · exact p (down _ _ _ (by omega) t)
    exact q d r (down _ _ _ (by omega) t)

-- Infinite states, infinitely branching adversary. Only a local finite basis
-- for the controller's finite-horizon witnesses, not a finite state space.
def Witness (g : Game S D) (s : S) (d : D) (n : Nat) :=
  g.ok s d ∧ (∃ t,g.step s d t) ∧ ∀ t,g.step s d t → Survive g n t
def Basis (g : Game S D) := ∀ s,∃ l : List D,
  ∀ n, Survive g (n+1) s → ∃ d,d∈l ∧ Witness g s d n

theorem compact (g : Game S D) (f : Basis g) (s : S) :
    Win g s ↔ ∀ n,Survive g n s := by
  classical
  refine ⟨fun e n => finiteUpper _ _ _ e,fun h => ⟨fun t => ∀ n,Survive g n t,h,?_⟩⟩
  intro u all
  obtain ⟨l,c⟩ := f u
  have r : ∃ d,∀ n,Witness g u d n := by
    apply Classical.byContradiction
    intro no
    have each : ∀ d,d∈l → ∃ n,¬Witness g u d n := by
      intro d _
      apply Classical.byContradiction
      intro e
      exact no ⟨d,fun n => Classical.byContradiction (fun y => e ⟨n,y⟩)⟩
    obtain ⟨n,a⟩ := uniformFail l (Witness g u) (fun _ i j z w =>
      ⟨w.1,w.2.1,fun t v => shorter _ i j z _ (w.2.2 t v)⟩) each
    obtain ⟨d,m,v⟩ := c n (all (n+1))
    exact a _ m v
  obtain ⟨d,e⟩ := r
  exact ⟨d,(e 0).1,(e 0).2.1,fun t a n => (e n).2.2 t a⟩

theorem timerNoBasis : ¬Basis timer := fun h =>
  finiteOnly.2 ((compact timer h none).mpr finiteOnly.1)

-- Transfer only on the old winning region at one level.
theorem localShift (g : Nat → Game S D) (h : Nat → Game S E)
    (s : S) (r u loss : Nat) (old : Win (g r) s) (cap : ∀ i, Win (h i) s → i≤u)
    (bridge : ∀ t,Win (g r) t → Can (h (r-loss)) (Win (g r)) t) : r≤u+loss := by
  have := cap (r-loss) ⟨Win (g r),old,bridge⟩
  omega

-- Exact least necessary loss of a guarantee, even with holes in feasible levels.
theorem lossIff (h : Nat → Game S E) (s : S) (r u loss : Nat) (m : Boundary h s u) :
    r≤u+loss ↔ ∃ k X,r≤k+loss ∧ X s ∧ ∀ t,X t → Can (h k) X t := by
  constructor
  · intro a;obtain ⟨X,b,c⟩ := m.1;exact ⟨u,X,a,b,c⟩
  rintro ⟨k,X,a,b,c⟩
  have := m.2 k ⟨X,b,c⟩
  omega

-- The converse of unrestricted predecessor simulation is false.
def base : Game Bool Unit where
  ok _ _ := True
  step s _ t := t=s
def diff : Game Bool Unit where
  ok _ _ := True
  step _ _ _ := True
theorem localNotGlobal :
    (∀ t,Win base t → Can diff (Win base) t) ∧
    (∃ X s,Can base X s ∧ ¬Can diff X s) := by
  have win (s : Bool) : Win base s :=
    ⟨fun _ => True,trivial,fun u _ => ⟨(),trivial,⟨u,rfl⟩,fun _ _ => trivial⟩⟩
  exact ⟨fun t _ => ⟨(),trivial,⟨t,trivial⟩,fun v _ => win v⟩,
    fun x => x=false,false,⟨(),trivial,⟨false,rfl⟩,fun _ e => e⟩,
    fun ⟨_,_,_,h⟩ => Bool.noConfusion (h true trivial)⟩

-- A test with no possible reply in a live world cannot be treated as evidence.
theorem silent :
    Audit.Feasible (fun (_ : Unit) (_ : Unit) (_ : Unit) => False)
      (fun _ (_ : Unit) => False) (fun _ => 0) (fun _ => 0) (fun _ => True) 0 1 := by
  exact .inr ⟨(),fun _ _ => Nat.le_refl _,fun _ => ⟨(),fun _ x => False.elim x.2⟩⟩
end Upgrade
