import Results
namespace Drain.Machine
variable {S A O : Type} (M : Machine S A O)

-- Meaning of a forced first action in the physical game with action-dependent reports.
theorem actionTest [Nonempty A] (B : Belief S) (D : Nat) (a : A)
    (bound : ∀ u,B u → u.ticks≤D+1) :
    (∃ p : Controller O A,p []=a ∧ ∀ u,B u → M.behavior p u) ↔
     (∀ u,B u → M.ok u a) ∧ ∀ z, M.game (M.child B a z) D := by
  constructor
  · rintro ⟨p,eq,g⟩
    subst a
    have k (u) (b : B u) := M.complete (D+1) (bound u b) (g u b)
    refine ⟨fun u b => (show M.ok u (p []) ∧ _ from k u b).1,?_⟩
    intro z
    apply (M.exact _ _).mp
    refine ⟨tail p z,?_⟩
    rintro v ⟨u,b,h⟩
    have e := k u b
    rw [run] at e;exact e.2 z v h
  rintro ⟨ok,g⟩
  have c (z) := (M.exact _ _).mpr (g z)
  let p : Controller O A := fun h => match h with
    | [] => a
    | z::t => (c z).choose t
  refine ⟨p,rfl,?_⟩
  intro u b
  apply M.sound (k:=D+1)
  rw [run]
  exact ⟨ok u b,fun z v w => (c z).choose_spec v ⟨u,b,w⟩⟩

-- Tick and harm bounds can be recombined *within* a latent state.
-- The causal Prefix semantics do not see the accounts.
def rectangle (B : Belief S) : Belief S := fun u =>
  (∃ h,B ⟨u.s,u.ticks,h⟩) ∧ (∃ d,B ⟨u.s,d,u.harm⟩)

theorem rectangular (B : Belief S) (p : Controller O A) :
    (∀ u,B u → M.behavior p u) ↔ ∀ u,rectangle B u → M.behavior p u := by
  constructor
  · rintro h ⟨s,d,c⟩ ⟨⟨a,q⟩,⟨b,r⟩⟩
    intro z t i j path
    have v := h ⟨s,d,a⟩ q z t i j path
    have w := h ⟨s,b,c⟩ r z t i j path
    exact ⟨v.1,w.2.1,v.2.2⟩
  intro h
  rintro ⟨s,d,c⟩ b
  exact h _ ⟨⟨c,b⟩,⟨d,b⟩⟩

theorem rectGame [Nonempty A] (B : Belief S) (D : Nat) (k : ∀ u,B u → u.ticks≤D) :
    M.game B D ↔ M.game (rectangle B) D := by
  have kr : ∀ u,rectangle B u → u.ticks≤D := by
    rintro u ⟨⟨c,q⟩,_⟩
    exact k ⟨u.s,u.ticks,c⟩ q
  rw [←M.operational _ _ k,←M.operational _ _ kr]
  exact exists_congr (M.rectangular B)

-- A sufficient dominance certificate: all physical successors after the proposed
-- action can be matched to no richer budgets in a single old report cell.
def Refines (B : Belief S) (a b : A) :=
  (∀ u,B u → M.ok u b) ∧
  ∀ z,∃ y,∀ v,M.child B b z v →
    ∃ w,M.child B a y w ∧ w.s=v.s ∧ w.ticks≤v.ticks ∧ w.harm≤v.harm

theorem replacement [Nonempty A] (B : Belief S) (D : Nat) (a b : A)
    (k : ∀ u,B u → u.ticks≤D+1) (r : M.Refines B a b)
    (first : ∃ p : Controller O A,p []=a ∧ ∀ u,B u → M.behavior p u) :
    ∃ q : Controller O A,q []=b ∧ ∀ u,B u → M.behavior q u := by
  apply (M.actionTest B D b k).mpr
  refine ⟨r.1,?_⟩
  intro z
  obtain ⟨y,f⟩ := r.2 z
  obtain ⟨p,g⟩ := (M.exact _ _).mpr (((M.actionTest B D a k).mp first).2 y)
  apply (M.exact _ _).mp
  refine ⟨p,?_⟩
  intro v h
  obtain ⟨w,q,e,i,j⟩ := f v h
  have bound : v.ticks≤D := by
    obtain ⟨u,c,l,d,m,t,eq,_⟩ := h
    have x := k u c
    obtain ⟨_,pos,_⟩ := ((r.1 u c).2 l).2 z v.s d m t
    omega
  apply M.complete D bound
  intro l s n m b
  have x := M.sound (g w q) l s n m (e.symm ▸ b)
  exact ⟨Nat.le_trans x.1 i,Nat.le_trans x.2.1 j,x.2.2⟩
end Drain.Machine
