import Portfolio7

/- A deterministic, blocked-on-absence implementation of the universal test.
   No set of all possible debit pairs must be enumerated. -/
namespace Compact7
open JointUniversal Drain Drain.Machine Portfolio7
variable {S Y : Type} (P Q : Y → Belief S)

def timeSet (y : Y) (s : S) (i : Nat) := ∃ j,P y ⟨s,i,j⟩
def harmSet (y : Y) (s : S) (j : Nat) := ∃ i,P y ⟨s,i,j⟩
def debit (y : Y) (s : S) (d c : Nat) :=
  Info.Least (timeSet P y s) d ∧ Info.Least (harmSet P y s) c

theorem uniqueCost (y : Y) (s : S) (d c a b)
    (x : debit P y s d c) (u : debit P y s a b) : d=a ∧ c=b :=
  ⟨Nat.le_antisymm (x.1.2 _ u.1.1) (u.1.2 _ x.1.1),
   Nat.le_antisymm (x.2.2 _ u.2.1) (u.2.2 _ x.2.1)⟩

def probe : Machine (Option S) Y Unit :=
  {test P with out := fun x y _ w d c =>
    w=none ∧ match x with | none => False | some s => debit P y s d c }

theorem localTest (s : S) (t h : Nat) (p : Controller Unit Y) :
    (probe P).behavior p ⟨some s,t,h⟩ ↔ Enough P (p []) ⟨s,t,h⟩ := by
  constructor
  · intro e
    have w := (probe P).complete (t+1) (Nat.le_succ _) e
    rw [run] at w
    by_cases a : forced P s
    · exact .inl a
    obtain ⟨z,q,d,c,g⟩ := (w.1.2 a).1
    obtain ⟨_,_,l,k⟩ := (w.1.2 a).2 z q d c g
    have f : debit P (p []) s d c := g.2
    obtain ⟨j,b⟩ := f.1.1
    obtain ⟨i,r⟩ := f.2.1
    exact .inr ⟨⟨d,j,b,l⟩,⟨i,c,r,k⟩⟩
  intro ok
  apply Machine.sound (k:=1)
  rw [run]
  refine ⟨⟨latch P (some s),?_⟩,?_⟩
  · intro live
    change ¬forced P s at live
    obtain ⟨⟨i,j,a,l⟩,⟨i',j',b,k⟩⟩ := ok.resolve_left live
    obtain ⟨d,v⟩ := Info.attain (timeSet P (p []) s) ⟨i,j,a⟩
    obtain ⟨c,f⟩ := Info.attain (harmSet P (p []) s) ⟨j',i',b⟩
    refine ⟨⟨(),none,d,c,rfl,v,f⟩,?_⟩
    intro z t' d' c' u
    have m : debit P (p []) s d' c' := u.2
    obtain ⟨b0,a0⟩ := m.1.1
    have nz : d'≠0 := fun j => live ⟨p [],b0,j ▸ a0⟩
    exact ⟨trivial,Nat.pos_of_ne_zero nz,Nat.le_trans (m.1.2 _ ⟨j,a⟩) l,
      Nat.le_trans (m.2.2 _ ⟨i',b⟩) k⟩
  rintro z u ⟨_,d,c,g,_,_⟩
  rw [run,g.1]
  exact ⟨trivial,latch P none trivial⟩

theorem testIff :
    (∀ z,pass (probe P) some (Q z)) ↔ Order P Q := by
  constructor
  · intro h z
    obtain ⟨p,w⟩ := h z
    exact ⟨p [],fun v m => (localTest _ _ _ _ _).mp (w v m)⟩
  intro h z
  obtain ⟨y,v⟩ := h z
  exact ⟨fun _ => y,fun u r => (localTest _ _ _ _ _).mpr (v u r)⟩

theorem deterministic (P : Y → Belief S) (a : Option S) (y : Y)
    {z z' t t' d d' c c'} (v : (probe P).out a y z t d c)
    (w : (probe P).out a y z' t' d' c') : z=z' ∧ t=t' ∧ d=d' ∧ c=c' := by
  refine ⟨Subsingleton.elim _ _,v.1.trans w.1.symm,?_⟩
  cases a with
  | none => exact False.elim v.2
  | some s => exact uniqueCost P y s d c d' c' v.2 w.2

variable {I J : Type}
theorem basis (L : Library I S Y) (R : Library J S Y) (k : Nat) :
    Holds L R k ↔ ∀ i,L.enabled i →
      Feasible R (L.cost i+k) (probe (L.cells i)) some := by
  rw [priceIff]
  constructor
  · intro h i a
    obtain ⟨j,b,c,f⟩ := h i a
    exact ⟨j,b,c,(testIff _ _).mpr f⟩
  intro h i a
  obtain ⟨j,b,c,f⟩ := h i a
  exact ⟨j,b,c,(testIff _ _).mp f⟩

theorem oldPass : ∀ y,pass (probe P) some (P y) :=
  (testIff _ _).mpr (necessary _ _ (baseline P))

-- The max-min certificate: upper witnesses must cover every old option;
-- one bottleneck option with a lower witness makes the bound exact.
theorem exactCost (L : Library I S Y) (R : Library J S Y) (v : I → Nat) (i : I)
    (ok : L.enabled i) (top : ∀ j,L.enabled j → v j ≤ v i)
    (b : ∀ j,L.enabled j → Info.Least (fun k =>
       Feasible R (L.cost j+k) (probe (L.cells j)) some) (v j)) :
    Info.Least (Holds L R) (v i) := by
  constructor
  · apply (basis _ _ _).mpr
    intro j c
    obtain ⟨x,f,l,t⟩ := (b j c).1
    exact ⟨x,f,Nat.le_trans l (Nat.add_le_add_left (top _ c) _),t⟩
  exact fun k w => (b i ok).2 k ((basis _ _ _).mp w i ok)
end Compact7
