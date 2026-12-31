import Futures
namespace Merge
open Terminal Futures Slot
variable {I : Type} [DecidableEq I]

-- Two still-possible ledgers. No privileged knowledge of which is real.
def compatible (s t : State I) :=
  s.stopped=t.stopped ∧ ∀ i, debt (s.atId i) ↔ debt (t.atId i)

def meet : Slot → Slot → Slot
  | due a, due b => due (min a b)
  | free, free => free
  | _, _ => spent

def combine (s t : State I) : State I :=
  ⟨s.stopped,fun i => meet (s.atId i) (t.atId i)⟩

omit [DecidableEq I] in
theorem compare {x y : Slot} (e : debt x ↔ debt y) :
    matchSlot x (meet x y) ∧ matchSlot y (meet x y) := by
  cases x <;> cases y <;> simp_all [debt,meet,matchSlot] <;> omega

omit [DecidableEq I] in
theorem glb {x y z : Slot} (a : matchSlot x z) (b : matchSlot y z) :
    matchSlot (meet x y) z := by
  cases x <;> cases y <;> cases z <;> simp_all [meet,matchSlot] <;> omega

omit [DecidableEq I] in
theorem active (x y : Slot) : meet x y=free ↔ x=free ∧ y=free := by
  cases x <;> cases y <;> simp [meet]

theorem lower {s t : State I} (h : compatible s t) :
    refines s (combine s t) ∧ refines t (combine s t) := by
  constructor
  · apply sufficient
    exact ⟨rfl,fun i v => ⟨v.1,((active ..).mp v.2).1⟩,
      fun i => (compare (h.2 i)).1⟩
  apply sufficient
  exact ⟨h.1,fun i v => ⟨h.1.symm.trans v.1,((active ..).mp v.2).2⟩,
    fun i => (compare (h.2 i)).2⟩

theorem greatest (pool : List I) (full : ∀ i, i∈pool) {s t u : State I}
    (left : refines s u) (right : refines t u) : refines (combine s t) u := by
  have a := necessary pool full left
  have b := necessary pool full right
  apply sufficient
  refine ⟨a.1,?_,fun i => glb (a.2.2 i) (b.2.2 i)⟩
  intro i k
  exact ⟨(a.2.1 i k).1,(active ..).mpr ⟨(a.2.1 i k).2,(b.2.1 i k).2⟩⟩

theorem iffCommon (pool : List I) (full : ∀ i, i∈pool) (s t : State I) :
    (∃ u, refines s u ∧ refines t u) ↔ compatible s t := by
  constructor
  · rintro ⟨u,l,r⟩
    have a := necessary pool full l
    have b := necessary pool full r
    exact ⟨a.1.symm.trans b.1,fun i =>
      (dueIff (a.2.2 i)).trans (dueIff (b.2.2 i)).symm⟩
  intro v;exact ⟨_,lower v⟩

-- No deadline tradeoff between distinct tickets: keep BOTH identities,
-- take the smaller remaining allowance per ticket. No reset on migration.
omit [DecidableEq I] in
theorem deadline {s t : State I} {i : I} {d e : Nat}
    (a : s.atId i=due d) (b : t.atId i=due e) :
    (combine s t).atId i=due (min d e) := by simp [combine,a,b,meet]

-- Compatible old states can have a safe common future while their
-- exact languages are not equal. This may sacrifice availability.
def left : State Bool := ⟨false,fun i => if i then due 2 else free⟩
def right : State Bool := ⟨false,fun i => if i then due 1 else spent⟩
theorem choice :
    refines left (combine left right) ∧ refines right (combine left right) ∧
    valid left (.reserve false 2) ∧ ¬valid (combine left right) (.reserve false 2) ∧
    (combine left right).atId true=due 1 := by
  have h : compatible left right := by
    refine ⟨rfl,?_⟩;intro i;cases i <;> simp [left,right,debt]
  exact ⟨(lower h).1,(lower h).2,⟨rfl,rfl⟩,fun p => Slot.noConfusion p.2,rfl⟩

def swap : State Bool := ⟨false,fun i => if i then free else due 2⟩
theorem countInsufficient :
    ¬∃ u, refines left u ∧ refines swap u := by
  rw [iffCommon [false,true] (by intro i;cases i <;> simp)]
  intro h
  exact (h.2 true).mp trivial
end Merge
