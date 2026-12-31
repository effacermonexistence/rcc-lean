import FaultCuts
namespace Charters
open Mobile Turnover FaultCuts WitnessCut
variable {Q : Type}

/- Q is the public view, not a privileged bit saying the transition
   is safe. Bad worlds can share the required service question.
   The risk budgets are upper bounds on possible loss, NOT the budget
   the incoming code would choose to report about itself. -/
structure Book (Q : Type) where
  active : Q → Row
  miss : Q → Nat
  detectors : Q → Row
  memory : Q → Q → Row
  rival : Q → Q → Prop
  rejectLoss : Q → Risk
  jointLoss : Q → Q → Risk
  eligible : ∀ q, detectors q ⊆ active q
  sharedLeft : ∀ q u, memory q u ⊆ active q
  sharedRight : ∀ q u, memory q u ⊆ active u

def support (c : Book Q) : Rule Q Nat := fun q => electorate (c.active q) (c.miss q)

def obligations (c : Book Q) : Spec Q Nat where
  need := support c
  invalid q d := ∃ v, admissible (c.rejectLoss q) v ∧ d=reliable (c.detectors q) v
  contest q u d := c.rival q u ∧ ∃ v, admissible (c.jointLoss q u) v ∧
    d=reliable (c.memory q u) v

def validCut (c : Book Q) :=
  ∀ q, c.miss q + loss (c.rejectLoss q) < size (c.detectors q)
def forkCut (c : Book Q) :=
  ∀ q u, c.rival q u → c.miss q + c.miss u + loss (c.jointLoss q u) <
    size (c.memory q u)
def ready (c : Book Q) := validCut c ∧ forkCut c

theorem validity (c : Book Q) :
    blocks (obligations c) (support c) ↔ validCut c := by
  constructor
  · intro ok q
    apply (singleCut _ _ _ _ (c.eligible q)).mp
    exact fun s y v m => ok q s _ y ⟨v,m,rfl⟩
  rintro ok q s _ k ⟨v,t,rfl⟩
  exact (singleCut _ _ _ _ (c.eligible q)).mpr (ok q) s k v t

theorem uniqueness (c : Book Q) :
    excludes (obligations c) (support c) ↔ forkCut c := by
  constructor
  · intro ok q u clash
    apply (doubleCut _ _ _ _ _ _ (c.sharedLeft q u) (c.sharedRight q u)).mp
    exact fun s t g h v a => ok q u s t _ g h ⟨clash,v,a,rfl⟩
  rintro ok q u s t _ g h ⟨clash,v,a,rfl⟩
  exact (doubleCut _ _ _ _ _ _ (c.sharedLeft q u) (c.sharedRight q u)).mpr
    (ok q u clash) s t g h v a

-- Necessity is over all receipt-only local policies meeting service,
-- even if not a threshold or monotone. The model gives no other signal.
theorem frontier (c : Book Q) :
    (∃ a, serves (obligations c) a ∧ ¬breach (obligations c) a ∧
        ¬fork (obligations c) a) ↔ ready c := by
  rw [WitnessCut.exact]
  exact and_congr (validity c) (uniqueness c)

theorem safe (c : Book Q) (ok : ready c) :
    sound (obligations c) (support c) :=
  ⟨(validity c).mpr ok.1,(uniqueness c).mpr ok.2⟩

-- The actual acceptance algorithm can change. Requiring it to use
-- a specific threshold implementation is not necessary.
structure Version (Q : Type) where
  book : Book Q
  accepts : Rule Q Nat

def qualified (v : Version Q) :=
  sound (obligations v.book) v.accepts ∧ serves (obligations v.book) v.accepts

theorem projection (v : Version Q) (ok : qualified v) : ready v.book :=
  (frontier _).mp ⟨v.accepts,ok.2,(single ..).mp ok.1.1,(double ..).mp ok.1.2⟩

def standard (c : Book Q) : Version Q := ⟨c,support c⟩
theorem deploy (c : Book Q) : qualified (standard c) ↔ ready c :=
  ⟨projection _,fun h => ⟨safe c h,fun _ _ t => t⟩⟩

theorem unrepresented (c : Book Q) (q : Q) (blind : c.detectors q=[]) :
    ¬ready c := by
  intro h
  have inequality := h.1 q
  simp [blind,size,ids] at inequality

theorem disjoint (c : Book Q) (q u : Q) (conflict : c.rival q u)
    (separate : c.memory q u=[]) : ¬ready c := by
  intro h
  have inequality := h.2 q u conflict
  simp [separate,size,ids] at inequality

-- The maximal omission toll for two equally available competing views.
theorem symmetric (c : Book Q) (q u : Q) (m : Nat)
    (a : c.miss q=m) (b : c.miss u=m) :
    (c.miss q+c.miss u+loss (c.jointLoss q u)<size (c.memory q u)) ↔
    2*m+loss (c.jointLoss q u)+1≤size (c.memory q u) := by omega
end Charters
