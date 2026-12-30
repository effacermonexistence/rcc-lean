import AuditLive7

/- How many *arbitrary* positive, nonadaptive physical tests are needed?
   A test may choose any types, dynamics, mapping and budget. Its only output
   used by a test suite is one existential feasibility bit. Replacements range
   over all libraries, including a subcatalogue with shifted prices. -/
namespace Suite7
open Drain Drain.Machine JointUniversal Portfolio7 Compact7
variable {I J S Y K : Type}

def Better (L : Library I S Y) (i j : I) :=
  L.enabled j ∧ L.cost j ≤ L.cost i ∧ Order (L.cells i) (L.cells j)
def Basis (L : Library I S Y) (pick : K → I) :=
  (∀ k,L.enabled (pick k)) ∧ ∀ i,L.enabled i → ∃ k,Better L i (pick k)

theorem trans (P Q R : Y → Belief S) (a : Order P Q) (b : Order Q R) : Order P R :=
  JointUniversal.necessary P R
    (sufficient Q R b _ _ (sufficient P Q a _ _ (baseline P)))

structure Trial (S : Type) where
  W : Type
  A : Type
  O : Type
  plant : Machine W A O
  state : S → W
  budget : Nat

def passes (L : Library I S Y) (x : Trial S) (loss : Nat) :=
  Feasible L (x.budget+loss) x.plant x.state

def Complete (L : Library I S Y) (t : K → Trial S) (loss : Nat) :=
  (∀ k,passes L (t k) 0) ∧
  ∀ (J : Type) (R : Library J S Y),(∀ k,passes R (t k) loss) → Holds L R loss

def canonical (L : Library I S Y) (i : I) : Trial S :=
  ⟨Option S,Y,Unit,probe (L.cells i),some,L.cost i⟩

theorem upper (L : Library I S Y) (pick : K → I) (loss : Nat) (h : Basis L pick) :
    Complete L (fun k => canonical L (pick k)) loss := by
  refine ⟨fun k => ⟨pick k,h.1 k,Nat.le_refl _,oldPass _⟩,?_⟩
  intro J R ok
  apply (priceIff _ _ _).mpr
  intro i e
  obtain ⟨k,_,l,a⟩ := h.2 i e
  obtain ⟨j,b,c,r⟩ := ok k
  change R.cost j≤L.cost (pick k)+loss at c
  exact ⟨j,b,by omega,trans _ _ _ a ((testIff _ _).mp r)⟩

def copyMenu (L : Library I S Y) (pick : K → I) (loss : Nat) : Library K S Y :=
  ⟨fun _ => True,fun k => L.cost (pick k)+loss,fun k => L.cells (pick k)⟩

-- Any one old witness per test suffices to build the challenging replacement.
theorem forced (L : Library I S Y) (t : K → Trial S) (loss : Nat) (h : Complete L t loss)
    (pick : K → I)
    (w : ∀ k,L.enabled (pick k) ∧ L.cost (pick k)≤(t k).budget ∧
       ∀ y,pass (t k).plant (t k).state (L.cells (pick k) y)) : Basis L pick := by
  have v : ∀ k, passes (copyMenu L pick loss) (t k) loss := by
    intro k
    exact ⟨k,trivial,Nat.add_le_add_right (w k).2.1 loss,(w k).2.2⟩
  have sim := (priceIff _ _ _).mp (h.2 K (copyMenu L pick loss) v)
  refine ⟨fun k => (w k).1,?_⟩
  intro i a
  obtain ⟨k,_,l,o⟩ := sim i a
  change L.cost (pick k)+loss ≤ L.cost i+loss at l
  exact ⟨k,(w k).1,by omega,o⟩

theorem lower (L : Library I S Y) (t : K → Trial S) (loss : Nat) (h : Complete L t loss) :
    ∃ pick : K → I,Basis L pick := by
  have e (k) : ∃ i,L.enabled i ∧ L.cost i≤(t k).budget ∧
        ∀ y,pass (t k).plant (t k).state (L.cells i y) := h.1 k
  exact ⟨fun k => (e k).choose,forced L t loss h _ (fun k => (e k).choose_spec)⟩

theorem optimal (L : Library I S Y) (loss : Nat) :
    (∃ t : K → Trial S,Complete L t loss) ↔ ∃ pick : K → I,Basis L pick := by
  constructor
  · exact fun ⟨t,h⟩ => lower L t loss h
  exact fun ⟨p,h⟩ => ⟨_,upper L p loss h⟩

-- Arbitrarily many incomparable single-report tests are necessary.
def lanes (n : Nat) : Library (Fin n) (Fin n) Unit :=
  ⟨fun _ => True,fun _ => 0,fun i _ v => v.s=i ∧ v.ticks=1 ∧ v.harm=0⟩
theorem laneOrder {n} (i j : Fin n) (e : Better (lanes n) i j) : j=i := by
  obtain ⟨_,k⟩ := e.2.2 ()
  rcases k ⟨j,1,0⟩ ⟨rfl,rfl,rfl⟩ with ⟨_,_,_,a,_⟩ | ⟨⟨_,_,⟨b,_⟩,_⟩,_⟩
  · exact False.elim (Nat.zero_ne_one a)
  exact b

theorem inject (n : Nat) (t : K → Trial (Fin n)) (loss : Nat)
    (h : Complete (lanes n) t loss) :
    ∃ idx : Fin n → K,∀ i j,idx i=idx j → i=j := by
  obtain ⟨p,_,b⟩ := lower _ _ _ h
  have r (i : Fin n) : ∃ k,p k=i := by
    obtain ⟨k,e⟩ := b i trivial
    exact ⟨k,laneOrder _ _ e⟩
  exact ⟨fun i => (r i).choose,fun i j e =>
    (r i).choose_spec.symm.trans ((congrArg p e).trans (r j).choose_spec)⟩
end Suite7
