import Horizon

/- Unknown raw authority transfers are included until there is evidence
excluding them. An absence claim is not a software command to delete an edge.
Sites, sources and protected roles must themselves be covered separately. -/
namespace Frontier
open Anchor Handoff
variable {n : Nat}
structure Survey (n : Nat) where
  declared : Layout n
  unknown : Edges n

def sub (a b : Edges n) := ∀ i j, a i j=true → b i j=true

def upper (p : Survey n) (absent : Edges n) : Layout n :=
  {p.declared with fixed := fun i j =>
    p.declared.fixed i j || (p.unknown i j && !absent i j)}

-- This class admits all simultaneous combinations, including its top.
def compatible (p : Survey n) (absent real : Edges n) :=
  sub p.declared.fixed real ∧ sub real (upper p absent).fixed

def coversAll (p : Survey n) (absent : Edges n) :=
  ∀ real, compatible p absent real →
    Protected.StaticProof {p.declared with fixed:=real}

theorem robust (p : Survey n) (a : Edges n) :
    coversAll p a ↔ viable (upper p a)=true := by
  constructor
  · intro h
    have e : compatible p a (upper p a).fixed :=
      ⟨fun i j b => by simp [upper,b],fun _ _ k => k⟩
    exact (Protected.staticProof _).mp (h _ e)
  intro ok real h
  let z : Stream n := fun _ _ _ => false
  have c : Separation.Isolated (channels (upper p a) (fun _ => real)) := by
    apply conservative ok z
    intro t i j b
    exact (Bool.or_eq_true ..).mpr (Or.inl (h.2 i j b))
  exact ⟨fun _ => real,fun _ _ _ x => x,c⟩

-- A single configured editor works simultaneously under all subgraphs.
theorem anySequence (p : Survey n) (a : Edges n) (ok : coversAll p a)
    (real offer : Stream n) (cov : ∀ t, sub (real t) (upper p a).fixed) :
    Separation.Isolated (channels (upper p a) (fun t i j =>
      real t i j || Drift.modest (upper p a) (offer t) i j)) := by
  apply conservative ((robust p a).mp ok) offer
  intro t i j r
  rcases (Bool.or_eq_true ..).mp r with b|b
  · exact (Bool.or_eq_true ..).mpr (Or.inl (cov t i j b))
  exact (Bool.or_eq_true ..).mpr (Or.inr b)

def boundary (p : Survey n) (side : Sites n) : Edges n :=
  fun i j => p.unknown i j && side i && !side j

def baseOK (p : Survey n) (side : Sites n) :=
  clean p.declared side ∧ crossing side side p.declared.fixed

-- Certificate: only potential edges crossing one separating cut need
-- proof of absence. Other uninspected edges need not be assigned false.
theorem frontierIff (p : Survey n) (a : Edges n) :
    coversAll p a ↔ ∃ side, baseOK p side ∧ sub (boundary p side) a := by
  rw [robust]
  constructor
  · intro ok
    let l := upper p a
    let side : Sites n := fun i => !(red l i)
    have b : clean l side := by
      intro i
      constructor
      · intro src;unfold side;rw [(viableIff l).mp ok i src];rfl
      intro prot;unfold side;rw [show red l i=true from includes l n i prot];rfl
    have c : crossing side side l.fixed := by
      intro i j hi e
      simp only [side,Bool.not_eq_true'] at hi ⊢
      exact (largest l).1.2 i j hi e
    refine ⟨side,⟨b,fun i j h k => c i j h (by simp [l,upper,k])⟩,?_⟩
    intro i j x
    simp only [boundary,Bool.and_eq_true,Bool.not_eq_true'] at x
    cases v : a i j with
    | true => rfl
    | false =>
      have r := c i j x.1.2 (by simp [l,upper,x.1.1,v])
      exact Bool.noConfusion (x.2.symm.trans r)
  rintro ⟨side,⟨b,c⟩,m⟩
  have q : Pool (upper p a) (fun i => side i=true) := by
    constructor
    · intro i hi
      apply Bool.eq_false_iff.mpr;intro x
      exact Bool.noConfusion (((b i).2 x).symm.trans hi)
    intro i j hi e
    rcases (Bool.or_eq_true ..).mp e with x|x
    · exact c i j hi x
    have u := (Bool.and_eq_true ..).mp x
    cases v : side j with
    | true => rfl
    | false =>
      have r := m i j (by simp [boundary,u.1,hi,v])
      simp [r] at u
  exact (viableIff _).mpr (fun i s => (largest _).2 _ q i ((b i).1 s))

-- Exact budget test on an actually safe instance. Only edges genuinely
-- absent in that instance may be certified. Pricing can be nonadditive.
def trueAbsence (real a : Edges n) := ∀ i j, a i j=true → real i j=false

theorem budgetIff (p : Survey n) (real : Edges n) (cost : Edges n → Nat)
    (mono : ∀ a b, sub a b → cost a≤cost b) (budget : Nat) :
    (∃ a, trueAbsence real a ∧ coversAll p a ∧ cost a≤budget) ↔
    ∃ side, baseOK p side ∧ trueAbsence real (boundary p side) ∧
      cost (boundary p side)≤budget := by
  constructor
  · rintro ⟨a,h,k,price⟩
    obtain ⟨s,v,x⟩ := (frontierIff p a).mp k
    exact ⟨s,v,fun i j e => h i j (x i j e),Nat.le_trans (mono _ _ x) price⟩
  rintro ⟨s,v,t,k⟩
  exact ⟨_,t,(frontierIff ..).mpr ⟨s,v,fun _ _ x => x⟩,k⟩

-- A proof of absence is a fact about the tested instance, not a restriction
-- on the universe of possible products. This bridge must be checked.
theorem implementation (p : Survey n) (real a : Edges n)
    (known : sub p.declared.fixed real)
    (envelope : ∀ i j, real i j=true → p.declared.fixed i j=true ∨ p.unknown i j=true)
    (truth : trueAbsence real a) (cert : coversAll p a) :
    Protected.StaticProof {p.declared with fixed:=real} := by
  apply cert real
  refine ⟨known,?_⟩
  intro i j e
  rcases envelope i j e with k|k
  · simp [upper,k]
  have x : a i j=false := by
    apply Bool.eq_false_iff.mpr;intro y
    exact Bool.noConfusion (e.symm.trans (truth i j y))
  simp [upper,k,x]
end Frontier
