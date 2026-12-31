import TerminalFence

/- A newly introduced fact may summarize several trusted abstract facts.
Its meaning is fixed by an external map, not selected by an applicant.
Inputs are arbitrary sets; no bound shared between successive vocabularies. -/
namespace Extension
open Anchor Ingredients CarryScope
variable {m n k : Nat}
abbrev Map (m n : Nat) := Fin m → Sites n

def project (p : Map m n) (x : Sites m) (b : Fin n) :=
  (List.finRange m).any (fun i => x i && p i b)
def basis (r : Rule m) : Sites m := fun i => r.need.contains i
def checkOne (p : Map m n) (base : Book n) (r : Rule m) :=
  let result := DenseEval.table base (project p (basis r)) n
  (List.finRange n).all fun j => !p r.give j || DenseEval.view result j

def verify (p : Map m n) (base : Book n) (candidate : Book m) :=
  candidate.all (checkOne p base)
def conserves (p : Map m n) (base : Book n) (candidate : Book m) :=
  ∀ x, Sub (project p (close candidate x)) (close base (project p x))

theorem lifted (p : Map m n) (x : Sites m) (j : Fin n) :
    project p x j=true ↔ ∃ i, x i=true ∧ p i j=true := by
  simp [project,List.any_eq_true,listed]

theorem monotone (p : Map m n) {x y : Sites m} (h : Sub x y) :
    Sub (project p x) (project p y) := by
  intro j c
  obtain ⟨i,a,b⟩ := (lifted ..).mp c
  exact (lifted ..).mpr ⟨i,h i a,b⟩

theorem cut (rs : Book n) {a b : Sites n}
    (h : Sub a (close rs b)) : Sub (close rs a) (close rs b) := by
  intro j c
  have d := (Ingredients.exact ..).mp c
  clear c
  induction d with
  | input w => exact h _ w
  | join u _ ih =>
    exact (Ingredients.exact ..).mpr (.join u (fun i x => (Ingredients.exact ..).mp (ih i x)))

theorem extendsSeed (rs : Book n) (a : Sites n) : Sub a (close rs a) :=
  fun _ c => (Ingredients.exact ..).mpr (.input c)

theorem closedMono (rs : Book n) {a b : Sites n} (h : Sub a b) :
    Sub (close rs a) (close rs b) :=
  cut rs (fun i x => extendsSeed rs b i (h i x))

theorem inspectOne (p : Map m n) (base : Book n) (r : Rule m) :
    checkOne p base r=true ↔ Sub (p r.give) (close base (project p (basis r))) := by
  simp only [checkOne,List.all_eq_true,listed,forall_const,DenseEval.row,Bool.or_eq_true,
    Bool.not_eq_true',close,CarryScope.Sub]
  constructor
  · intro f j u;rcases f j with v|v
    · rw [u] at v;contradiction
    exact v
  intro f j;cases e : p r.give j
  · exact Or.inl rfl
  exact Or.inr (f j e)

-- Exact for all possible seed sets, not all hidden real-world semantics.
theorem criterion (p : Map m n) (base : Book n) (candidate : Book m) :
    verify p base candidate=true ↔ conserves p base candidate := by
  rw [verify,List.all_eq_true]
  constructor
  · intro cert x j h
    obtain ⟨i,ci,proj⟩ := (lifted ..).mp h
    have tree := (Ingredients.exact ..).mp ci
    clear h ci
    induction tree generalizing j with
    | input a => exact extendsSeed _ _ _ ((lifted ..).mpr ⟨_,a,proj⟩)
    | @join r member _ ih =>
      have one := (inspectOne ..).mp (cert r member) j proj
      refine cut base ?_ j one
      intro q t
      obtain ⟨u,need,w⟩ := (lifted ..).mp t
      have ok : u∈r.need := by simpa [basis] using need
      exact ih u ok q w
  intro safe r member
  apply (inspectOne ..).mpr
  intro j e
  apply safe (basis r) j
  apply (lifted ..).mpr
  refine ⟨r.give,(Ingredients.exact ..).mpr (.join member ?_),e⟩
  intro i k
  exact .input (by simp [basis,k])

-- A failed local check supplies the witness seed: precisely the rule premises.
theorem falsifier {p : Map m n} {base : Book n} {candidate : Book m}
    {r : Rule m} (member : r∈candidate) (fail : checkOne p base r=false) :
    ¬Sub (project p (close candidate (basis r))) (close base (project p (basis r))) := by
  intro h
  have d : close candidate (basis r) r.give=true :=
    (Ingredients.exact ..).mpr (.join member (fun i e => .input (by simp [basis,e])))
  have q := (inspectOne p base r).mpr (fun j c => h j ((lifted ..).mpr ⟨_,d,c⟩))
  rw [fail] at q;contradiction

def compose (p : Map k m) (q : Map m n) : Map k n :=
  fun i => project q (p i)
theorem flatten (p : Map k m) (q : Map m n) (s : Sites k) :
    project (compose p q) s = project q (project p s) := by
  funext j;apply Bool.eq_iff_iff.mpr
  constructor
  · intro x
    obtain ⟨i,a,h⟩ := (lifted ..).mp x
    obtain ⟨b,d,e⟩ := (lifted ..).mp h
    exact (lifted ..).mpr ⟨b,(lifted ..).mpr ⟨i,a,d⟩,e⟩
  intro x
  obtain ⟨b,d,e⟩ := (lifted ..).mp x
  obtain ⟨i,a,h⟩ := (lifted ..).mp d
  exact (lifted ..).mpr ⟨i,a,(lifted ..).mpr ⟨b,h,e⟩⟩

theorem transitive {p : Map k m} {q : Map m n} {a : Book k} {b : Book m} {c : Book n}
    (left : verify p b a=true) (right : verify q c b=true) :
    verify (compose p q) c a=true := by
  apply (criterion ..).mpr
  intro x
  rw [flatten,flatten]
  exact fun i u => (criterion ..).mp right (project p x) i
    (monotone q ((criterion ..).mp left x) i u)
end Extension
