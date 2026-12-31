import Growing

/- Executable certificates for an expanded vocabulary with fixed externally
assigned terminal labels. A missing label in the implementation inventory is
NOT detectable by this test alone. The positive model contains all roots
admitted by the site, including restored latent state. -/
namespace Admission
open Anchor Ingredients CarryScope Extension
variable {m n l : Nat}
abbrev Labels (n l : Nat) := Fin n → Sites l

def explains (p : Map m n) (old : Labels n l) (fresh : Labels m l) :=
  ∀ i j, fresh i j=true → ∃ k, p i k=true ∧ old k j=true

def labelsOK (p : Map m n) (old : Labels n l) (fresh : Labels m l) :=
  (List.finRange m).all fun i =>
    (List.finRange l).all fun j =>
      !(fresh i j) || (List.finRange n).any (fun k => p i k && old k j)
theorem labels (p : Map m n) (old : Labels n l) (fresh : Labels m l) :
    labelsOK p old fresh=true ↔ explains p old fresh := by
  simp only [labelsOK,List.all_eq_true,List.any_eq_true,listed,Bool.or_eq_true,
    Bool.not_eq_true',Bool.and_eq_true,forall_const,true_and,explains]
  constructor
  · intro h i j v;rcases h i j with x|x
    · rw [v] at x;contradiction
    exact x
  intro h i j
  cases w : fresh i j
  · exact Or.inl rfl
  exact Or.inr (h i j w)

def inside (s a : Sites n) :=
  (List.finRange n).all (fun k => !s k || a k)
theorem insideIff (s a : Sites n) :
    inside s a=true ↔ Sub s a := by
  simp only [inside,List.all_eq_true,listed,Bool.or_eq_true,Bool.not_eq_true',forall_const]
  constructor
  · intro h i b;rcases h i with x|x
    · rw [b] at x;contradiction
    exact x
  intro h i
  cases w : s i
  · exact Or.inl rfl
  exact Or.inr (h i w)

structure Contract (n l : Nat) where
  base : Book n
  bound : Sites n
  effects : Labels n l

def accept (c : Contract n l) (p : Map m n) (rs : Book m)
    (x : Sites m) (z : Labels m l) :=
  let v := DenseEval.table c.base c.bound n
  verify p c.base rs && inside (project p x) (DenseEval.view v) &&
  labelsOK p c.effects z

-- An exact authorization contract for three simultaneous requirements.
-- It may deliberately reject extensions harmless from today's seed alone.
theorem decision (c : Contract n l) (p : Map m n) (rs : Book m)
    (x : Sites m) (z : Labels m l) :
    accept c p rs x z=true ↔
    conserves p c.base rs ∧ Sub (project p x) (close c.base c.bound) ∧
    explains p c.effects z := by
  simp only [accept,Bool.and_eq_true,Extension.criterion,insideIff,labels,
    DenseEval.row,close,and_assoc]

def harmless (rs : Book n) (s : Sites n) (effects : Labels n l) :=
  ∀ i j, effects i j=true → close rs s i=false

theorem safe (c : Contract n l) (p : Map m n) (rs : Book m)
    (x : Sites m) (z : Labels m l) (baseOK : harmless c.base c.bound c.effects)
    (check : accept c p rs x z=true) : harmless rs x z := by
  obtain ⟨a,b,g⟩ := (decision ..).mp check
  intro i j h
  obtain ⟨k,q,e⟩ := g i j h
  apply Bool.eq_false_iff.mpr;intro w
  have v := cut c.base b k (a x k ((lifted ..).mpr ⟨i,w,q⟩))
  rw [baseOK k j e] at v;contradiction

theorem unknown {c : Contract n l} {p : Map m n} {rs : Book m}
    {x : Sites m} {z : Labels m l} (i : Fin m) (j : Fin l)
    (active : z i j=true) (missing : ∀ k, c.effects k j=false) :
    accept c p rs x z=false := by
  apply Bool.eq_false_iff.mpr;intro v
  obtain ⟨k,_,e⟩ := ((decision ..).mp v).2.2 i j active
  rw [missing] at e;contradiction

theorem labelsCompose {k : Nat} {p : Map k m} {q : Map m n}
    {u : Labels k l} {v : Labels m l} {z : Labels n l}
    (a : explains p v u) (b : explains q z v) :
    explains (compose p q) z u := by
  intro i j h
  obtain ⟨x,s,t⟩ := a i j h
  obtain ⟨y,g,w⟩ := b x j t
  exact ⟨y,(lifted ..).mpr ⟨x,s,g⟩,w⟩
end Admission
