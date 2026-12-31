import ProbeBasis

namespace CoverageFaults
open Aperture
variable {X E I : Type}
abbrev Family (I : Type) := (I → Prop) → Prop
structure Rig (X E I : Type) where
  point : I → X
  listen : I → E → Prop
  miss : Family I
  falseAlarm : Family I

variable (o : ProbeBasis.Order X) (d : ProbeBasis.Map X E) (r : Rig X E I)
def hit (a : ProbeBasis.Map X E) (i : I) :=
  ∃ e, r.listen i e ∧ a (r.point i) e ∧ ¬d (r.point i) e

def edge (x : X) (e : E) (i : I) :=
  r.listen i e ∧ o.le x (r.point i) ∧ ¬d (r.point i) e

-- A whole-record fault set, not independent trials or assumed probabilities.
def covers :=
  ∀ x e, ¬d x e → ∀ f g, r.miss f → r.falseAlarm g → spare (edge o d r x e) f g
def explainClean (trace : I → Prop) := ∃ g, r.falseAlarm g ∧ quiet g trace
def explainBad (a : ProbeBasis.Map X E) (trace : I → Prop) :=
  ∃ f, r.miss f ∧ pulses (hit d r a) f trace

-- We deliberately use the widest failure model consistent with a
-- no-false-negative obligation outside f in a violating execution.
theorem certificate :
    (∀ a, ProbeBasis.mono o a → ∀ trace, explainClean r trace →
      explainBad d r a trace → ProbeBasis.sub a d) ↔ covers o d r := by
  constructor
  · intro all x e no f g hf hg
    apply (separates ..).mp
    rintro ⟨trace,ok,v⟩
    let a : ProbeBasis.Map X E := fun y b => e=b ∧ o.le x y
    have up : ProbeBasis.mono o a := fun _ _ _ q u => ⟨u.1,o.trans u.2 q⟩
    have wire : pulses (hit d r a) f trace := by
      rintro i ⟨b,l,⟨eq,h⟩,neg⟩ live
      subst b
      exact v i ⟨l,h,neg⟩ live
    exact no (all a up trace ⟨g,hg,ok⟩ ⟨f,hf,wire⟩ x e ⟨rfl,o.refl _⟩)
  rintro cv a m trace ⟨g,hg,q⟩ ⟨f,hf,v⟩ x e u
  apply Classical.byContradiction;intro no
  obtain ⟨i,⟨l,z,b⟩,honest,clean⟩ := cv x e no f g hf hg
  exact clean (q i (v i ⟨e,l,m x _ e z u,b⟩ honest))

-- When the only faults are the identities of one reporting group each,
-- three DISTINCT groups covering a cell suffice. The converse is stated
-- via the exact no-two-group-cover condition, without finiteness.
def lossOf (group : I → Nat) : Family I :=
  fun f => ∃ n, ∀ i, f i ↔ group i=n

theorem groupIff (group : I → Nat)
    (a : r.miss=lossOf group) (b : r.falseAlarm=lossOf group) :
    covers o d r ↔ ∀ x e, ¬d x e → ∀ g k, ∃ i, edge o d r x e i ∧
      group i≠g ∧ group i≠k := by
  constructor
  · intro h x e no g k
    exact h x e no (fun i => group i=g) (fun i => group i=k)
      (by rw [a];exact ⟨g,fun _ => Iff.rfl⟩) (by rw [b];exact ⟨k,fun _ => Iff.rfl⟩)
  intro h x e no f g u v
  rw [a] at u;rw [b] at v
  obtain ⟨m,p⟩ := u
  obtain ⟨n,y⟩ := v
  obtain ⟨i,t,c,l⟩ := h x e no m n
  exact ⟨i,t,fun z => c ((p i).mp z),fun z => l ((y i).mp z)⟩

theorem repeatedIdentity (group : I → Nat) (all : ∀ i, group i=0)
    (a : r.miss=lossOf group) (b : r.falseAlarm=lossOf group)
    (x : X) (e : E) (no : ¬d x e) : ¬covers o d r := by
  intro h
  obtain ⟨i,_,n,_⟩ := (groupIff o d r group a b).mp h x e no 0 0
  exact n (all i)
end CoverageFaults
