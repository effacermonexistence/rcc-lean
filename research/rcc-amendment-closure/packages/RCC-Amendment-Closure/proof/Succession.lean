import WordBudget
namespace Succession
open Terminal Slot
variable {I X : Type} [DecidableEq I]

/- X may include an implementation, arbitrary private memory, and its
   own rule for choosing replacements. No trusted interpreter runs in
   this model. The relation must include ALL physical outcomes, even
   those produced during an upgrade. A silent edge takes no clock tick. -/
structure Machine (X I : Type) where
  view : X → State I
  edge : X → Option (Cmd I) → X → Prop

def word (a : Option (Cmd I)) : List (Cmd I) :=
  match a with | none => [] | some c => [c]

def localOK (s : State I) (a : Option (Cmd I)) (t : State I) :=
  match a with
  | none => carry s t
  | some c => valid s c ∧ carry (step s c) t

theorem oneStep (pool : List I) (all : ∀ i, i∈pool)
    (s t : State I) (a : Option (Cmd I)) :
    localOK s a t ↔ ∀ w, legal t w → legal s (word a ++ w) := by
  cases a with
  | none => exact (Futures.exact pool all s t).symm
  | some c =>
    constructor
    · rintro ⟨ok,f⟩ w v
      exact ⟨ok,sufficient f w v⟩
    intro h
    exact ⟨(h [] trivial).1,Futures.necessary pool all
      (fun w v => (h w v).2)⟩

-- A single permitted relation can contain any number of executor
-- versions. Compatibility is checked per edge, not by their names.
inductive Path (m : Machine X I) : X → List (Cmd I) → X → Prop where
  | stay (x) : Path m x [] x
  | move {x y z a w} : m.edge x a y → Path m y w z → Path m x (word a++w) z

def respects (m : Machine X I) :=
  ∀ x a y, m.edge x a y → localOK (m.view x) a (m.view y)

-- Stronger than checking what one specific successor happens to do.
-- Include every future permitted by the advertised target ledger.
def substitutable (m : Machine X I) :=
  ∀ x y w, Path m x w y → ∀ extra, legal (m.view y) extra →
    legal (m.view x) (w++extra)

theorem substitution (pool : List I) (all : ∀ i, i∈pool)
    (m : Machine X I) : respects m ↔ substitutable m := by
  constructor
  · intro h x y w path
    induction path with
    | stay => exact fun _ k => k
    | @move a b c op suffix e _ ih =>
      intro extra q
      rw [List.append_assoc]
      exact (oneStep pool all _ _ _).mp (h a op b e) _ (ih extra q)
  intro h x op y edge
  apply (oneStep pool all _ _ _).mpr
  have p := h x y _ (.move edge (.stay _))
  simpa using p

theorem traceSafe {m : Machine X I} (ok : respects m) {x y w}
    (p : Path m x w y) : legal (m.view x) w := by
  induction p with
  | stay => trivial
  | @move a b c op suffix e _ ih =>
    have u := ok a op b e
    cases op with
    | none => exact sufficient u _ ih
    | some k => exact ⟨u.1,sufficient u.2 _ ih⟩

-- The stopped latch cannot reopen under any number of replacements.
theorem latched {m : Machine X I} (ok : respects m) {x y w}
    (p : Path m x w y) (closed : (m.view x).stopped=true) :
    (m.view y).stopped=true := by
  induction p with
  | stay => exact closed
  | @move a b c op suffix e _ ih =>
    apply ih
    have h := ok _ _ _ e
    cases op with
    | none => exact h.1.trans closed
    | some k =>
      apply h.2.1.trans
      cases k <;> simp [step,write,closed]

-- A successor able to install ANY edge including one raw output is
-- outside the protected class, regardless of how many logs it copies.
def unbounded : Machine Unit Unit :=
  ⟨fun _ => ⟨true,fun _ => spent⟩,fun _ _ _ => True⟩

theorem directFailure :
    (∃ w, Path unbounded () w () ∧ ¬legal (unbounded.view ()) w) ∧
    ¬respects unbounded := by
  have p : Path unbounded () [.emit ()] () :=
    Path.move (a:=some (.emit ())) trivial (.stay ())
  have no : ¬legal (unbounded.view ()) [.emit ()] := fun k => k.1
  exact ⟨⟨_,p,no⟩,fun h => no (traceSafe h p)⟩

-- Safety of realized runs, by itself, does not imply substitutability.
-- The apparently open target is in fact deadlocked.
def silent : Machine Bool Unit :=
  ⟨fun i => ⟨!i,fun _ => spent⟩,fun _ a _ => a=none⟩
theorem deadlocked :
    (∀ x y w, Path silent x w y → legal (silent.view x) w) ∧
    ¬respects silent := by
  constructor
  · intro x y w p
    have empty : w=[] := by
      induction p with
      | stay => rfl
      | @move _ _ _ a w e _ ih =>
        have h : a=none := e
        rw [h,ih];rfl
    rw [empty];trivial
  intro h
  have z : false=true := (h false none true rfl).1
  contradiction
end Succession
