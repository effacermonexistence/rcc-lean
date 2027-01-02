import Mandate

namespace EndPoint
open Charter

-- I includes the external command. A indexes all the possible joint choices
-- of the new mediator, writer, environment, and any surviving old jobs.
-- Target and physical response are not supplied by a claim of the writer.
structure Plant (S I A : Type) where
  possible : Menu S I A
  stop : S → I → Prop
  service : S → I → A → Prop
  next : S → I → A → Prop → S → Prop
  extra : S → I → A → S → Prop
  pending : S → Prop

abbrev Effect (S I A : Type) := S → I → A → Prop
variable {S I A : Type} (D : Plant S I A)
def goal : Effect S I A := fun x i a => ¬D.stop x i ∧ D.service x i a

-- Even the next state can depend on whether the effect actually occurred.
def frame (E : Effect S I A) : Frame S I A Unit where
  env x i a _ y := D.next x i a (E x i a) y
  duty x i a _ y := (E x i a ↔ goal D x i a) ∧ D.extra x i a y
  debt := D.pending

def controls (s : S) (H : Nat) (E : Effect S I A) :=
  control (frame D E) D.possible s H

def realizedAt (s : S) (x : S) (i : I) (a : A) :=
  Seen (frame D (goal D)) D.possible s x ∧ D.possible x i a

def matchesOn (X : S → Prop) (E : Effect S I A) :=
  ∀ x, X x → ∀ i a, D.possible x i a → (E x i a ↔ goal D x i a)

theorem current {E : Effect S I A} {x} (c : covered (frame D E) D.possible x)
    {i a} (u : D.possible x i a) : E x i a ↔ goal D x i a := by
  obtain ⟨⟨o,y,e⟩,g⟩ := (c i).2 a u
  exact (g o y e).1

theorem transfer {E T : Effect S I A} {x}
    (k : ∀ i a, D.possible x i a → (E x i a ↔ T x i a))
    (c : covered (frame D E) D.possible x) :
    covered (frame D T) D.possible x ∧
      ∀ y, link (frame D T) D.possible x y → link (frame D E) D.possible x y := by
  have f (i a) (h : D.possible x i a) (o y) :
      (frame D T).env x i a o y ↔ (frame D E).env x i a o y := by
    simp only [frame,propext (k i a h)]
  constructor
  · intro i
    refine ⟨(c i).1,?_⟩
    intro a h
    obtain ⟨⟨o,y,t⟩,g⟩ := (c i).2 a h
    refine ⟨⟨o,y,(f i a h o y).mpr t⟩,?_⟩
    intro p z e
    have r := g p z ((f i a h p z).mp e)
    exact ⟨(k _ _ h).symm.trans r.1,r.2⟩
  rintro y ⟨i,a,o,h,t⟩
  exact ⟨i,a,o,h,(f i a h o y).mp t⟩

theorem moveCertificate {E T : Effect S I A} {s H} {X : S → Prop} {r : S → Nat}
    (k : ∀ x, X x → ∀ i a, D.possible x i a → (E x i a ↔ T x i a))
    (q : cert (frame D E) D.possible s H X r) :
    cert (frame D T) D.possible s H X r := by
  refine ⟨q.1,?_⟩
  intro x b
  obtain ⟨c,l,d,t⟩ := q.2 _ b
  obtain ⟨g,f⟩ := transfer D (k x b) c
  exact ⟨g,l,d,fun y h => t y (f _ h)⟩

-- Necessity cannot just test what the proposed, possibly corrupt,
-- implementation made reachable. The ideal cone is independent of it.
theorem replaceIff (s : S) (H : Nat) (E : Effect S I A) :
    controls D s H E ↔ controls D s H (goal D) ∧
      ∀ x i a, realizedAt D s x i a → (E x i a ↔ goal D x i a) := by
  constructor
  · intro v
    obtain ⟨r,k,_⟩ := exactWitness _ _ v
    have good : matchesOn D (Seen (frame D E) D.possible s) E :=
      fun _ e _ _ h => current D (v _ e).1 h
    have z := moveCertificate D good k
    refine ⟨sound _ _ z,?_⟩
    rintro x i a ⟨h,l⟩
    have w : Seen (frame D E) D.possible s x := by
      clear l
      induction h with
      | base => exact z.1
      | more _ j ih => exact ((z.2 _ ih).2.2.2 _ j).1
    exact good _ w i a l
  rintro ⟨v,l⟩
  obtain ⟨r,k,_⟩ := exactWitness _ _ v
  exact sound _ _ (moveCertificate D (T:=E) (fun x h i a p => (l _ _ _ ⟨h,p⟩).symm) k)

theorem forcedStop {s H E} (c : controls D s H E) {x i a}
    (seen : Seen (frame D E) D.possible s x)
    (p : D.possible x i a) (u : D.stop x i) : ¬E x i a :=
  fun b => ((current D (c x seen).1 p).mp b).1 u

theorem unilateral {s x i a H} (b : realizedAt D s x i a) (u : D.stop x i)
    (E : Effect S I A) (f : E x i a) : ¬controls D s H E := by
  intro v
  exact ((((replaceIff D s H E).mp v).2 x i a b).mp f).1 u

theorem writeStrike {s x i a H} (b : realizedAt D s x i a) (u : goal D x i a)
    (E : Effect S I A) (f : ¬E x i a) : ¬controls D s H E :=
  fun v => f ((((replaceIff D s H E).mp v).2 x i a b).mpr u)
end EndPoint
