import TripM
namespace Mutable
open Blueprint
variable {S W I R A J : Type} (D : Plant S W I R A J)

-- Removing duplicate resources doesn't change this test; the installed set
-- never determines which faults are possible (that is a separate model).
theorem upward [Inhabited A] {s : S} {P Q : Pool I} (k : sub P Q)
    (e : kernel D P s) : kernel D Q s := by
  obtain ⟨X,h,w⟩ := e
  refine ⟨X,h,?_⟩
  intro x a
  obtain ⟨N,t,g⟩ := (preDemand ..).mp (w x a)
  exact (preDemand ..).mpr ⟨N,t,fun j v => k _ (g _ v)⟩

def transversal {T : Type} (E : T → I → Prop) (P : Pool I) :=
  ∀ t, ∃ i, P i ∧ E t i

def obstructions (s : S) (L : {U : Pool I // ¬kernel D U s}) (i : I) := ¬L.val i

theorem dualFamily [Inhabited A] (s : S) (P : Pool I) :
    kernel D P s ↔ transversal (obstructions D s) P := by
  classical
  constructor
  · intro e L
    apply Classical.byContradiction
    intro k
    exact L.property (upward D (fun i v => Classical.byContradiction
      (fun q => k ⟨i,v,q⟩)) e)
  intro h
  apply Classical.byContradiction
  intro k
  obtain ⟨_,v,b⟩ := h ⟨P,k⟩
  exact b v
end Mutable

-- The converse is constructive at the instance level. Each public
-- configuration identifies a row. A read returns its bit on incident
-- ports and returns zero on every other port. No terminal support cost.
namespace Incidence
open Mutable Blueprint
variable {T I : Type} (E : T → I → Prop)
noncomputable def signal (s : T) (b : Bool) (i : I) : Bool := by
  classical
  exact if E s i then b else false

noncomputable def plant : Plant T (T × Bool) I Bool Unit Unit where
  initial s w := w.1=s
  see w i r l v := r=signal E w.1 w.2 i ∧ l=false ∧ v=w
  truth w := w.2
  live _ a _ _ := a.1=true
  interrupted _ _ u _ := u=true
  after _ _ _ _ := True
  needs _ _ := False
  budget _ := 1
  begins s := ⟨(s,false),rfl⟩
  responds _ _ := ⟨_,_,_,rfl,rfl,rfl⟩

variable (s : T) (P : Pool I)
theorem reachesAll (p : Plan I Bool Unit) (y : T) : jump (plant E) s p y := by
  obtain ⟨z,a,v⟩ := extendsRun (plant E) p ((s,false),false)
  exact ⟨z,a,false,⟨((s,false),false),⟨rfl,rfl⟩,v⟩,trivial⟩

theorem first (p : Plan I Bool Unit) (g : localOK (plant E) P s p) :
    ∃ i, P i ∧ E s i := by
  classical
  cases p with
  | leaf a =>
    have e (b : Bool) : a.1=b :=
      (g.2 ((s,b),false) a ⟨((s,b),false),⟨rfl,rfl⟩,.finish ..⟩).2.2.1
    have := (e true).symm.trans (e false)
    contradiction
  | ask i k =>
    refine ⟨i,g.1.1,?_⟩
    apply Classical.byContradiction
    intro bad
    have out (b : Bool) : false=signal E s b i := (if_neg bad).symm
    have t := g.1.2 false (show possible (plant E) (root (plant E) s) i false from
      ⟨((s,false),false),((s,false),false),false,⟨rfl,rfl⟩,⟨out false,rfl,rfl⟩,rfl⟩)
    generalize e : k false=q at t
    cases q with
    | ask => exact False.elim t
    | leaf a =>
      have eq (b : Bool) : a.1=b := by
        have r : Run (plant E) (k false) ((s,b),false) ((s,b),false) a := by
          rw [e];exact .finish ..
        exact (g.2 _ _ ⟨((s,b),false),⟨rfl,rfl⟩,
          .read (r:=false) (w:=(s,b)) (l:=false) ⟨out b,rfl,rfl⟩ r⟩).2.2.1
      have := (eq true).symm.trans (eq false)
      contradiction

def copy (i : I) : Plan I Bool Unit := .ask i (fun r => .leaf (r,()))

theorem row {i : I} (p : P i) (e : E s i) : localOK (plant E) P s (copy i) := by
  refine ⟨⟨p,fun _ _ => trivial⟩,?_⟩
  rintro z a ⟨⟨⟨x,b⟩,l⟩,⟨h,d⟩,t⟩
  change x=s at h
  change l=false at d
  subst x;subst l
  cases t with
  | read g k =>
    rcases g with ⟨rfl,rfl,rfl⟩
    cases k
    have m : signal E s b i=b := if_pos e
    refine ⟨fun _ h => False.elim h,rfl,m,fun u => ⟨?_,s,trivial⟩⟩
    cases u <;> simp [wanted,release,plant,m]

theorem realization :
    kernel (plant E) P s ↔ transversal E P := by
  constructor
  · intro e y
    obtain ⟨p,_,k⟩ := (preIff ..).mp ((unfoldKernel ..).mp e)
    obtain ⟨q,g,_⟩ := (preIff ..).mp ((unfoldKernel ..).mp (k y (reachesAll E s p y)))
    exact first E y P q g
  intro h
  refine ⟨fun _ => True,trivial,?_⟩
  intro x _
  obtain ⟨i,p,e⟩ := h x
  exact (preIff ..).mpr ⟨_,row E x P p e,fun _ _ => trivial⟩
end Incidence
