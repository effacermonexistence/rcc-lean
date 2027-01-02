import Measured
namespace Hidden
open Charter

-- I is the visible input (which may include a proposed action);
-- Z is what the observer sees after acting. Neither need identify S or O.
structure System (S I A O Z : Type) where
  frame : Frame S I A O
  tell : S → I → A → O → S → Z

abbrev Cell (S : Type) := S × Nat → Prop
abbrev Hist (I A Z : Type) := List (I × A × Z)
abbrev Policy (I A Z : Type) := Hist I A Z → I → A → Prop
abbrev Region (S : Type) := Cell S → Prop

variable {S I A O Z : Type} (D : System S I A O Z) (H : Nat)
variable (U : S → Prop)

def root (H : Nat) (U : S → Prop) : Cell S := fun x => U x.1 ∧ x.2=H

def edge (x : S × Nat) (i : I) (a : A) (o : O) (y : S × Nat) :=
  D.frame.env x.1 i a o y.1 ∧ y.2=Clock.advance D.frame H x.1 x.2 y.1

def post (B : Cell S) (i : I) (a : A) (z : Z) : Cell S :=
  fun y => ∃ x o, B x ∧ edge D H x i a o y ∧ D.tell x.1 i a o y.1=z

def belief : Hist I A Z → Cell S
  | [] => root H U
  | (i,a,z)::h => post D H (belief h) i a z

-- A concrete history follows ONE actual sequence of hidden states.
-- Newest entry is at the front. Neither residual credit nor truth is leaked.
inductive Path (P : Policy I A Z) : Hist I A Z → S × Nat → Prop where
  | start {x} : root H U x → Path P [] x
  | more {h x i a o y} : Path P h x → P h i a → edge D H x i a o y →
      Path P ((i,a,D.tell x.1 i a o y.1)::h) y

def accepted (P : Policy I A Z) : Hist I A Z → Prop
  | [] => True
  | (i,a,_)::h => accepted P h ∧ P h i a

theorem image (P : Policy I A Z) (h : Hist I A Z) (x : S × Nat) :
    Path D H U P h x ↔ accepted P h ∧ belief D H U h x := by
  induction h generalizing x with
  | nil =>
    constructor
    · intro b;cases b with | start k => exact ⟨trivial,k⟩
    exact fun b => .start b.2
  | cons e h ih =>
    obtain ⟨i,a,z⟩ := e
    constructor
    · intro b
      cases b with
      | more v k l =>
        obtain ⟨r,u⟩ := (ih _).mp v
        exact ⟨⟨r,k⟩,_,_,u,l,rfl⟩
    rintro ⟨⟨v,k⟩,y,o,b,l,e⟩
    subst z
    exact .more ((ih _).mpr ⟨v,b⟩) k l

def localAction (x : S × Nat) (i : I) (a : A) :=
  (∃ o y, edge D H x i a o y) ∧
  ∀ o y, edge D H x i a o y → D.frame.duty x.1 i a o y.1

-- Operational objective: every possible concrete prefix, every offered
-- choice and outcome, including veto, timeout and installation transients.
def safe (P : Policy I A Z) :=
  ∀ h x, Path D H U P h x → Clock.legal D.frame H x.1 x.2 ∧
    ∀ i, (∃ a, P h i a) ∧ ∀ a, P h i a → localAction D H x i a

def inhabitedCell (B : Cell S) := ∃ x, B x

def feasible (X : Region S) (B : Cell S) (i : I) (a : A) :=
  (∀ x, B x → localAction D H x i a) ∧
    ∀ z, inhabitedCell (post D H B i a z) → X (post D H B i a z)

def good (X : Region S) (B : Cell S) :=
  inhabitedCell B ∧ (∀ x, B x → Clock.legal D.frame H x.1 x.2) ∧
    ∀ i, ∃ a, feasible D H X B i a

def closed (X : Region S) := ∀ B, X B → good D H X B
def win (B : Cell S) := ∃ X, X B ∧ closed D H X
def allow (B : Cell S) (i : I) (a : A) := feasible D H (win D H) B i a

theorem widen {X Y : Region S} (k : ∀ B, X B → Y B) {B i a}
    (v : feasible D H X B i a) : feasible D H Y B i a :=
  ⟨v.1,fun z h => k _ (v.2 z h)⟩

theorem fixed (B : Cell S) : win D H B ↔ good D H (win D H) B := by
  have mono {X Y : Region S} (k : ∀ b, X b → Y b) {b} (v : good D H X b) :
      good D H Y b := by
    refine ⟨v.1,v.2.1,?_⟩
    intro i
    obtain ⟨a,e⟩ := v.2.2 i
    exact ⟨a,widen D H k e⟩
  have one (b) (p : win D H b) : good D H (win D H) b := by
    obtain ⟨X,r,q⟩ := p
    exact mono (fun t h => ⟨X,h,q⟩) (q b r)
  exact ⟨one _,fun h => ⟨good D H (win D H),h,fun _ => mono one⟩⟩
end Hidden
