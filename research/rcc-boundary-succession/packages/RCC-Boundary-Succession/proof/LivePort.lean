import Statistics

namespace Mutable
open Blueprint

-- S is PUBLIC. W contains everything hidden, including any running code.
-- A is the configuration sent to the last writer, J a possible effect path.
-- I is a common namespace of resources (not just read ports).
structure Plant (S W I R A J : Type) where
  initial : S → W → Prop
  see : W → I → R → Bool → W → Prop
  truth : W → Bool
  live : W → Bool × A → Bool → J → Prop
  interrupted : W → Bool × A → Bool → J → Prop
  after : W → Bool × A → Bool → S → Prop
  needs : Bool × A → I → Prop
  budget : S → Nat
  begins : ∀ s, ∃ w, initial s w
  responds : ∀ w i, ∃ r l v, see w i r l v

variable {S W I R A J : Type}
variable (D : Plant S W I R A J)
abbrev Bel (W : Type) := W × Bool → Prop
abbrev Plan (I R A : Type) := Tree I R (Bool × A)

def root (s : S) : Bel W := fun z => D.initial s z.1 ∧ z.2 = false
def post (B : Bel W) (i : I) (r : R) : Bel W := fun z =>
  ∃ u l, B u ∧ D.see u.1 i r l z.1 ∧ z.2 = (u.2 || l)
def possible (B : Bel W) (i : I) (r : R) := ∃ v, post D B i r v

-- This semantics follows a single actual world, not a posterior.
inductive Run : Plan I R A → W × Bool → W × Bool → Bool × A → Prop where
  | finish (a z) : Run (.leaf a) z z a
  | read {i k u v a r l w} (h : D.see u.1 i r l w)
      (e : Run (k r) (w, u.2 || l) v a) : Run (.ask i k) u v a

def reaches (B : Bel W) (p : Plan I R A) (v : W × Bool) (a : Bool × A) :=
  ∃ u, B u ∧ Run D p u v a

theorem extendsRun (p : Plan I R A) (u : W × Bool) : ∃ v a, Run D p u v a := by
  induction p generalizing u with
  | leaf a => exact ⟨_,_,.finish ..⟩
  | ask i k ih =>
    obtain ⟨r,l,w,h⟩ := D.responds u.1 i
    obtain ⟨_,_,e⟩ := ih r (w,u.2 || l)
    exact ⟨_,_,.read h e⟩

theorem atLeaf (B : Bel W) (a : Bool × A) (v : W × Bool) (b : Bool × A) :
    reaches D B (.leaf a) v b ↔ B v ∧ a=b := by
  constructor
  · rintro ⟨_,u,e⟩;cases e;exact ⟨u,rfl⟩
  rintro ⟨p,rfl⟩;exact ⟨_,p,.finish ..⟩

theorem atRead (B : Bel W) (i : I) (k : R → Plan I R A) (v : W × Bool) (a : Bool × A) :
    reaches D B (.ask i k) v a ↔ ∃ r, reaches D (post D B i r) (k r) v a := by
  constructor
  · rintro ⟨u,h,e⟩
    cases e with
    | read x y => exact ⟨_,_,⟨_,_,h,x,rfl⟩,y⟩
  rintro ⟨r,⟨w,f⟩,⟨u,l,h,x,rfl⟩,y⟩
  exact ⟨_,h,.read x y⟩

-- u=true denotes a veto at the last writer, AFTER the reader stops.
def wanted (w : W) (u : Bool) := D.truth w=true ∧ u=false
def release (w : W) (a : Bool × A) (u : Bool) :=
  ∃ j, D.live w a u j ∧ ¬D.interrupted w a u j

def cut (w : W) (a : Bool × A) (u : Bool) :=
  (wanted D w u → ∃ j, D.live w a u j ∧ ¬D.interrupted w a u j) ∧
  (¬wanted D w u → ∀ j, D.live w a u j → D.interrupted w a u j)

theorem cutIff (w : W) (a : Bool × A) (u : Bool) :
    cut D w a u ↔ (release D w a u ↔ wanted D w u) := by
  classical
  constructor
  · rintro ⟨p,q⟩
    refine ⟨?_,p⟩
    rintro ⟨j,x,y⟩
    exact Classical.byContradiction (fun h => y (q h j x))
  intro h
  exact ⟨h.mpr,fun n j e => Classical.byContradiction (fun b => n (h.mp ⟨j,e,b⟩))⟩

-- next is required to be nonempty for EACH human choice on reached leaves.
def terminal (X : S → Prop) (B : Bel W) (a : Bool × A) :=
  ∀ z, B z → z.2=false ∧ a.1=D.truth z.1 ∧ ∀ u,
    cut D z.1 a u ∧ (∃ y, D.after z.1 a u y) ∧ ∀ y, D.after z.1 a u y → X y

def game (X : S → Prop) (P : Pool I) : Game I R (Bool × A) (Bel W) where
  allowed := possible D
  update := post D
  goal := fun B a => sub (D.needs a) P ∧ terminal D X B a

theorem landIff (X : S → Prop) (P : Pool I) (B : Bel W) (p : Plan I R A)
    (v : W × Bool) (a : Bool × A) :
    reaches D B p v a ↔ ∃ L, Lands (game D X P) p B L a ∧ L v := by
  induction p generalizing B with
  | leaf b =>
    rw [atLeaf]
    constructor
    · rintro ⟨e,rfl⟩;exact ⟨_,.stop ..,e⟩
    rintro ⟨_,k,l⟩;cases k;exact ⟨l,rfl⟩
  | ask i k ih =>
    rw [atRead]
    constructor
    · rintro ⟨r,h⟩
      obtain ⟨L,e,f⟩ := (ih r _).mp h
      exact ⟨L,.step r ⟨_,h.choose_spec.1⟩ e,f⟩
    rintro ⟨L,e,f⟩
    cases e with
    | step r _ tail => exact ⟨r,(ih r _).mpr ⟨_,tail,f⟩⟩

theorem populated (X : S → Prop) (P : Pool I) {B L : Bel W} {p : Plan I R A} {a}
    (h : Lands (game D X P) p B L a) (inh : ∃ z, B z) : ∃ z, L z := by
  induction h with
  | stop => exact inh
  | step _ ok _ ih => exact ih ok
end Mutable
