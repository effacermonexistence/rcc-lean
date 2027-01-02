import LivePort
namespace Mutable
open Blueprint
variable {S W I R A J : Type}
variable (D : Plant S W I R A J) (P : Pool I)

-- Constraints tested directly on observable trees and concrete executions.
def localOK (s : S) (p : Plan I R A) :=
  fits (game D (fun _ => True) P) p (root D s) (D.budget s) P ∧
  ∀ z a, reaches D (root D s) p z a →
    sub (D.needs a) P ∧ z.2=false ∧ a.1=D.truth z.1 ∧
    ∀ u, (release D z.1 a u ↔ wanted D z.1 u) ∧ ∃ y, D.after z.1 a u y

def jump (s : S) (p : Plan I R A) (y : S) :=
  ∃ z a u, reaches D (root D s) p z a ∧ D.after z.1 a u y

def stepOK (X : S → Prop) (s : S) (p : Plan I R A) :=
  localOK D P s p ∧ ∀ y, jump D s p y → X y

def pre (X : S → Prop) (s : S) :=
  realizes (game D X P) (root D s) (D.budget s) P

theorem sameFit (X : S → Prop) (m : Nat) (Q : Pool I) (p : Plan I R A) (B : Bel W) :
    fits (game D X P) p B m Q ↔ fits (game D (fun _ => True) P) p B m Q := by
  induction p generalizing m Q B with
  | leaf => exact Iff.rfl
  | ask i k ih =>
    cases m with
    | zero => exact Iff.rfl
    | succ m =>
      rw [fits,fits]
      exact and_congr_right fun _ => forall_congr' fun r =>
        forall_congr' fun _ => ih r _ _ _

theorem stepIff (X : S → Prop) (s : S) (p : Plan I R A) :
    stepOK D P X s p ↔
    fits (game D X P) p (root D s) (D.budget s) P ∧
    ∀ L a, Lands (game D X P) p (root D s) L a →
      sub (D.needs a) P ∧ terminal D X L a := by
  obtain ⟨w,h⟩ := D.begins s
  have start : ∃ z, root D s z := ⟨(w,false),h,rfl⟩
  constructor
  · rintro ⟨⟨f,g⟩,q⟩
    refine ⟨(sameFit ..).mpr f,?_⟩
    intro L a e
    obtain ⟨z,l⟩ := populated D X P e start
    refine ⟨(g z a ((landIff D X P ..).mpr ⟨_,e,l⟩)).1,?_⟩
    intro t k
    have r := (landIff D X P ..).mpr ⟨_,e,k⟩
    obtain ⟨_,v,c,d⟩ := g t a r
    exact ⟨v,c,fun u => ⟨(cutIff ..).mpr (d u).1,(d u).2,
      fun y b => q y ⟨_,_,u,r,b⟩⟩⟩
  rintro ⟨f,g⟩
  refine ⟨⟨(sameFit ..).mp f,?_⟩,?_⟩
  · intro z a r
    obtain ⟨L,e,h'⟩ := (landIff D X P ..).mp r
    obtain ⟨v,c,d⟩ := (g _ _ e).2 z h'
    exact ⟨(g _ _ e).1,v,c,fun u => ⟨(cutIff ..).mp (d u).1,(d u).2.1⟩⟩
  rintro y ⟨z,a,u,r,t⟩
  obtain ⟨L,e,k⟩ := (landIff D X P ..).mp r
  exact (((g _ _ e).2 z k).2.2 u).2.2 y t

theorem preIff (X : S → Prop) (s : S) :
    pre D P X s ↔ ∃ p, stepOK D P X s p :=
  exists_congr fun p => (stepIff D P X s p).symm

theorem continues (s : S) (p : Plan I R A) (g : localOK D P s p) (u : Bool) :
    ∃ z a y, reaches D (root D s) p z a ∧ D.after z.1 a u y := by
  obtain ⟨w,h⟩ := D.begins s
  obtain ⟨z,a,k⟩ := extendsRun D p (w,false)
  have t : reaches D (root D s) p z a := ⟨_,⟨h,rfl⟩,k⟩
  obtain ⟨y,e⟩ := ((g.2 _ _ t).2.2.2 u).2
  exact ⟨_,_,_,t,e⟩

-- An installed implementation is evaluated as it runs; not replaced by
-- a more favorable decoder. No history can be omitted after a veto.
inductive Reach (q : S → Plan I R A) (s : S) : S → Prop where
  | start : Reach q s s
  | next {x y} : Reach q s x → jump D x (q x) y → Reach q s y

def works (s : S) (q : S → Plan I R A) :=
  ∀ x, Reach D q s x → localOK D P x (q x)

def kernel (s : S) :=
  ∃ X : S → Prop, X s ∧ ∀ x, X x → pre D P X x

theorem structureIff (s : S) :
    (∃ q, works D P s q) ↔ kernel D P s := by
  classical
  constructor
  · rintro ⟨q,t⟩
    exact ⟨Reach D q s,.start,fun x e =>
      (preIff ..).mpr ⟨q x,t _ e,fun _ h => .next e h⟩⟩
  rintro ⟨X,b,k⟩
  obtain ⟨p,_⟩ := (preIff ..).mp (k s b)
  have sel (x) : ∃ r, X x → stepOK D P X x r := by
    by_cases e : X x
    · obtain ⟨r,f⟩ := (preIff ..).mp (k x e)
      exact ⟨r,fun _ => f⟩
    exact ⟨p,fun v => False.elim (e v)⟩
  let q := fun x => Classical.choose (sel x)
  have g (x) : X x → stepOK D P X x (q x) := Classical.choose_spec (sel x)
  refine ⟨q,?_⟩
  intro x h
  have v : X x := by
    induction h with
    | start => exact b
    | next _ j ih => exact (g _ ih).2 _ j
  exact (g _ v).1

theorem enlarge {X Y : S → Prop} (e : ∀ x, X x → Y x) {s} (h : pre D P X s) :
    pre D P Y s := by
  obtain ⟨p,c,k⟩ := (preIff ..).mp h
  exact (preIff ..).mpr ⟨p,c,fun y v => e y (k _ v)⟩

theorem unfoldKernel (s : S) :
    kernel D P s ↔ pre D P (kernel D P) s := by
  have w (x) (a : kernel D P x) : pre D P (kernel D P) x := by
    obtain ⟨X,h,k⟩ := a
    exact enlarge D P (fun _ e => ⟨X,e,k⟩) (k x h)
  exact ⟨w s,fun a => ⟨pre D P (kernel D P),a,fun _ => enlarge D P w⟩⟩
end Mutable
