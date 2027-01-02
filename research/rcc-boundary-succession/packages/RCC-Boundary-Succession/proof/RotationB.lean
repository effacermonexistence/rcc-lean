import Allowance
namespace RebootDebt
open Charter
-- none is settled. The two named rulers can pass the same outstanding
-- obligation to one another, or retire it immediately. No write is required.
def give : Option Bool → Bool → Option Bool
  | none,_ => none
  | some g,a => if g=a then some (!g) else none

def D : Frame (Option Bool) Unit Bool Unit where
  env x _ a _ y := y=give x a
  duty _ _ _ _ _ := True
  debt x := x≠none

def fixed (a : Bool) : Menu (Option Bool) Unit Bool := fun _ _ j => j=a
def ticks (a : Bool) : Option Bool → Nat
  | none => 0
  | some g => if g=a then 2 else 1

theorem alone (a : Bool) (s : Option Bool) : control D (fixed a) s 2 := by
  apply sound D _ (X:=fun _ => True) (r:=ticks a)
  refine ⟨trivial,?_⟩
  intro x _
  refine ⟨fun _ => ⟨⟨a,rfl⟩,fun j _ => ⟨⟨(),_,rfl⟩,fun _ _ _ => trivial⟩⟩,?_,?_,?_⟩
  · cases x <;> simp [ticks];split <;> omega
  · cases x <;> simp [D,ticks];split <;> omega
  rintro y ⟨_,j,_,h,e⟩
  change j=a at h
  change y=give x j at e
  subst j;subst y
  refine ⟨trivial,?_⟩
  cases x with
  | none => simp [D]
  | some g => cases g <;> cases a <;> simp [D,ticks,give]

theorem alternation (F : Menu (Option Bool) Unit Bool)
    (a : includes (fixed false) F) (b : includes (fixed true) F)
    (H : Nat) (g : Bool) : over D F H (some g) := by
  induction H generalizing g with
  | zero => simp [over,D]
  | succ n ih =>
    have t : F (some g) () g := by
      cases g
      · exact a _ _ _ rfl
      exact b _ _ _ rfl
    exact ⟨by simp [D],some (!g),⟨(),g,(),t,by simp [D,give]⟩,ih _⟩

theorem noGreatest (H : Nat) (F : Menu (Option Bool) Unit Bool)
    (a : includes (fixed false) F) (b : includes (fixed true) F) :
    ¬control D F (some false) H :=
  loses D F .base (alternation F a b H false)

theorem joined (H : Nat) :
    ¬control D (mix (fixed false) (fixed true)) (some false) H :=
  noGreatest H _ (fun _ _ _ => Or.inl) (fun _ _ _ => Or.inr)

-- With visible residual time, either handoff is fine at 2. At 1 it is not.
theorem loseLast (g : Bool) :
    ¬Clock.permit D 2 (some g) 1 () g := by
  intro h
  have v := (h.2 () (some (!g)) (by simp [D,give])).2
  rw [Clock.advance,if_pos (by simp [D])] at v
  have := (Clock.greatest D 2 _ _ v).1.2 (by simp [D])
  contradiction

theorem canRelay (g : Bool) :
    Clock.permit D 2 (some g) 2 () g := by
  obtain ⟨X,e,h⟩ := (Clock.fixedIff D 2 _ _).mp (alone g (some g))
  exact Clock.dominant D 2 h e () g rfl
end RebootDebt

namespace Carry
open Mutable
variable {S W I R A J : Type} (D : Plant S W I R A J) (P : Blueprint.Pool I)
variable (F : Mutable.Menu S I R A)

def frame : Charter.Frame S Unit (Plan I R A) Unit where
  env x _ p _ y := jump D x p y
  duty x _ p _ _ := localOK D P x p
  debt _ := False

theorem agree (s x : S) :
    Charter.Seen (frame D P) (fun t _ => F t) s x ↔ Mutable.Seen D F s x := by
  constructor
  · intro h
    induction h with
    | base => exact .start
    | more _ j ih =>
      obtain ⟨_,_,_,v,e⟩ := j
      exact .next ih v e
  intro h
  induction h with
  | start => exact .base
  | next _ v e ih => exact .more ih ⟨(),_,(),v,e⟩

theorem extendsPrevious (s : S) (H : Nat) :
    Charter.control (frame D P) (fun t _ => F t) s H ↔ robust D P s F := by
  constructor
  · intro h x v
    obtain ⟨n,q⟩ := (h x ((agree ..).mpr v)).1 ()
    refine ⟨n,?_⟩
    intro p e
    obtain ⟨⟨o,y,d⟩,g⟩ := q p e
    exact g o y d
  intro h x v
  obtain ⟨n,q⟩ := h x ((agree ..).mp v)
  refine ⟨fun _ => ⟨n,?_⟩,fun e => Charter.overDebt _ _ e⟩
  intro p e
  obtain ⟨z,a,y,t,w⟩ := continues D P x p (q p e) true
  exact ⟨⟨(),y,z,a,true,t,w⟩,fun _ _ _ => q p e⟩
end Carry
