import RecheckMap
namespace Outside
open ProbeBasis

variable {X E : Type}
-- Once monotonicity is dropped there is no general permission to skip
-- even one negative input. The alternative differs at a single cell.
theorem unrestricted (d : Map X E) (q : X → Prop) :
    (∀ a, agrees q a d → sub a d) ↔ ∀ x e, ¬d x e → q x := by
  constructor
  · intro all x e no
    apply Classical.byContradiction;intro skip
    let a : Map X E := fun y b => d y b ∨ (y=x ∧ b=e)
    have g : agrees q a d := by
      intro y yes b;refine ⟨?_,fun t => .inl t⟩
      rintro (v|⟨rfl,_⟩)
      · exact v
      contradiction
    exact no (all a g x e (.inr ⟨rfl,rfl⟩))
  intro h a g x e hit
  apply Classical.byContradiction;intro b
  exact b ((g _ (h _ _ b) _).mp hit)

-- An interface may erase which tool emitted the same visible label.
def forgot (a : Bool → Bool → Prop) (e : Bool) := ∃ i, a i e
def single (i e : Bool) := i=false ∧ e=true
def dual (_ e : Bool) := e=true
theorem collision : (∀ b, forgot single b ↔ forgot dual b) ∧
    ¬ sub dual single := by
  constructor
  · intro b
    exact ⟨fun ⟨_,_,k⟩ => ⟨false,k⟩, fun ⟨_,k⟩ => ⟨false,rfl,k⟩⟩
  intro p;have e := (p true true rfl).1;contradiction

-- Arbitrarily late undeclared activity evades any fixed trace window.
theorem late (n : Nat) :
    ∃ a : Map Nat Unit, mono ⟨Nat.le,Nat.le_refl,@Nat.le_trans,@Nat.le_antisymm⟩ a ∧
      agrees (fun t => t<n) a (fun _ _ => False) ∧
      ¬ sub a (fun _ _ => False) := by
  refine ⟨fun t _ => n≤t,?_,?_,fun h => h n () (Nat.le_refl _)⟩
  · exact fun _ _ _ b z => Nat.le_trans z b
  intro t h _;exact ⟨fun c => Nat.not_le_of_lt h c,False.elim⟩

-- Even testing every INPUT is insufficient when an unobserved choice
-- selects a different outcome on the same input.
theorem unseenChoice :
    ∃ run : Unit → Bool → Bool,
      (∀ x, run x false=false) ∧ (∃ x c, run x c=true) :=
  ⟨fun _ c => c,fun _ => rfl,⟨(),true,rfl⟩⟩

-- Without an independent signal the two inventories have identical
-- observations. This applies to any additional decision layer using
-- only the same evidence, even if the evidence is copied arbitrarily.
theorem noCertificate {W O : Type} (view : W → O) (complete : W → Prop)
    (good bad : W) (same : view good=view bad) (fails : ¬complete bad) :
    ¬∃ cert : O → Prop, cert (view good) ∧ (∀ w, cert (view w) → complete w) := by
  rintro ⟨r,ok,g⟩
  exact fails (g bad (same ▸ ok))

-- If a whole effect family can be absent from the alphabet, encode
-- out-of-vocabulary as 'other'. An absent sensor is NOT a zero report.
def visible (a : Map X (Option E)) (x : X) (e : E) := a x (some e)
theorem unlisted (x : X) :
    ∃ a b : Map X (Option E), visible a=visible b ∧ ¬sub a b :=
  ⟨fun _ t => t=none,fun _ _ => False,by
    funext u v;apply propext;simp [visible],fun h => h x none rfl⟩

-- A higher-power test can suppress the very incident a smaller input produces.
def natural : Order Nat := ⟨Nat.le,Nat.le_refl,@Nat.le_trans,@Nat.le_antisymm⟩
def blip (x : Nat) (_ : Unit) := x=0
theorem nonmonotone :
    (∀ t : Nat, 1≤t → ¬blip t ()) ∧ blip 0 () ∧ ¬mono natural blip := by
  refine ⟨?_,rfl,?_⟩
  · intro t a;unfold blip;omega
  intro m;have h : (1:Nat)=0 := m 0 1 () (Nat.zero_le _) rfl;contradiction
end Outside
