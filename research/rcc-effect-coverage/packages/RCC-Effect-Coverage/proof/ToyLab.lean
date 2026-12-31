import AuditGate
namespace ToyLab
open Anchor Ingredients Checkable
abbrev In := Sites 6
abbrev Label := Fin 6
def rig : Space In Label :=
  ⟨RecheckMap.order 6,Admission.inside,fun _ _ => Admission.insideIff ..,
    AuditGate.inputs 6,List.finRange 6,AuditGate.enumerated,listed⟩
def flip : Space In Label :=
  ⟨reverse rig.ord,fun x y => rig.le y x,fun x y => rig.reflect y x,
    rig.rows,rig.cols,rig.completeX,rig.completeE⟩

def fromCode (v : Nat) : In := fun i => v.testBit i.val
def code (s : In) := (List.finRange 6).foldl (fun v i => if s i then v+2^i.val else v) 0
def catalog (i : Label) : List (List (Fin 6)) :=
  match i.val with
  | 0 => [[0,1],[2,3]]
  | 1 => [[0,4],[1,5]]
  | 2 => [[2,4,5]]
  | 3 => [[0,3],[1,2]]
  | 4 => [[4,5]]
  | _ => []
def declared (s : In) (e : Label) :=
  (catalog e).any (fun clause => clause.all s)
def negative (s : In) (e : Label) := !declared s e
def exactSet (s : In) := required rig declared s || required flip negative s

theorem positiveModel : ProbeBasis.mono rig.ord (asProp declared) := by
  intro x y e le h
  unfold asProp declared at *
  obtain ⟨clause,k,b⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨clause,k,List.all_eq_true.mpr
    (fun i t => le i (List.all_eq_true.mp b i t))⟩

theorem eqNeg : asProp negative= complement (asProp declared) := by
  funext s i;apply propext;simp [negative,complement,asProp]

theorem minimalUpper (q : In → Prop) :
    (∀ a, ProbeBasis.mono rig.ord a →
      (∀ x, q x → ∀ e, a x e → asProp declared x e) →
      ProbeBasis.sub a (asProp declared)) ↔
      ∀ x, required rig declared x=true → q x := by
  rw [ProbeBasis.noMissing,ProbeBasis.least _ _ _ rig.rows rig.completeX]
  simp only [characterization]

theorem minimalExact (q : In → Prop) :
    (∀ a, ProbeBasis.mono rig.ord a → ProbeBasis.agrees q a (asProp declared) →
      ProbeBasis.sub a (asProp declared) ∧ ProbeBasis.sub (asProp declared) a) ↔
      ∀ x, exactSet x=true → q x := by
  rw [minimum _ _ _ rig.rows rig.completeX positiveModel]
  simp only [exactSet,Bool.or_eq_true,characterization,eqNeg,both];rfl

-- If the 'outside' alarm fires ONLY on input 1 then both
-- reduced campaigns can agree, even though every declared outlet is static.
-- This is not a counterexample to the monotone theorem.
def exception (s : In) (e : Label) :=
  declared s e || (decide (code s=1) && decide (e.val=5))
theorem atOne :
    declared (fromCode 1) 5=false ∧ exception (fromCode 1) 5=true ∧
    exception (fromCode 63) 5=false := by decide +kernel

theorem failsMono : ¬ProbeBasis.mono rig.ord (asProp exception) := by
  have a : rig.ord.le (fromCode 1) (fromCode 63) :=
    (rig.reflect ..).mp (by decide +kernel)
  intro m
  have e : exception (fromCode 63) 5=true := m _ _ _ a atOne.2.1
  rw [atOne.2.2] at e;contradiction
end ToyLab
