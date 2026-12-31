import GrantTime
namespace EvidenceScope
open Anchor Frontier Handoff

-- The usable checker has 10 abstract sites, not a claim that a deployment
-- has only ten physical components. Sites 3..9 are seven protected roles.
def vec (a : Nat) : Sites 10 := fun i => a.testBit i.val
def matrix (a : Nat) : Edges 10 := fun i j => a.testBit (10*i.val+j.val)
structure Map where
  sources : Nat
  fixed : Nat
  unknown : Nat
  excluded : Nat
  migration : Nat
  nextSide : Nat
  deriving Repr, DecidableEq

def survey (m : Map) : Survey 10 :=
  ⟨⟨vec m.sources,vec 1016,matrix m.fixed⟩,matrix m.unknown⟩
def worst (m : Map) := upper (survey m) (matrix m.excluded)
def checkMap (m : Map) (oldSide : Nat) : Bool :=
  viable (worst m) &&
  clearance (worst m) (vec oldSide) (vec m.nextSide) (matrix m.migration) &&
  clearance (worst m) (vec m.nextSide) (vec m.nextSide) (worst m).fixed

def Structural (m : Map) (oldSide : Nat) :=
  coversAll (survey m) (matrix m.excluded) ∧
  clean (worst m) (vec m.nextSide) ∧
  crossing (vec oldSide) (vec m.nextSide) (matrix m.migration) ∧
  crossing (vec m.nextSide) (vec m.nextSide) (worst m).fixed

theorem topology (m : Map) (oldSide : Nat) :
    checkMap m oldSide=true ↔ Structural m oldSide := by
  simp only [checkMap,Bool.and_eq_true,clearanceIff,Structural,robust]
  constructor
  · rintro ⟨⟨v,a,b⟩,_,d⟩;exact ⟨v,a,b,d⟩
  rintro ⟨v,a,b,d⟩;exact ⟨⟨v,a,b⟩,a,d⟩

theorem applies {m : Map} {old : Nat} (ok : checkMap m old=true)
    (real : Edges 10) (base : sub (survey m).declared.fixed real)
    (env : ∀ i j, real i j=true → (survey m).declared.fixed i j=true ∨
     (survey m).unknown i j=true)
    (truth : trueAbsence real (matrix m.excluded)) :
    Protected.StaticProof {(survey m).declared with fixed:=real} :=
  implementation _ _ _ base env truth ((topology m old).mp ok).1

-- A bench witness: three separately identified groups sampled in every
-- frame, one frame minimum pulse assumption. At most one arbitrary
-- identity of each polarity over the whole window in the detection game.
def one (b : Window.Bits) := ∃ k, k<3 ∧ b=(fun i => decide (i=k))
def scope (n : Nat) : WitnessWindow.Scope := ⟨3,n,1,fun _ _ => true,one,one⟩
def seen (readings : Nat → Nat) : Window.Feed := fun t i => (readings t).testBit i

theorem coverage (n : Nat) : WitnessWindow.Coverage (scope n) := by
  rintro a b f last ⟨j,hj,rfl⟩ ⟨k,hk,rfl⟩
  have r : ∃ i, i<3 ∧ i≠j ∧ i≠k := by
    by_cases u : 0≠j ∧ 0≠k
    · exact ⟨0,by decide,u⟩
    by_cases v : 1≠j ∧ 1≠k
    · exact ⟨1,by decide,v⟩
    exact ⟨2,by decide,by omega,by omega⟩
  obtain ⟨i,b,p,q⟩ := r
  exact ⟨a,i,⟨last,b,rfl⟩,Nat.le_refl _,Nat.lt_succ_self _,decide_eq_false p,decide_eq_false q⟩

def quiet (n : Nat) (readings : Nat → Nat) :=
  (List.range n).all (fun t => decide (readings t=0))

theorem quietReceipt {n : Nat} {r : Nat → Nat} (h : quiet n r=true) :
    WitnessWindow.Empty (scope n) (seen r) := by
  refine ⟨fun i => decide (i=0),⟨0,by decide,rfl⟩,?_⟩
  intro t i k w
  have v : r t=0 := of_decide_eq_true (List.all_eq_true.mp h t (List.mem_range.mpr k.1))
  simp [seen,v] at w

def independent (a b c : Nat) : Bool :=
  decide (a≠b ∧ b≠c ∧ a≠c)
theorem ids (a b c : Nat) (h : independent a b c=true) :
    a≠b ∧ b≠c ∧ a≠c := of_decide_eq_true h
end EvidenceScope
