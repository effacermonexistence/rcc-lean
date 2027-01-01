import Distances
namespace Inverse
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I}

theorem cleanFirst (h : Nat) (v : h<count s (fullAt C)) : can C s 0 h (h+1) := by
  apply meet C (fullAt C) s h v
  intro i _ f r x y a b
  apply Classical.byContradiction
  intro k
  have e := triangle (C.read i x) (C.read i y) r
  have d : miss (C.read i x) (C.read i y)=1 := if_neg (f x y k)
  unfold bump at a b
  omega

theorem allClean (ne : nontrivial C) (v : thin C s 0) (h m : Nat) :
    can C s 0 h m ↔ enough C s 0 h ∧
      ((h+1≤m ∧ h<count s (fullAt C)) ∨ h+2≤m) := by
  constructor
  · intro w
    refine ⟨necessity C w,?_⟩
    have lo : 0+h<m := by
      obtain ⟨x,y,e⟩ := ne
      have := (noConfusion C w x y e (Nat.zero_le _) (Nat.zero_le _)).2;omega
    by_cases a : 2*0+h+1=m
    · left
      exact ⟨by omega,fullNecessary C ne (by rwa [a])⟩
    exact .inr (by omega)
  rintro ⟨d,⟨a,k⟩|e⟩
  · exact mono C s 0 h _ _ (cleanFirst C h k) a
  exact (budgetIff C v (by omega)).mpr d

-- Compile exact thresholds to a constrained installation problem.
-- The predicate may encode wiring, placement, cost or exclusions;
-- it is applied before the first reply.
theorem inverseOne (ne : nontrivial C) (h m : Nat)
    (allowed : List I → Prop) (cert : ∀ u, allowed u → thin C u 0) :
    (∃ u, allowed u ∧ can C u 1 h m) ↔
      ∃ u, allowed u ∧ enough C u 1 h ∧
        ((h+3≤m ∧ opening C u h) ∨ (h+4≤m ∧ escape C u h) ∨ h+5≤m) := by
  constructor
  · rintro ⟨u,f,k⟩
    exact ⟨u,f,(allOne C ne (cert u f) h m).mp k⟩
  rintro ⟨u,f,k⟩
  exact ⟨u,f,(allOne C ne (cert u f) h m).mpr k⟩
end Inverse

namespace Examples
open ReadGame Inverse Panel
-- Three classes of questions, each returning the equality partition
-- of one pair of worlds and its singleton complement.
inductive W where
  | x | y | z
  deriving DecidableEq
open W
def table : System W W Bool where
  value a := decide (a=x)
  read i a := decide (i=a)
def hard : List W := [x,y,y,z,z]
def easy : List W := [x,x,y,y,z,z]

theorem mixed (s : List W) : sparse table s 0 := by
  apply (Triangular.sameCondition ..).mpr
  intro a b c u e f i _ g r
  have all : ∀ a b c i : W, a≠b → c≠a → c≠b →
      table.read i a=table.read i b → table.read i a≠table.read i c := by
    intro a b c i
    cases a <;> cases b <;> cases c <;> cases i <;> decide
  exact all a b c i (fun q => u (congrArg table.value q)) e f g r

theorem weaker : sparse table hard 0 ∧ ¬thin table hard 0 := by
  refine ⟨mixed _,?_⟩
  intro v
  have p := unpack table v y z rfl (by decide) x (by decide)
  exact p rfl

theorem passDistance (s : List W) (v : s=hard ∨ s=easy) : enough table s 1 0 := by
  intro a b e
  rcases v with rfl|rfl <;> cases a <;> cases b <;>
    first | exact False.elim (e rfl) | decide

theorem hardFive : can table hard 1 0 5 ∧ ¬can table hard 1 0 4 := by
  apply (Triangular.endpoint table (mixed hard) (by decide : 0<1)
    (passDistance hard (.inl rfl))).mpr
  intro w
  have a := w x y z (by decide : table.value x≠table.value y)
    (by decide : table.value x≠table.value z) (by decide)
  exact (by decide +kernel : ¬(0<weight (Triangular.rainbow table x y z) hard ∨
     1+0<weight (outsideBoth table x y z) hard)) a

theorem easyFour : can table easy 1 0 4 := by
  apply (Triangular.exactCost table (mixed easy) (by decide : 0<1) 0).mpr
  refine ⟨passDistance easy (.inr rfl),?_⟩
  intro a b c p q r
  cases a <;> cases b <;> cases c <;>
    first | exact False.elim (p rfl) | exact False.elim (q rfl) | contradiction | decide +kernel
end Examples
