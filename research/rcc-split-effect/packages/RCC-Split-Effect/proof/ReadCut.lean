import Envelope

/- After d uncertain samples each slot either yields a bit or a
   recognizable erasure. True = old work contributes one eventual unit.
   a bounds false negatives, b false positives, e public erasures. -/
namespace ReadCut
abbrev Word := List (Option Bool)
structure Budget where
  drain : Nat
  lag : Nat
  a : Nat
  b : Nat
  e : Nat
  deriving Repr
def start (c : Budget) := c.drain+c.lag
def cost (c : Budget) := start c+c.a+c.b+c.e+1
def fits (a b e : Nat) (v : Bool) (w : Word) :=
  w.count none ≤ e ∧
    (v=true → w.count (some false) ≤ a) ∧
    (v=false → w.count (some true) ≤ b)
def sees (c : Budget) (n : Nat) (v : Bool) (w : Word) :=
  w.length=n ∧ fits c.a c.b c.e v (w.drop (start c))
def redo (c : Budget) (w : Word) : Bool :=
  decide ((w.drop (start c)).count (some true) ≤ c.b)

theorem partition (w : Word) :
    w.length = w.count (some true)+w.count (some false)+w.count none := by
  induction w with
  | nil => rfl
  | cons x xs h =>
    cases x with
    | none => simp [List.count_cons];omega
    | some b => cases b <;> simp [List.count_cons] <;> omega

theorem collisionBound (c : Budget) (n : Nat) (w : Word)
    (p : sees c n true w) (q : sees c n false w) : n < cost c := by
  have a := p.2.2.1 rfl
  have b := q.2.2.2 rfl
  have e := p.2.1
  have h := partition (w.drop (start c))
  rw [List.length_drop,p.1] at h
  unfold cost;omega

theorem decode (c : Budget) (n : Nat) (high : cost c ≤ n) (v : Bool)
    (w : Word) (ok : sees c n v w) : redo c w = !v := by
  cases v
  · exact decide_eq_true (ok.2.2.2 rfl)
  apply decide_eq_false
  intro small
  exact Nat.not_le_of_gt (collisionBound c n w ok
    ⟨ok.1,ok.2.1,by simp,fun _ => small⟩) high

def clash (c : Budget) (n : Nat) : Word :=
  let y := min (n-start c) c.b
  let z := min (n-start c-y) c.a
  List.replicate (min n (start c)) (some false) ++
    (List.replicate y (some true) ++ List.replicate z (some false) ++
      List.replicate (n-start c-y-z) none)

theorem lengthClash (c : Budget) (n : Nat) : (clash c n).length=n := by
  simp only [clash,List.length_append,List.length_replicate];omega

theorem common (c : Budget) (n : Nat) (low : n<cost c) (v : Bool) :
    sees c n v (clash c n) := by
  refine ⟨lengthClash c n,?_⟩
  by_cases h : start c≤n
  · have eq : start c = (List.replicate (start c) (some false)).length :=
      (List.length_replicate).symm
    unfold clash
    dsimp only
    rw [Nat.min_eq_right h]
    rw [show ∀ t : Word, (List.replicate (start c) (some false) ++ t).drop (start c)=t from
          fun t => by conv => lhs;arg 1;rw [eq]
                      rw [List.drop_left]]
    unfold cost at low
    simp [fits,List.count_replicate]
    all_goals omega
  rw [List.drop_eq_nil_of_le (by rw [lengthClash];omega)]
  simp [fits]

theorem exactDelay (c : Budget) (n : Nat) :
    (∃ f, Repair.exactOnce (sees c n) Bool.toNat f) ↔ cost c≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro low
    have bad := ((Repair.criterion ..).mp h).2 true false _
      (common c n low true) (common c n low false)
    exact Nat.noConfusion bad
  intro high
  refine ⟨redo c,?_⟩
  intro x w e
  rw [decode c n high x w e]
  cases x <;> rfl

theorem shortExample : cost ⟨2,1,1,1,1⟩=7 ∧
    sees ⟨2,1,1,1,1⟩ 6 true (clash ⟨2,1,1,1,1⟩ 6) ∧
    sees ⟨2,1,1,1,1⟩ 6 false (clash ⟨2,1,1,1,1⟩ 6) := by
  exact ⟨rfl,common _ _ (by decide) _, common _ _ (by decide) _⟩
end ReadCut
