/- A nonuniform tree. Each child gets a separate bundle of prefixes, with
   one slot at every required leaf. A node has r+1 extensions per slot. -/
namespace RCC15.Tree
def total : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _+1, v => v 0 + total (fun i => v i.succ)

def Space {n : Nat} (v : Fin n → Nat) (u : Nat) : Prop :=
  ∃ tag : (i : Fin n) → Fin (v i) → Fin u,
    ∀ i j x y, tag i x = tag j y → i = j ∧ x.val = y.val

private theorem injectSum {n : Nat} (v : Fin n → Nat) (u : Nat)
    (p : Space v u) : total v ≤ u := by
  induction n generalizing u with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨f,h⟩ := p
    let rest := fun i : Fin n => v i.succ
    have iso (w : Nat) (g : (i : Fin n) → Fin (rest i) → Fin w)
        (hg : ∀ i j x y, g i x = g j y → i = j ∧ x.val = y.val) :
        total rest ≤ w := ih rest w ⟨g,hg⟩
    have shrink (a b : Nat) (t : Fin a → Fin b)
        (ht : ∀ x y, t x = t y → x = y)
        (g : (i : Fin n) → Fin (rest i) → Fin b)
        (hg : ∀ i j x y, g i x = g j y → i = j ∧ x.val = y.val)
        (dis : ∀ x i y, t x ≠ g i y) : a + total rest ≤ b := by
      induction a generalizing b with
      | zero => simpa using iso _ g hg
      | succ a step =>
        cases b with
        | zero => exact Fin.elim0 (t 0)
        | succ b =>
          let trim (i : Fin (b+1)) (ne : i ≠ t 0) : Fin b :=
            ⟨if i.val < (t 0).val then i.val else i.val-1, by split <;> omega⟩
          have inj (x y) (p : x ≠ t 0) (q : y ≠ t 0)
              (e : trim x p = trim y q) : x = y := by
            have a := congrArg Fin.val e
            dsimp [trim] at a
            split at a <;> split at a <;> omega
          have nh (x : Fin a) : t x.succ ≠ t 0 := by
            intro eq
            have z := congrArg Fin.val (ht _ _ eq)
            simp at z
          have ng (i y) : g i y ≠ t 0 := (dis _ _ _).symm
          have sm := step b (fun x => trim _ (nh x))
            (fun x y eq => Fin.succ_inj.mp (ht _ _ (inj _ _ (nh x) (nh y) eq)))
            (fun i y => trim _ (ng i y))
            (fun i j x y e => hg i j x y (inj _ _ (ng i x) (ng j y) e))
            (fun x i y e => dis _ _ _ (inj _ _ (nh x) (ng i y) e))
          omega
    rw [total]
    exact shrink _ _ (f 0) (fun x y e => Fin.ext (h _ _ x y e).2)
      (fun i => f i.succ)
      (fun i j x y e => ⟨Fin.succ_inj.mp (h _ _ _ _ e).1,(h _ _ _ _ e).2⟩)
      (by intro x i y eq;have e := congrArg Fin.val (h _ _ _ _ eq).1; simp at e)

private theorem intervals {n : Nat} (v : Fin n → Nat) : Space v (total v) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    let w := fun i : Fin n => v i.succ
    obtain ⟨g,h⟩ := ih w
    rw [total]
    let tag : (i : Fin (n+1)) → Fin (v i) → Fin (v 0 + total w) :=
      Fin.cases (motive:=fun i => Fin (v i) → Fin (v 0 + total w))
        (fun x => ⟨x.val,by omega⟩) (fun i y => ⟨v 0 + (g i y).val,by omega⟩)
    refine ⟨tag,?_⟩
    intro i j x y eq
    have e := congrArg Fin.val eq
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [tag] at e ⊢
    · exact e
    · omega
    · omega
    · rename_i i j
      exact h i j x y (Fin.ext e)

theorem spaceIff {n : Nat} (v : Fin n → Nat) (u : Nat) :
    Space v u ↔ total v ≤ u := by
  refine ⟨injectSum v u,?_⟩
  intro le
  obtain ⟨g,h⟩ := intervals v
  exact ⟨fun i y => Fin.castLE le (g i y),fun i j x y e =>
    h i j x y (Fin.ext (congrArg (@Fin.val u) e))⟩

theorem monotone {n : Nat} (a b : Fin n → Nat) (le : ∀ i, a i ≤ b i) :
    total a ≤ total b := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (le 0) (ih _ _ (fun i => le i.succ))

inductive Plan where
  | leaf
  | node (r n : Nat) (f : Fin n → Plan)

def need : Plan → Nat
  | .leaf => 1
  | .node r _ f => (total (fun i => need (f i)) + r) / (r+1)

def feasible : Plan → Nat → Prop
  | .leaf,u => 1 ≤ u
  | .node r n f,u => ∃ v : Fin n → Nat, Space v (u*(r+1)) ∧
    ∀ i, feasible (f i) (v i)

theorem exactCost (t : Plan) (u : Nat) : feasible t u ↔ need t ≤ u := by
  induction t generalizing u with
  | leaf => exact Iff.rfl
  | node r n f ih =>
    rw [feasible,need,Nat.div_le_iff_le_mul (by omega)]
    constructor
    · rintro ⟨v,p,h⟩
      have a := monotone (fun i => need (f i)) v (fun i => (ih i _).mp (h i))
      have b := injectSum _ _ p
      omega
    · intro cap
      exact ⟨fun i => need (f i),(spaceIff _ _).mpr (by omega),
        fun i => (ih i _).mpr (Nat.le_refl _)⟩
end RCC15.Tree

#print axioms RCC15.Tree.spaceIff
#print axioms RCC15.Tree.monotone
#print axioms RCC15.Tree.exactCost
