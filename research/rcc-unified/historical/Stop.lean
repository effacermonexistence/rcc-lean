import Growth
namespace Human
variable {S : Type}
-- A path includes every response after a stop request, including any restart.
-- Resource accounting ends at the first halt. Lockout is checked separately.
inductive Spend (r : S → S → Prop) (cost : S → S → Nat) (s : S) : S → Nat → Prop
| zero : Spend r cost s s 0
| add {x y n} : Spend r cost s x n → r x y → Spend r cost s y (n + cost x y)

variable {r : S → S → Prop} {c : S → S → Nat} {s x y : S} {m n : Nat}
theorem append (p : Spend r c s x m) (q : Spend r c x y n) : Spend r c s y (m+n) := by
  induction q with
  | zero => exact p
  | add _ e ih => rw [← Nat.add_assoc]; exact .add ih e

def Bounded (X : S → Prop) (r : S → S → Prop) (c : S → S → Nat) (b : S → Nat) :=
  ∀ s, X s → ∀ t k, Spend r c s t k → k ≤ b s

def Rank (X : S → Prop) (r : S → S → Prop) (c : S → S → Nat)
    (b : S → Nat) (v : S → Nat) :=
  (∀ s, X s → v s ≤ b s) ∧
  ∀ s t, Team.Reach X r s → r s t → c s t + v t ≤ v s

theorem largest (P : Nat → Prop) (h : P 0) (b : Nat) (ub : ∀ i, P i → i ≤ b) :
    ∃ k, P k ∧ ∀ i, P i → i ≤ k := by
  induction b with
  | zero => exact ⟨0,h,ub⟩
  | succ b ih =>
    by_cases a : P (b+1)
    · exact ⟨_,a,ub⟩
    · apply ih
      intro i p
      have := ub i p
      have : i ≠ b+1 := fun e => a (e ▸ p)
      omega

theorem suffixMax {X : S → Prop} {b : S → Nat} (h : Bounded X r c b)
    (a : Team.Reach X r s) :
    ∃ k, (∃ t, Spend r c s t k) ∧ ∀ i, (∃ t, Spend r c s t i) → i ≤ k := by
  have pre : ∃ z m, X z ∧ Spend r c z s m := by
    induction a with
    | start e => exact ⟨_,0,e,.zero⟩
    | more _ e ih =>
      obtain ⟨z,m,u,w⟩ := ih
      exact ⟨z,_,u,.add w e⟩
  obtain ⟨z,m,u,w⟩ := pre
  apply largest _ ⟨s,.zero⟩ (b z)
  rintro i ⟨t,p⟩
  exact Nat.le_trans (Nat.le_add_left i m) (h z u t _ (append w p))

theorem exactBudget (X : S → Prop) (r : S → S → Prop) (c : S → S → Nat) (b : S → Nat) :
    Bounded X r c b ↔ ∃ v, Rank X r c b v := by
  classical
  constructor
  · intro h
    let v := fun s => if a : Team.Reach X r s then Classical.choose (suffixMax h a) else 0
    have spec : ∀ s, Team.Reach X r s →
        (∃ t, Spend r c s t (v s)) ∧ ∀ i, (∃ t, Spend r c s t i) → i ≤ v s := by
      intro s a
      simp only [v,dif_pos a]
      exact Classical.choose_spec (suffixMax h a)
    refine ⟨v,?_,?_⟩
    · intro s a
      obtain ⟨t,p⟩ := (spec s (.start a)).1
      exact h s a t _ p
    · intro s t a e
      obtain ⟨z,p⟩ := (spec t (.more a e)).1
      have one : Spend r c s t (c s t) := by simpa using (Spend.add (cost := c) .zero e)
      exact (spec s a).2 _ ⟨z,append one p⟩
  · rintro ⟨v,u,d⟩ s a t k p
    suffices z : Team.Reach X r t ∧ k + v t ≤ v s from
      Nat.le_trans (Nat.le_add_right k _) (Nat.le_trans z.2 (u s a))
    induction p with
    | zero => exact ⟨.start a,by simp⟩
    | add _ e ih =>
      have h := d _ _ ih.1 e
      exact ⟨.more ih.1 e,by omega⟩

-- An infinite run must have halted by tick b, if active steps cost at least one.
theorem byDeadline {X : S → Prop} {b : S → Nat} {halt : S → Prop}
    (h : Bounded X r c b) (pos : ∀ s t, r s t → ¬halt s → 1 ≤ c s t)
    (f : Nat → S) (a : X (f 0)) (e : ∀ i, r (f i) (f (i+1))) :
    ∃ i, i ≤ b (f 0) ∧ halt (f i) := by
  apply Classical.byContradiction
  intro z
  have go : ∀ i, i ≤ b (f 0)+1 → ∃ k, Spend r c (f 0) (f i) k ∧ i ≤ k := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨0,.zero,Nat.le_refl _⟩
    | succ i ih =>
      intro l
      obtain ⟨k,p,m⟩ := ih (by omega)
      have u := pos _ _ (e i) (fun v => z ⟨i,by omega,v⟩)
      exact ⟨_,.add p (e i),by omega⟩
  obtain ⟨k,p,l⟩ := go _ (Nat.le_refl _)
  have := h _ a _ _ p
  omega
end Human
