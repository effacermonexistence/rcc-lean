import TreeSlots
namespace RCC17
variable {W Y X : Type}

/- A packing is a list of worlds bearing distinct labels, not just distinct worlds. -/
def Pack (p : W → Prop) (a : W → Y) (m : Nat) :=
  ∃ f : Fin m → W, (∀ i, p (f i)) ∧ ∀ i j, a (f i) = a (f j) → i = j

def Covers (p : W → Prop) (a : W → Y) (m : Nat) :=
  ∃ c : ∀ w, p w → Fin m, ∀ x y hx hy, c x hx = c y hy → a x = a y

theorem copies (n m : Nat) :
    RCC15.Tree.total (n:=n) (fun _ => m) = n*m := by
  induction n with
  | zero => simp [RCC15.Tree.total]
  | succ n ih => rw [RCC15.Tree.total,ih,Nat.succ_mul,Nat.add_comm]

theorem sizeBound {n m : Nat} (f : Fin n → Fin m)
    (one : ∀ i j, f i = f j → i = j) : n ≤ m := by
  have e : RCC15.Tree.Space (n:=n) (fun _ => 1) m :=
    ⟨fun i _ => f i,fun i j x y h => ⟨one i j h, congrArg Fin.val (Subsingleton.elim (x : Fin 1) y)⟩⟩
  simpa [copies] using (RCC15.Tree.spaceIff _ _).mp e

theorem packBound {p : W → Prop} {a : W → Y} {n m : Nat}
    (hp : Pack p a n) (hc : Covers p a m) : n ≤ m := by
  obtain ⟨f,s,h⟩ := hp
  obtain ⟨c,g⟩ := hc
  exact sizeBound (fun i => c (f i) (s i)) (fun i j e => h i j (g _ _ _ _ e))

theorem coverIff (p : W → Prop) (a : W → Y) (m : Nat) :
    Covers p a m ↔ ¬ Pack p a (m+1) := by
  classical
  constructor
  · exact fun hc hp => Nat.not_succ_le_self m (packBound hp hc)
  induction m generalizing p with
  | zero =>
    intro h
    have no (x : W) (hx : p x) : False :=
      h ⟨fun _ => x,fun _ => hx,fun i j _ => Fin.ext (by omega)⟩
    exact ⟨fun x hx => (no x hx).elim,fun x _ hx _ _ => (no x hx).elim⟩
  | succ m ih =>
    intro h
    by_cases e : ∃ x, p x
    · obtain ⟨x,hx⟩ := e
      let q := fun y => p y ∧ a y ≠ a x
      have rest : ¬ Pack q a (m+1) := by
        rintro ⟨f,r,d⟩
        apply h
        refine ⟨Fin.cases x f,?_,?_⟩
        · intro i;cases i using Fin.cases with
          | zero => exact hx
          | succ i => exact (r i).1
        · intro i j eq
          cases i using Fin.cases <;> cases j using Fin.cases
          · rfl
          · exact False.elim ((r _).2 eq.symm)
          · exact False.elim ((r _).2 eq)
          · exact congrArg Fin.succ (d _ _ eq)
      obtain ⟨c,g⟩ := ih q rest
      refine ⟨fun t ht => if w : a t = a x then 0 else (c t ⟨ht,w⟩).succ,?_⟩
      intro u v hu hv eq
      dsimp only at eq
      split at eq <;> split at eq
      · exact Eq.trans (by assumption) (Eq.symm (by assumption))
      · have := congrArg Fin.val eq; simp at this
      · have := congrArg Fin.val eq; simp at this
      · exact g u v _ _ (Fin.succ_inj.mp eq)
    · exact ⟨fun _ _ => 0,fun x _ hx _ _ => (e ⟨x,hx⟩).elim⟩

def Hint (v : W → X) (a : W → Y) (m : Nat) :=
  ∃ e : W → Fin m, ∀ x y, v x = v y → e x = e y → a x = a y

theorem hintIff (v : W → X) (a : W → Y) (m : Nat) :
    Hint v a m ↔ ∀ z, ¬ Pack (fun w => v w = z) a (m+1) := by
  constructor
  · rintro ⟨e,p⟩ z
    exact (coverIff _ _ _).mp ⟨fun x _ => e x,fun x y hx hy => p x y (hx.trans hy.symm)⟩
  · intro h
    have d (z : X) := (coverIff _ _ _).mpr (h z)
    refine ⟨fun w => Classical.choose (d (v w)) w rfl,?_⟩
    intro x y e
    have ch (w : W) (z : X) (t : v w = z) :
        Classical.choose (d (v w)) w rfl = Classical.choose (d z) w t := by subst z;rfl
    dsimp only
    rw [ch x _ e]
    exact Classical.choose_spec (d (v y)) x y e rfl

theorem oneHint (v : W → X) (a : W → Y) :
    Hint v a 1 ↔ ∀ x y, v x = v y → a x = a y := by
  constructor
  · rintro ⟨e,h⟩ x y eq
    exact h _ _ eq (Subsingleton.elim _ _)
  · exact fun h => ⟨fun _ => 0,fun i j e _ => h i j e⟩

theorem finBound {n : Nat} (f : Fin n → Nat) : ∃ b, ∀ i, f i ≤ b := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih (fun i => f i.succ)
    refine ⟨b + f 0,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => omega
    | succ i => exact Nat.le_trans (h i) (Nat.le_add_right _ _)

def takePath {D : Nat → Type} (a : W → ∀ i, D i) (h : Nat) (w : W) :=
  fun i : Fin h => a w i.val

theorem lockHint {D : Nat → Type} (v : W → X) (a : W → ∀ i, D i) (m : Nat) :
    (∀ h, Hint v (takePath a h) m) ↔ Hint v a m := by
  classical
  constructor
  · intro h
    apply (hintIff _ _ _).mpr
    rintro z ⟨f,p,d⟩
    have sep (i j : Fin (m+1)) : ∃ t : Nat, a (f i) t = a (f j) t → i = j := by
      by_cases e : i=j
      · exact ⟨0,fun _ => e⟩
      · apply Classical.byContradiction
        intro ne
        exact e (d _ _ (funext fun t => Classical.byContradiction fun s =>
          ne ⟨t,fun eq => (s eq).elim⟩))
    let t := fun i j => Classical.choose (sep i j)
    obtain ⟨b,hb⟩ := finBound (fun i => Classical.choose (finBound (t i)))
    apply (hintIff _ _ _).mp (h (b+1)) z
    refine ⟨f,p,?_⟩
    intro i j eq
    have le : t i j ≤ b := Nat.le_trans (Classical.choose_spec (finBound (t i)) j) (hb i)
    exact Classical.choose_spec (sep i j) (congrFun eq ⟨t i j,by omega⟩)
  · rintro ⟨e,p⟩ h
    exact ⟨e,fun x y u w => funext fun i => congrFun (p _ _ u w) i.val⟩
end RCC17

#print axioms RCC17.copies
#print axioms RCC17.sizeBound
#print axioms RCC17.packBound
#print axioms RCC17.coverIff
#print axioms RCC17.hintIff
#print axioms RCC17.oneHint
#print axioms RCC17.finBound
#print axioms RCC17.lockHint
