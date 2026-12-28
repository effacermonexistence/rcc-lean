import RCCBattery
/-! The exact worst-case number of fixed multi-valued tests. -/
namespace RCC.Battery

/-- The observation returned in round k is the smaller endpoint of
the pair {x, k - x mod m}. No comparisons with outcomes are used. -/
def roundLabel {m : Nat} (k x : Fin m) : Nat :=
  let j := if x.val ≤ k.val then k.val - x.val else m + k.val - x.val
  if x.val ≤ j then x.val else j

private theorem round_eq {m : Nat} (k x y : Fin m) :
    roundLabel k x = roundLabel k y ↔
      x = y ∨ x.val + y.val = k.val ∨ x.val + y.val = m + k.val := by
  simp only [roundLabel, Fin.ext_iff]
  split <;> split <;> split <;> split <;> omega

theorem roundsHit (m : Nat) : Hits (@roundLabel m) := by
  intro a b
  let k : Fin m := ⟨if a.val + b.val < m then a.val + b.val else a.val + b.val - m,
    by split <;> omega⟩
  have sum : a.val + b.val = k.val ∨ a.val + b.val = m + k.val := by
    dsimp [k]
    split <;> omega
  refine ⟨k, ?_⟩
  intro x
  rw [round_eq]
  simp only [Fin.ext_iff]
  omega

theorem roundsSuffice (m : Nat) : Universal (@roundLabel m) :=
  sufficient _ (roundsHit m)

theorem injectionSize (n m : Nat) (f : Fin m → Fin n)
    (inj : ∀ x y, f x = f y → x = y) : m ≤ n := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact Nat.le_refl _
    | succ m => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | succ n ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      let top : Fin (m+1) := ⟨m, Nat.lt_succ_self m⟩
      let inc : Fin m → Fin (m+1) := fun x => ⟨x.val, by omega⟩
      have avoid (x : Fin m) : (f (inc x)).val ≠ (f top).val := by
        intro h
        have e := congrArg Fin.val (inj _ _ (Fin.ext h))
        change x.val = m at e
        omega
      let small : Fin m → Fin n := fun x =>
        ⟨if (f (inc x)).val < (f top).val then (f (inc x)).val else (f (inc x)).val - 1,
          by have hx := avoid x; split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih m small
      intro a b eq
      have ha := avoid a
      have hb := avoid b
      have hv := congrArg Fin.val eq
      dsimp [small] at hv
      have values : (f (inc a)).val = (f (inc b)).val := by
        split at hv <;> split at hv <;> omega
      have eqInc : inc a = inc b := inj _ _ (Fin.ext values)
      have eqVal := congrArg (fun i : Fin (m+1) => i.val) eqInc
      exact Fin.ext eqVal

theorem roundsNecessary {D : Type} (m n : Nat) (tests : Fin n → Fin m → D)
    (ok : Universal tests) : m ≤ n := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    obtain ⟨pick, inj⟩ := indexLowerBound tests ok ⟨0, Nat.zero_lt_succ m⟩
    exact injectionSize n (m+1) pick inj

/-- m tests suffice, and fewer do not, regardless of the tests' alphabet.
The quantifier over trials matters: this does not lower-bound a test for
one known instance, or any algorithm with direct access to the trial. -/
theorem optimalRounds (m : Nat) :
    Universal (@roundLabel m) ∧
    ∀ (D : Type) (n : Nat) (tests : Fin n → Fin m → D), Universal tests → m ≤ n :=
  ⟨roundsSuffice m, fun _ n tests => roundsNecessary m n tests⟩

end RCC.Battery

#print axioms RCC.Battery.roundsHit
#print axioms RCC.Battery.roundsSuffice
#print axioms RCC.Battery.injectionSize
#print axioms RCC.Battery.roundsNecessary
#print axioms RCC.Battery.optimalRounds
