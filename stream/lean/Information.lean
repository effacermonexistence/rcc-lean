/- Arbitrary finite side information and bounded sender lookahead.
The report is selected from an alphabet of size k(t). Perfect recall is
already folded into each observation. -/
namespace RCC15.Info
variable {W E H A : Type} (sender : Nat → W → E) (side : Nat → W → H)
  (answer : Nat → W → A) (k : Nat → Nat) (T : Nat)

def Prefix (k : Nat → Nat) (msg : (t : Nat) → W → Fin (k t))
    (t : Nat) (x y : W) := ∀ j, j < t → msg j x = msg j y

def Coded (P : W → Prop) :=
  ∃ msg : (t : Nat) → W → Fin (k t),
    (∀ t, t < T → ∀ x y, P x → P y → sender t x = sender t y → msg t x = msg t y) ∧
    ∀ t, t < T → ∀ x y, P x → P y → side t x = side t y →
      Prefix k msg (t+1) x y → answer t x = answer t y

def Tree (P : W → Prop) : Prop :=
  ∃ rel : Nat → W → W → Prop,
    (∀ x y, rel 0 x y) ∧
    (∀ t, ∃ tag : W → Fin (k t), ∀ x y, rel (t+1) x y ↔ rel t x y ∧ tag x = tag y) ∧
    (∀ t, t < T → ∀ x y, P x → P y → sender t x = sender t y → rel (t+1) x y) ∧
    ∀ t, t < T → ∀ x y, P x → P y → side t x = side t y →
      rel (t+1) x y → answer t x = answer t y

theorem refinement (P : W → Prop)
    (recall : ∀ t j, j ≤ t → ∀ x y, sender t x = sender t y → sender j x = sender j y) :
    Coded sender side answer k T P ↔ Tree sender side answer k T P := by
  constructor
  · rintro ⟨m,c,a⟩
    refine ⟨Prefix k m,fun _ _ j l => by omega,?_,?_,a⟩
    · refine fun t => ⟨m t,?_⟩
      intro x y
      constructor
      · exact fun h => ⟨fun j p => h j (by omega),h t (by omega)⟩
      · rintro ⟨u,v⟩ j l
        by_cases e : j=t
        · subst j;exact v
        · exact u j (by omega)
    · intro t ht x y px py eq j le
      exact c _ (by omega) _ _ px py (recall _ _ (by omega) _ _ eq)
  · rintro ⟨r,base,steps,s,a⟩
    let m t := Classical.choose (steps t)
    have step (t x y) : r (t+1) x y ↔ r t x y ∧ m t x = m t y :=
      Classical.choose_spec (steps t) x y
    have rel (t x y) (same : Prefix k m t x y) : r t x y := by
      induction t with
      | zero => exact base x y
      | succ n ih => exact (step n x y).mpr ⟨ih (fun j h => same j (by omega)),same n (by omega)⟩
    refine ⟨m,?_,?_⟩
    · exact fun t lt x y px py eq => ((step t x y).mp (s _ lt _ _ px py eq)).2
    · exact fun t lt x y px py eq h => a _ lt _ _ px py eq (rel _ _ _ h)

/-- A single pair conflicting after every available sender observation
and the receiver's side information is fatal even for unlimited message size. -/
theorem impossible (P : W → Prop) (x y : W) (px : P x) (py : P y)
    (t : Nat) (lt : t < T) (same : ∀ j, j ≤ t → sender j x = sender j y)
    (e : side t x = side t y) (bad : answer t x ≠ answer t y) :
    ¬ Coded sender side answer k T P := by
  rintro ⟨_,c,a⟩
  exact bad (a _ lt _ _ px py e (fun j hj => c j (by omega) x y px py (same j (by omega))))

theorem coarsenTarget {A' : Type} (label : Nat → A → A') (P : W → Prop)
    (ok : Coded sender side answer k T P) :
    Coded sender side (fun t w => label t (answer t w)) k T P := by
  obtain ⟨m,c,a⟩ := ok
  exact ⟨m,c,fun t h x y px py e z => congrArg (label t) (a t h x y px py e z)⟩

theorem restricted (P Q : W → Prop) (inc : ∀ x, Q x → P x)
    (ok : Coded sender side answer k T P) :
    Coded sender side answer k T Q := by
  obtain ⟨m,c,a⟩ := ok
  exact ⟨m,fun t h x y q z => c t h x y (inc x q) (inc y z),
    fun t h x y q z => a t h x y (inc x q) (inc y z)⟩
end RCC15.Info

#print axioms RCC15.Info.refinement
#print axioms RCC15.Info.impossible
#print axioms RCC15.Info.coarsenTarget
#print axioms RCC15.Info.restricted
