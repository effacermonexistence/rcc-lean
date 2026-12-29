/- Exact reports, not estimates of latent capability. -/
namespace RCC14.Cert
variable {W X Y L : Type}

def Pure (v : W → X) (a : W → Y) := ∀ i j, v i = v j → a i = a j
def Exact (v : W → X) (a : W → Y) := ∃ read : X → Y, ∀ i, read (v i) = a i

theorem criterion [Inhabited Y] (v : W → X) (a : W → Y) :
    Exact v a ↔ Pure v a := by
  classical
  constructor
  · rintro ⟨f,h⟩ i j e
    rw [←h i,←h j,e]
  · intro h
    refine ⟨fun x => if p : ∃ i, v i = x then a (Classical.choose p) else default,?_⟩
    intro i
    have p : ∃ j, v j = v i := ⟨i,rfl⟩
    dsimp only
    rw [dif_pos p]
    exact h _ i (Classical.choose_spec p)

theorem internal [Inhabited Y] (v : W → X) (a : W → Y) (team : X → L)
    (ok : Exact (team ∘ v) a) : Exact v a := by
  apply (criterion _ _).mpr
  exact fun i j e => (criterion _ _).mp ok i j (congrArg team e)

/-- Side encoder sees z only; the same label can be reused across views. -/
def Colors {Z : Type} (v : W → X) (z : W → Z) (a : W → Y) (k : Nat) :=
  ∃ e : Z → Fin k, ∀ i j, v i = v j → a i ≠ a j → e (z i) ≠ e (z j)

theorem zeroError [Inhabited Y] {Z : Type} (v : W → X) (z : W → Z) (a : W → Y) (k : Nat) :
    (∃ e : Z → Fin k, Exact (fun i => (v i,e (z i))) a) ↔ Colors v z a k := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e,fun i j eq ne same => ne ((criterion _ _).mp h i j (Prod.ext eq same))⟩
  · rintro ⟨e,h⟩
    exact ⟨e,(criterion _ _).mpr (fun i j eq => Classical.byContradiction fun ne =>
      h i j (congrArg Prod.fst eq) ne (congrArg Prod.snd eq))⟩

theorem ambiguousHold (v : W → X) (ok : W → Prop) (gate : X → Bool)
    (sound : ∀ i, gate (v i) = true → ok i)
    (i j : W) (same : v i = v j) (bad : ¬ ok j) : gate (v i) = false := by
  cases e : gate (v i)
  · rfl
  · exact False.elim (bad (sound j (same ▸ e)))

def Improves (le : Y → Y → Prop) (safe : W → Prop) (x y : W → Y) (i : W) :=
  safe i ∧ le (x i) (y i) ∧ ¬ le (y i) (x i)

theorem feasible [Inhabited Y] [Nonempty W] (v : W → X) (a : W → Y) (k : Nat) :
    (∃ e : W → Fin k, Exact (fun i => (v i,e i)) a) ↔
    ∃ tag : X → Y → Fin k, ∀ i j, v i = v j → tag (v i) (a i) = tag (v j) (a j) → a i = a j := by
  classical
  constructor
  · rintro ⟨e,⟨dec,hd⟩⟩
    have w : Nonempty W := inferInstance
    · let tag := fun x y =>
        if p : ∃ i, v i = x ∧ a i = y then e (Classical.choose p) else e (Classical.choice w)
      have reads (i : W) : dec (v i,tag (v i) (a i)) = a i := by
        have p : ∃ j, v j = v i ∧ a j = a i := ⟨i,rfl,rfl⟩
        dsimp [tag]
        rw [dif_pos p]
        obtain ⟨eq,ea⟩ := Classical.choose_spec p
        exact (congrArg (fun x => dec (x,e (Classical.choose p))) eq.symm).trans
          ((hd _).trans ea)
      exact ⟨tag,fun i j a b => (reads i).symm.trans ((congrArg dec (Prod.ext a b)).trans (reads j))⟩

  · rintro ⟨tag,h⟩
    exact ⟨fun i => tag (v i) (a i),(criterion _ _).mpr fun i j e =>
      h i j (congrArg Prod.fst e) (congrArg Prod.snd e)⟩

theorem binaryMin (v : W → X) (a : W → Bool) (i j : W)
    (same : v i = v j) (opp : a i ≠ a j) :
    ¬ Exact v a ∧ Exact (fun w => (v w,a w)) a :=
  ⟨fun h => opp ((criterion _ _).mp h i j same),Prod.snd,fun _ => rfl⟩

theorem infiniteProgress (t : Nat) :
    Improves (· ≤ ·) (fun _ : Bool => True) (fun _ => t) (fun _ => t+1) true ∧
    Exact (fun _ : Bool => ()) (fun _ => true) :=
  ⟨⟨trivial,by simp,by simp⟩,fun _ => true,fun _ => rfl⟩

theorem ceiling (r : Nat → Nat) (M : Nat) (cap : ∀ i, r i ≤ M) :
    ¬ ∀ i, r i < r (i+1) := by
  intro h
  have lower (i : Nat) : i ≤ r i := by
    induction i with
    | zero => omega
    | succ j ih => have := h j; omega
  have := lower (M+1)
  have := cap (M+1)
  omega

theorem trustedChain (good : Nat → Prop) (base : good 0)
    (step : ∀ i, good i → good (i+1)) : ∀ n, good n :=
  Nat.rec base step

theorem circular : (∀ _ : Nat, False → False) ∧ ¬ (∀ _ : Nat, False) :=
  ⟨fun _ h => h,fun h => h 0⟩
end RCC14.Cert

#print axioms RCC14.Cert.criterion
#print axioms RCC14.Cert.internal
#print axioms RCC14.Cert.zeroError
#print axioms RCC14.Cert.ambiguousHold
#print axioms RCC14.Cert.feasible
#print axioms RCC14.Cert.binaryMin
#print axioms RCC14.Cert.infiniteProgress
#print axioms RCC14.Cert.ceiling
#print axioms RCC14.Cert.trustedChain
#print axioms RCC14.Cert.circular
