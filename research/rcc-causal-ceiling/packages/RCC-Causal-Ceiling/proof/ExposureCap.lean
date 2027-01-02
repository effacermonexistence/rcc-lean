import FiniteFlow
namespace TraceBudget
-- k may charge expenditure so far, W the liability that remains live
-- now. In particular setting every step cost to zero measures peak only.
variable {S : Type} (E : Graph S) (W : S → Nat)
def exposure (s : S) (B : Nat) := ∀ c x, Walk E s c x → c+W x≤B

-- Virtual collection stops the run. It is a proof construction, NOT
-- a power given to the machine. none is a sink with no outgoing edges.
inductive collect : Graph (Option S) where
  | move {x c y} : E x c y → collect (some x) c (some y)
  | stop (x : S) : collect (some x) (W x) none

theorem liftWalk {x c y} (p : Walk E x c y) :
    Walk (collect E W) (some x) c (some y) := by
  induction p with
  | nil => exact .nil _
  | step h _ ih => exact .step (.move h) ih

theorem collectIff (s : S) (B : Nat) :
    exposure E W s B ↔ cap (collect E W) (some s) B := by
  constructor
  · intro t
    have path {u v c} (p : Walk (collect E W) u c v) :
        ∀ x, u=some x → ∀ a, Walk E s a x → a+c≤B := by
      induction p with
      | nil =>
        intro x _ a q
        have := t a x q
        omega
      | @step start _ _ _ _ e r ih =>
        intro x eq a q
        subst start
        cases e with
        | move h =>
          have l := ih _ rfl _ (cat E q (single E h))
          rw [←Nat.add_assoc];exact l
        | stop =>
          cases r with
          | nil => simpa using t a x q
          | step v => cases v
    intro c y q
    simpa using path q s rfl 0 (.nil _)
  intro k c x p
  exact k _ _ (cat _ (liftWalk E W p) (single _ (.stop x)))

theorem reserveIff (s : S) (B : Nat) :
    exposure E W s B ↔
      ∃ v, price E s v ∧ v s≤B ∧ ∀ x, reach E s x → W x≤v x := by
  constructor
  · intro e
    obtain ⟨f,k,g⟩ := (capIff ..).mp ((collectIff ..).mp e)
    have u {x} (v : reach E s x) : reach (collect E W) (some s) (some x) := by
      obtain ⟨a,b⟩ := v;exact ⟨a,liftWalk E W b⟩
    refine ⟨fun x => f (some x),fun _ t _ _ a => k _ (u t) _ _ (.move a),g,?_⟩
    intro x b
    exact Nat.le_trans (Nat.le_add_right _ _) (k _ (u b) _ _ (.stop x))
  rintro ⟨v,k,l,b⟩ c x p
  have := b x ⟨_,p⟩
  have := sumBound E k ⟨0,.nil s⟩ p
  omega

def pulseLoop : Graph Unit := fun _ c _ => c=1
def stableLevel : Graph Unit := fun _ c _ => c=0

theorem peakOnly : exposure stableLevel (fun _ => 1) () 1 :=
  (reserveIff ..).mpr ⟨fun _ => 1,fun _ _ _ _ e => by rw [show _=0 from e];exact Nat.le_refl _,
    Nat.le_refl _,fun _ _ => Nat.le_refl _⟩

theorem repeated : ¬∃ B, cap pulseLoop () B :=
  profitableReturn _ (s:=()) (x:=()) ⟨_,.nil _⟩
    (single pulseLoop (a:=1) (x:=()) (y:=()) rfl) (by decide)
end TraceBudget
