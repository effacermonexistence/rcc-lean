import PlantOrder
namespace Cone
-- One fixed human policy and exogenous history at a time. Node values may
-- include memory, beliefs, elapsed time, policy state or an accumulated flag.
variable {V X : Type}
structure Model (V X : Type) where
  init : V → X
  parents : Nat → V → V → Prop
  update : Nat → V → (V → X) → X
  localRule : ∀ t v a b,
    (∀ u, parents t u v → a u = b u) → update t v a = update t v b

namespace Model
variable (m : Model V X)
def trace (override : Nat → V → Option X) : Nat → V → X
| 0 => m.init
| t+1 => fun v => (override t v).getD (m.update t v (trace override t))
def base := m.trace (fun _ _ => none)

-- A source is an actual direct difference with the usual update evaluated
-- on the modified state, not just an available permission.
def direct (a : Nat → V → Option X) (t : Nat) (v : V) :=
  m.trace a (t+1) v ≠ m.update t v (m.trace a t)
inductive Chain (a : Nat → V → Option X) : Nat → V → Prop
| root {t v} : m.direct a t v → m.trace a (t+1) v ≠ m.base (t+1) v → Chain a (t+1) v
| step {t u v} : Chain a t u → m.parents t u v →
    m.trace a (t+1) v ≠ m.base (t+1) v → Chain a (t+1) v

theorem propagation (a : Nat → V → Option X) (t : Nat) (v : V)
    (d : m.trace a t v ≠ m.base t v) : m.Chain a t v := by
  induction t generalizing v with
  | zero => exact (d rfl).elim
  | succ t ih =>
    by_cases p : m.direct a t v
    · exact .root p d
    have e : ∃ u, m.parents t u v ∧ m.trace a t u ≠ m.base t u := by
      apply Classical.byContradiction
      intro z
      apply d
      have f : m.trace a (t+1) v = m.update t v (m.trace a t) :=
        Classical.byContradiction p
      exact f.trans (m.localRule t v _ (m.base t) (fun u h =>
        Classical.byContradiction fun ne => z ⟨u,h,ne⟩))
    obtain ⟨u,b,k⟩ := e
    exact .step (ih u k) b d

inductive May (scope : Nat → V → Prop) : Nat → V → Prop
| start {t v} : scope t v → May scope (t+1) v
| step {t u v} : May scope t u → m.parents t u v → May scope (t+1) v

theorem necessary {a : Nat → V → Option X} {scope : Nat → V → Prop}
    (authorized : ∀ t v, a t v ≠ none → scope t v)
    {t v} (d : m.trace a t v ≠ m.base t v) : m.May scope t v := by
  have path := m.propagation a t v d
  clear d
  induction path with
  | @root i x h _ =>
    apply May.start
    apply authorized
    intro z
    apply h
    simp [trace,z]
  | step _ e _ ih => exact .step ih e

theorem protectedOutput {scope : Nat → V → Prop} (t : Nat) (read : V → Prop)
    (ok : (V → X) → Prop)
    (depends : ∀ x y, (∀ v, read v → x v = y v) → ok x → ok y)
    (normal : ok (m.base t))
    (cut : ∀ v, read v → ¬m.May scope t v)
    (a : Nat → V → Option X) (permitted : ∀ i v, a i v ≠ none → scope i v) :
    ok (m.trace a t) := by
  apply depends _ _ _ normal
  intro v h
  exact Eq.symm (Classical.byContradiction fun ne => cut v h (m.necessary permitted ne))

-- A tighter deadline than the propagation time suffices for isolation.
theorem speedLimit {scope : Nat → V → Prop} (dist : V → Nat)
    (edge : ∀ i u v, m.parents i u v → dist v ≤ dist u + 1)
    (start : ∀ i v, scope i v → dist v = 0)
    {t v} (path : m.May scope t v) : dist v < t := by
  induction path with
  | start z => rw [start _ _ z];omega
  | step _ e ih => have := edge _ _ _ e;omega

end Model
-- Both parents are genuine dependencies but a shared upstream bit is copied
-- twice. Its two contributions always agree, leaving the readout unchanged.
def fork : Model Bool Bool where
  init := fun _ => false
  parents := fun _ _ _ => True
  update := fun _ _ s => xor (s true) (s false)
  localRule := by
    intro t v a b h
    rw [h true trivial,h false trivial]
def paired (x : Bool) : Nat → Bool → Option Bool
| 0, _ => some x
| _+1, _ => none
theorem cancellation :
    fork.May (fun t _ => t=0) 2 true ∧
    ∀ x, fork.trace (paired x) 2 true = fork.base 2 true := by
  refine ⟨.step (u:=false) (.start rfl) trivial,?_⟩
  intro x;cases x <;> rfl
end Cone
