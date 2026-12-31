import Binding

/- Observed controller register versus full machine state. All schedules
and nondeterministic choices can be included in the input alphabet. The
reference observes only the declared external portion. -/
namespace Refinement
variable {X S U Y : Type}

structure Machine (X S U Y : Type) where
  start : X → Prop
  view : X → S
  step : X → U → X
  event : X → U → Y

variable (m : Machine X S U Y) (spec : S → U → S × Y)

def observed (x : X) (u : U) := (m.view (m.step x u), m.event x u)

-- Lists store most recent input first. Thus (u :: h) runs h then u.
def after (x : X) : List U → X
  | [] => x
  | u::h => m.step (after x h) u

def predict (s : S) : List U → S
  | [] => s
  | u::h => (spec (predict s h) u).1

def reached (x : X) := ∃ x₀ h, m.start x₀ ∧ after m x₀ h=x
def agrees := ∀ x, reached m x → ∀ u, observed m x u=spec (m.view x) u
def allRuns :=
  ∀ x, m.start x → ∀ h u,
    m.view (after m x h)=predict spec (m.view x) h ∧
    m.event (after m x h) u=(spec (predict spec (m.view x) h) u).2

theorem init (x : X) (v : m.start x) : reached m x := ⟨x,[],v,rfl⟩

theorem localIff : allRuns m spec ↔ agrees m spec := by
  constructor
  · rintro h x ⟨x₀,z,v,rfl⟩ u
    have q := h x₀ v z u
    have r := (h x₀ v (u::z) u).1
    rw [q.1]
    exact Prod.ext r q.2
  intro a x v h u
  have b : ∀ w, m.view (after m x w)=predict spec (m.view x) w := by
    intro w
    induction w with
    | nil => rfl
    | cons j w ih =>
      have p := congrArg Prod.fst (a (after m x w) ⟨x,w,v,rfl⟩ j)
      rw [ih] at p
      exact p
  refine ⟨b h,?_⟩
  have p := congrArg Prod.snd (a (after m x h) ⟨x,h,v,rfl⟩ u)
  rw [b h] at p
  exact p

-- A fresh-state sweep fixes the desired behavior only on representatives.
def represents (rep : S → X) :=
  ∀ x, reached m x → ∀ u, observed m (rep (m.view x)) u=spec (m.view x) u
def coherent :=
  ∀ x y, reached m x → reached m y → m.view x=m.view y →
    ∀ u, observed m x u=observed m y u

theorem representativeIff (rep : S → X)
    (test : represents m spec rep)
    (cover : ∀ x, reached m x → reached m (rep (m.view x)))
    (same : ∀ x, reached m x → m.view (rep (m.view x))=m.view x) :
    allRuns m spec ↔ coherent m := by
  rw [localIff]
  constructor
  · intro ok x y hx hy h u
    rw [ok x hx,ok y hy,h]
  intro co x hx u
  exact (co x _ hx (cover x hx) (same x hx).symm u).trans (test x hx u)

-- Internal implementation need not be injective. Only the chosen outputs
-- and the chosen successor view must agree. No assertion about unseen I/O.
theorem hiddenFailure {x y : X} (a : reached m x) (b : reached m y)
    (eq : m.view x=m.view y) {u : U} (different : m.event x u ≠ m.event y u) :
    ¬allRuns m spec := by
  intro h
  have p := (localIff m spec).mp h
  have e : observed m x u=observed m y u := by rw [p x a,p y b,eq]
  exact different (congrArg Prod.snd e)
end Refinement
