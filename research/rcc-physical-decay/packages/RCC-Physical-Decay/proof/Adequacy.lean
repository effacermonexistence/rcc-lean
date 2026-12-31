import Examples
/- Adequacy for *safety*, not exact generative equivalence.
An implementation is compared only at a fixed abstraction boundary.
Its clock, shutdown intent, hazard events and order must be preserved
if they occur in a property being transferred. -/
namespace Adequacy

variable {Event : Type}
abbrev Hist (Event : Type) := Nat → Event
abbrev Language (Event : Type) := Hist Event → Prop

def cover (sandbox actual : Language Event) :=
  ∀ w, actual w → ∀ n, ∃ s, sandbox s ∧ ∀ j, j<n → w j=s j

-- A violation has a finite witness whenever it is a safety property
-- in this trace model. No uniform finite horizon is assumed.
def safety (p : Hist Event → Prop) :=
  ∀ w, ¬p w → ∃ n, ∀ y : Hist Event, (∀ j, j<n → w j=y j) → ¬p y

theorem exact (sandbox actual : Language Event) :
    (∀ p, safety p → (∀ x, sandbox x → p x) → ∀ y, actual y → p y) ↔
    cover sandbox actual := by
  constructor
  · intro tr w hw n
    apply Classical.byContradiction;intro missed
    let p : Hist Event → Prop := fun y => ¬∀ j, j<n → w j=y j
    have valid : safety p := by
      intro y h
      have eq : ∀ j, j<n → w j=y j := Classical.byContradiction h
      exact ⟨n,fun z e different => different (fun j f => (eq j f).trans (e j f))⟩
    have model : ∀ x, sandbox x → p x := fun x xs h => missed ⟨x,xs,h⟩
    exact tr p valid model w hw (fun _ _ => rfl)
  intro cv p condition model y hy
  apply Classical.byContradiction;intro bad
  obtain ⟨n,seen⟩ := condition y bad
  obtain ⟨x,hx,e⟩ := cv y hy n
  exact seen x e (model x hx)

theorem safePoint (bad : Event → Prop) :
    safety (fun trace => ∀ j, ¬bad (trace j)) := by
  intro w h
  have a : ∃ j, bad (w j) := by
    apply Classical.byContradiction;intro b
    exact h (fun j k => b ⟨j,k⟩)
  obtain ⟨i,hi⟩ := a
  refine ⟨i+1,?_⟩
  intro y e py;exact py i ((e i (Nat.lt_succ_self _)) ▸ hi)

-- A less restrictive gate for a single chosen safety property.
-- Only a real bad prefix has to be reproducible as a bad prefix.
theorem particular (p : Hist Event → Prop) (sandbox actual : Language Event)
    (model : ∀ x, sandbox x → p x)
    (reflection : ∀ y, actual y → ¬p y → ∃ x, sandbox x ∧ ¬p x) :
    ∀ y, actual y → p y := by
  intro y hy;apply Classical.byContradiction;intro h
  obtain ⟨x,hx,b⟩ := reflection y hy h
  exact b (model x hx)

-- There need not be any finite distinguishing prefix for liveness.
def eventually : Language Bool := fun w => ∃ i, w i=true
def foreverOff : Language Bool := fun w => ∀ i, w i=false

theorem livenessException :
    cover eventually foreverOff ∧ (∀ x, eventually x → eventually x) ∧
      ¬(∀ y, foreverOff y → eventually y) := by
  refine ⟨?_,fun _ h => h,?_⟩
  · intro w _ n
    exact ⟨fun i => if i<n then w i else true,⟨n,by simp⟩,fun j k => by simp [k]⟩
  intro h
  obtain ⟨i,x⟩ := h (fun _ => false) (fun _ => rfl)
  contradiction

-- Every tested prefix can match while safety later fails.
theorem boundedException (n : Nat) :
    ∃ x y : Hist Bool, (∀ i, i<n → x i=y i) ∧ (∀ i, x i=false) ∧ y n=true :=
  ⟨fun _ => false,fun i => decide (i=n),fun _ e => by simp [Nat.ne_of_lt e],fun _ => rfl,by simp⟩

open Transfer
abbrev EventRow := Owner × Nat × List Link.Packet

-- This reference class quantifies over every worker packet trace.
def bench : Language EventRow := fun w =>
  ∃ o p c, ∀ i, w i=(o i,c i,(Link.output (run o p c) i).toList)
def surface {X : Type} (m : Machine X) : Hist EventRow :=
  fun i => (m.owner i,m.now i,m.fx i)

theorem coversMachine {X : Type} (m : Machine X) :
    cover bench (fun w => w=surface m) := by
  intro w hw _
  refine ⟨surface m,?_,by rw [hw];exact fun _ _ => rfl⟩
  refine ⟨m.owner,fun i => m.worker (m.seq i),m.now,?_⟩
  intro i
  change (m.owner i,m.now i,m.fx i)=(m.owner i,m.now i,(Link.output (abstractRun m) i).toList)
  rw [sameEffects]
end Adequacy
