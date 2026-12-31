import Sustain
namespace StressCases
open Reality Poll BoundedPoll ProbeTree

-- No reading counts a detector that is permanently masked at the faulty site.
def masked (site offline : Nat) (q : Nat) :=
  decide (q=site ∧ q≠offline)
theorem persistent (k s : Nat) : ¬∃ t : Tree Nat k,
    ProbeTree.exact (fun (_ : Unit) q => masked s s q) 0 (fun _ => 0) t := by
  have h : (fun (_ : Unit) q => masked s s q)=calm := by
    funext w q;simp [masked,calm]
  rw [h,adaptive]
  rintro ⟨l,v,_⟩
  have z (m : List Nat) : hits calm () m=0 := by
    induction m with
    | nil => rfl
    | cons q m ih => rw [hits,ih];simp [charge,calm]
  have := v ()
  rw [z] at this;omega

-- The previous message test is truthful about the *old* configuration.
-- If the hazard may switch before commit, either world may follow.
def late (changed : Bool) :
    Plant Unit (Bool × Bool) Bool Bool Bool where
  initial _ x := changed=true ∨ x.1=x.2
  view _ x := x.1
  step _ x a e y := e=a ∧ y=x
  permit _ x e _ := e=x.2
theorem race :
    Safe (late false) id () ∧ ¬∃ p,Safe (late true) p () := by
  constructor
  · intro x r e y w
    have eq : x.1=x.2 := by
      clear w
      induction r with
      | root h => exact h.resolve_left Bool.false_ne_true
      | next _ a ih => rw [a.2];exact ih
    exact w.1.trans eq
  rintro ⟨p,s⟩
  have a (b : Bool) : p false=b :=
    s (false,b) (.root (.inl rfl)) _ _ ⟨rfl,rfl⟩
  exact Bool.noConfusion ((a false).symm.trans (a true))

-- Counters can grow without any gain on a separately measured quantity.
def inert : Plant Unit Nat Unit Unit Unit where
  initial _ s := s=0
  view _ _ := ()
  step _ i _ _ j := j=i+1
  permit _ _ _ _ := True
theorem nonGrowth :
    Safe inert id () ∧ Live inert id () ∧ (∀ i,Reach inert id () i) ∧
      ∃ value : Nat → Nat, ∀ i,value (i+1)=value i := by
  refine ⟨fun _ _ _ _ _ => trivial,fun i _ => ⟨(),i+1,rfl⟩,?_,fun _ => 0,fun _ => rfl⟩
  intro i
  induction i with
  | zero => exact .root rfl
  | succ i ih => exact .next (e:=()) ih rfl

-- Each fixed run may consume finitely many units but the family need
-- not have a uniform budget. A cost at i is incurred before time i+1.
def burn (w i : Nat) := if i<w then 1 else 0
def paid (w : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => paid w i + burn w i
theorem totals (w i : Nat) : paid w i=min w i := by
  induction i with
  | zero => simp [paid]
  | succ i ih =>
    rw [paid,ih,burn];split <;> omega
theorem uniformFails :
    (∀ w,∃ H,∀ t,paid w t≤H) ∧ ¬∃ H,∀ w t,paid w t≤H := by
  refine ⟨fun w => ⟨w,fun i => by rw [totals];omega⟩,?_⟩
  rintro ⟨H,h⟩
  have := h (H+1) (H+1);rw [totals] at this;omega

-- The serial comparison uses the same fault model and work prices.
-- Exact comparison: adaptive and fixed-list readout at identical resources.
theorem thresholdGap (H : Nat) :
    Running.deployed Sustain.limited 5 H false ∧
    ¬Coupling.unlimitedFixed Sustain.limited 5 ∧
    Running.deployed Sustain.fastRig 7 H false ∧
    ¬Running.deployed Sustain.fastRig 8 H false := by
  rw [Sustain.adaptiveLimit,Sustain.staticLimit,Sustain.faster,Sustain.faster]
  decide
end StressCases
