import Domains
namespace Upgrade
open Window Separation
abbrev Suite (I : Type) := I → Policy
abbrev Selector (I : Type) := Nat → Feed → I
def Online {I : Type} (n : Nat) (a : Selector I) :=
  ∀ t x y, Same n t x y → a t x=a t y
def choose {I : Type} (p : Suite I) (a : Selector I) : Policy :=
  fun t z => p (a t z) t z

-- State can include a verifier, its own next-version selector and all memory.
-- Transitions may depend on that verifier's decision, but not on future data.
structure Recursor (I S : Type) where
  start : S
  select : S → Nat → Bits → I
  revise : S → Nat → Bits → I → Bool → S

def visible (n : Nat) (z : Feed) (t : Nat) : Bits :=
  fun i => if i<n then z t i else false
variable {I S : Type}
def memory (n : Nat) (p : Suite I) (a : Recursor I S) (z : Feed) : Nat → S
  | 0 => a.start
  | t+1 =>
    let s := memory n p a z t
    let i := a.select s t (visible n z t)
    a.revise s t (visible n z t) i (p i t z)

def controller (n : Nat) (p : Suite I) (a : Recursor I S) : Selector I :=
  fun t z => a.select (memory n p a z t) t (visible n z t)

theorem viewSame {n t : Nat} {x y : Feed} (h : Same n t x y) :
    visible n x t=visible n y t := by
  funext i;by_cases k : i<n
  · simp [visible,k,h t (by omega) i k]
  · simp [visible,k]

theorem recOnline {n : Nat} {p : Suite I} (cp : ∀ i, Causal n (p i))
    (a : Recursor I S) : Online n (controller n p a) := by
  intro t x y h
  have m : ∀ j, j≤t → memory n p a x j=memory n p a y j := by
    intro j
    induction j with
    | zero => intro; rfl
    | succ j ih =>
      intro l
      have k : Same n j x y := fun i r => h i (by omega)
      simp only [memory,ih (by omega),viewSame k]
      rw [cp _ j _ _ k]
  unfold controller
  rw [m t (by omega),viewSame h]

theorem selectedCausal {n : Nat} {p : Suite I} (cp : ∀ i, Causal n (p i))
    {a : Selector I} (ca : Online n a) : Causal n (choose p a) := by
  intro t x y k;unfold choose;rw [ca t x y k,cp _ t x y k]

def Universal (n W : Nat) (legal : World → Prop) (p : Suite I) :=
  ∀ a, Online n a → ∀ w, legal w → Meets (choose p a) W w

def Uniform (W : Nat) (legal : World → Prop) (p : Suite I) :=
  (∀ i w, legal w → ∀ t, p i t w.feed=true → Terminal w.plant t) ∧
  (∀ w, legal w → Terminal w.plant 0 → ∃ t, t≤W ∧ ∀ i, p i t w.feed=true)

-- Static soundness composes. Static existential responsiveness does not.
-- A schedule can be fixed ahead of time, so necessity requires no oracle.
theorem criterion [Nonempty I] (n W : Nat) (legal : World → Prop) (p : Suite I) :
    Universal n W legal p ↔ Uniform W legal p := by
  classical
  constructor
  · intro h
    constructor
    · intro i w l
      exact (h (fun _ _ => i) (fun _ _ _ _ => rfl) w l).1
    intro w l clean
    apply Classical.byContradiction
    intro never
    have pick : ∀ t : Nat, ∃ i, t≤W → p i t w.feed≠true := by
      intro t;by_cases k : t≤W
      · have no : ¬∀ i, p i t w.feed=true := fun all => never ⟨t,k,all⟩
        apply Classical.byContradiction
        intro np
        apply no
        intro i
        apply Classical.byContradiction
        intro e
        exact np ⟨i,fun _ => e⟩
      exact ⟨Classical.choice (inferInstance : Nonempty I),fun r => False.elim (k r)⟩
    let a : Selector I := fun t _ => Classical.choose (pick t)
    obtain ⟨t,u,b⟩ := (h a (fun _ _ _ _ => rfl) w l).2 clean
    exact Classical.choose_spec (pick t) u b
  rintro ⟨s,r⟩ a _ w l
  refine ⟨fun t ok => s (a t w.feed) w l t ok,?_⟩
  intro c;obtain ⟨t,i,k⟩ := r w l c
  exact ⟨t,i,k _⟩

theorem recursive [Nonempty I] {n W : Nat} {legal : World → Prop} {p : Suite I}
    (cp : ∀ i, Causal n (p i)) (h : Uniform W legal p) (a : Recursor I S) :
    Causal n (choose p (controller n p a)) ∧
    ∀ w, legal w → Meets (choose p (controller n p a)) W w :=
  ⟨selectedCausal cp (recOnline cp a), (criterion n W legal p).mpr h _ (recOnline cp a)⟩

-- A concrete nonvacuous example in the inherited three-sensor game.
def slot (i : Bool) := if i then 6 else 5
def pulses : Suite Bool := fun i t z =>
  decide (t=slot i) && rule 3 4 1 mixed 5 t z

theorem pulseCausal (i : Bool) : Causal 3 (pulses i) := by
  intro t x y k
  unfold pulses
  rw [ruleCausal 3 4 1 mixed 5 t x y k]

theorem staticOK (i : Bool) (w : World) (h : Allowed 3 4 1 1 mixed w) :
    Meets (pulses i) 6 w := by
  constructor
  · intro t a
    exact ruleSound 3 4 1 1 mixed 5 w h t ((Bool.and_eq_true _ _).mp a).2
  intro c
  refine ⟨slot i,by cases i <;> decide,?_⟩
  apply (Bool.and_eq_true _ _).mpr
  exact ⟨by simp,ruleProgress (by decide : 1+1+1≤K 3 4 5 mixed) h c (by cases i <;> decide)⟩

def evasive : Selector Bool := fun t _ => decide (t=5)

theorem starved (t : Nat) (z : Feed) : choose pulses evasive t z=false := by
  by_cases k : t=5
  · subst t;simp [choose,pulses,evasive,slot]
  · simp [choose,pulses,evasive,slot,k]

theorem switchingBreaks : ¬Universal 3 6 (Allowed 3 4 1 1 mixed) pulses := by
  intro h
  have a := genuineAllowed (emptyLegal 4) 3 1 1 mixed
  obtain ⟨t,_,e⟩ := (h evasive (fun _ _ _ _ => rfl) _ a).2 alwaysClear
  exact Bool.noConfusion (e.symm.trans (starved t _))

-- Fixed arbiter outside the mutable component: no version can assert ACK
-- without independent support or suppress a valid fallback at W.
def shield (n D f W : Nat) (L : Delays) (candidate : Policy) : Policy :=
  fun t z => rule n D f L t t z && (candidate t z || decide (W≤t))

theorem shieldCausal {n : Nat} (D f W : Nat) (L : Delays) {p : Policy}
    (h : Causal n p) : Causal n (shield n D f W L p) := by
  intro t a b e
  unfold shield
  rw [ruleCausal n D f L t t a b e,h _ _ _ e]

theorem shieldWorks {n D f g W : Nat} {L : Delays} (cap : f+g+1≤K n D W L)
    (candidate : Policy) (w : World) (h : Allowed n D f g L w) :
    Meets (shield n D f W L candidate) W w := by
  constructor
  · intro t a
    exact ruleSound n D f g L t w h t ((Bool.and_eq_true _ _).mp a).1
  intro c
  refine ⟨W,by omega,?_⟩
  exact (Bool.and_eq_true _ _).mpr ⟨ruleProgress cap h c (by omega),by simp⟩

theorem noShield :
    ¬Sound 3 4 1 1 mixed (fun _ _ => true) := by
  intro h
  exact neverClear 4 0 (h _ (genuineAllowed (hiddenLegal 4) 3 1 1 mixed) 0 rfl)
end Upgrade
