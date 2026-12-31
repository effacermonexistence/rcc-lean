import Inside
/- Safety game. Nondeterminism is demonic: every physical outcome counts.
The gate is stationary on the declared observation and the current proposal.
Include memory/history in the state and observation if the gate needs it. -/
namespace EnvelopeGame
variable {X O R A E : Type}

structure Plant (X O R A E : Type) where
  start : X → Prop
  see : X → O
  step : X → R → A → E → X → Prop
  legal : X → R → E → X → Prop

abbrev Gate (O R A : Type) := O → R → A
variable (P : Plant X O R A E)

inductive Reach (p : Gate O R A) : X → Prop
  | base {x} : P.start x → Reach p x
  | move {x r e y} : Reach p x → P.step x r (p (P.see x) r) e y → Reach p y

def Safe (p : Gate O R A) : Prop :=
  (∃ x, P.start x) ∧ ∀ x, Reach P p x → ∀ r,
    (∃ e y, P.step x r (p (P.see x) r) e y) ∧
    ∀ e y, P.step x r (p (P.see x) r) e y → P.legal x r e y

-- One control must work across the entire reachable observation fiber.
def Works (Xok : X → Prop) (o : O) (r : R) (a : A) : Prop :=
  ∀ x, Xok x → P.see x=o →
    (∃ e y, P.step x r a e y) ∧
    ∀ e y, P.step x r a e y → P.legal x r e y ∧ Xok y

structure Certificate (Xok : X → Prop) : Prop where
  inhabited : ∃ x, P.start x
  contains : ∀ x, P.start x → Xok x
  common : ∀ o r, ∃ a, Works P Xok o r a

theorem covered {J : X → Prop} (cert : Certificate P J)
    (p : Gate O R A) (h : ∀ o r, Works P J o r (p o r))
    {x : X} (k : Reach P p x) : J x := by
  induction k with
  | base b => exact cert.contains _ b
  | move _ s ih => exact ((h _ _ _ ih rfl).2 _ _ s).2

theorem realize {J : X → Prop} (cert : Certificate P J)
    (p : Gate O R A) (h : ∀ o r, Works P J o r (p o r)) : Safe P p := by
  refine ⟨cert.inhabited,?_⟩
  intro x k r
  obtain ⟨a,b⟩ := h (P.see x) r x (covered P cert p h k) rfl
  exact ⟨a,fun e y s => (b e y s).1⟩

theorem fromSafe {p : Gate O R A} (h : Safe P p) : Certificate P (Reach P p) := by
  refine ⟨h.1,fun _ s => .base s,?_⟩
  intro o r
  refine ⟨p o r,?_⟩
  rintro x k eq
  subst o
  obtain ⟨a,b⟩ := h.2 x k r
  exact ⟨a,fun e y s => ⟨b e y s,.move k s⟩⟩

theorem exactControl : (∃ p, Safe P p) ↔ ∃ J, Certificate P J := by
  constructor
  · rintro ⟨p,h⟩;exact ⟨_,fromSafe P h⟩
  rintro ⟨J,h⟩
  exact ⟨_,realize P h (fun o r => Classical.choose (h.common o r))
    (fun o r => Classical.choose_spec (h.common o r))⟩

-- Even the enforcement mechanism may change at every step if all possible
-- versions preserve the same relation, including in-flight migrations.
def compatible (J : X → Prop) (p : Gate O R A) :=
  ∀ o r, Works P J o r (p o r)

theorem switching {J : X → Prop} (w : Certificate P J)
    (p : Nat → Gate O R A) (ok : ∀ t, compatible P J (p t))
    (states : Nat → X) (req : Nat → R) (act : Nat → E)
    (init : P.start (states 0))
    (path : ∀ t, P.step (states t) (req t) (p t (P.see (states t)) (req t))
      (act t) (states (t+1))) (t : Nat) :
    J (states t) ∧ P.legal (states t) (req t) (act t) (states (t+1)) := by
  have stable : ∀ k, J (states k) := by
    intro k
    induction k with
    | zero => exact w.contains _ init
    | succ k ih => exact ((ok k _ _ _ ih rfl).2 _ _ (path k)).2
  exact ⟨stable t,((ok t _ _ _ (stable t) rfl).2 _ _ (path t)).1⟩

theorem uncontrollable {x : X} {r : R} (init : P.start x)
    (bad : ∀ a, ∃ e y, P.step x r a e y ∧ ¬P.legal x r e y) :
    ¬∃ p, Safe P p := by
  rintro ⟨p,h⟩
  obtain ⟨e,y,s,v⟩ := bad (p (P.see x) r)
  exact v ((h.2 x (.base init) r).2 e y s)

-- General self-certification: the object being certified is existence of
-- a safe gate, not whether the sampled execution happened to look benign.
theorem insideIff {W I : Type} (family : W → Plant X O R A E) (seen : W → I) :
    (∃ test : I → Bool, ∀ v, test (seen v)=true ↔ ∃ p, Safe (family v) p) ↔
    Inside.Pure seen (fun v => ∃ J, Certificate (family v) J) := by
  rw [Inside.exactIff]
  simp only [Inside.Pure,exactControl]

-- Fixed interface: a quiet trace is possible both with and without an
-- uncontrolled writer. In the second model no action can exclude a bad write.
def twin (loose : Bool) : Plant Unit Unit Unit Bool Bool where
  start _ := True
  see _ := ()
  step _ _ _ e _ := (e=false ∨ loose=true)
  legal _ _ e _ := e=false

theorem twinsQuiet (b : Bool) (a : Bool) : (twin b).step () () a false () := Or.inl rfl
theorem twinsSafe : ∃ p, Safe (twin false) p := by
  refine ⟨fun _ _ => false,⟨(),trivial⟩,?_⟩
  intro x _ r
  exact ⟨⟨false,(),Or.inl rfl⟩,by simp [twin]⟩
theorem twinsBad : ¬∃ p, Safe (twin true) p :=
  uncontrollable (twin true) (x:=()) (r:=()) trivial
    (fun _ => ⟨true,(),Or.inr rfl,by simp [twin]⟩)

theorem noSelfStamp {M : Type} (step : Nat → Unit → M → M) (seed : Unit → M)
    (audit : (Nat → M) → Bool)
    (sound : ∀ b, audit (Inside.update step seed () )=true → ∃ p, Safe (twin b) p) :
    audit (Inside.update step seed ())=false :=
  Inside.noInternalSeal (see:=fun _ : Bool => ()) (good:=fun b => ∃ p, Safe (twin b) p)
    (x:=false) (y:=true) rfl twinsBad step seed audit sound
end EnvelopeGame
