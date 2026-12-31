import Reserve
namespace TransientCases
open Transient Reserve

-- Each mode can continuously perform a useful, fully accounted operation.
-- At the common initial state each of the two static checks has K=0.
def static (i x : Bool) (a b : Nat) (y : Bool) :=
  way i x a b y ∨ (x=y ∧ a=1 ∧ b=1)

def anyMode (x : Bool) (a b : Nat) (y : Bool) := ∃ i, static i x a b y

theorem useful (i x : Bool) : Run (static i) x x 1 1 1 :=
  one (.inr ⟨rfl,rfl,rfl⟩)

theorem zero (i : Bool) : Bounded (static i) false 0 := by
  apply (potential ..).mpr
  refine ⟨fun u => if i && u then 1 else 0,by simp,?_⟩
  intro u v a b _ e
  rcases e with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · cases u <;> decide
  · exact Nat.le_refl _

theorem resetCycle : Run anyMode false false 1 0 2 := by
  have up : anyMode false 0 0 true := ⟨false,.inl (by simp [way])⟩
  have down : anyMode true 1 0 false := ⟨true,.inl (by simp [way])⟩
  exact join (one up) (one down)

theorem repetitions (n : Nat) : Run anyMode false false n 0 (2*n) := by
  induction n with
  | zero => exact .nil _ trivial
  | succ n h =>
    rw [Nat.mul_succ]
    exact join h resetCycle

-- Match the duration too. Two idle/no-effect steps per round suffice.
def withWait (x : Bool) (a b : Nat) (y : Bool) :=
  anyMode x a b y ∨ (x=y ∧ a=0 ∧ b=0)

theorem embed {S : Type} {g h : Graph S} {x y : S} {a b n : Nat}
    (incl : ∀ x u v y, g x u v y → h x u v y) (w : Run g x y a b n) :
    Run h x y a b n := by
  induction w with
  | nil => exact .nil _ trivial
  | step _ e _ ih => exact .step trivial (incl _ _ _ _ e) ih

theorem waiting (n : Nat) : Run withWait false false 0 0 n := by
  induction n with
  | zero => exact .nil _ trivial
  | succ n h => exact .step trivial (.inr ⟨rfl,rfl,rfl⟩) h

theorem snapshot (n : Nat) :
    Run withWait false false 0 0 (2*n) ∧ Run withWait false false n 0 (2*n) :=
  ⟨waiting _,embed (fun _ _ _ _ e => .inl e) (repetitions n)⟩

theorem noFixedAllowance : ¬∃ k, Bounded anyMode false k := by
  rintro ⟨k,h⟩
  have bad := h _ _ _ _ (repetitions (k+1))
  omega

-- Recording only at removal gives perfect end-of-cycle counts but
-- leaves an uncovered prefix at the moment the output appears.
def paired (late x : Bool) (a b : Nat) (y : Bool) :=
  y=(!x) ∧ a=(!x).toNat ∧ b=(if late then x.toNat else (!x).toNat)

theorem afterTooLate :
    Run (paired true) false false 1 1 2 ∧
    Bounded (paired true) false 1 ∧ ¬Bounded (paired true) false 0 := by
  have e : paired true false 1 0 true := by simp [paired]
  have g : paired true true 0 1 false := by simp [paired]
  refine ⟨join (one e) (one g),?_,fun h => ?_⟩
  · apply (potential ..).mpr
    refine ⟨fun x => (!x).toNat,Nat.le_refl _,?_⟩
    intro i j a b _ w
    rcases w with ⟨rfl,rfl,rfl⟩
    cases i <;> decide
  have bad := h _ _ _ _ (one e)
  omega

theorem atCommit : Bounded (paired false) false 0 := by
  apply (potential ..).mpr
  refine ⟨fun _ => 0,Nat.le_refl _,?_⟩
  intro x y a b _ e;rcases e with ⟨rfl,rfl,rfl⟩;simp

-- Overcharging is allowed for an upper bound: it is not audit equality.
def noisy (_ : Unit) (a b : Nat) (_ : Unit) := a=0 ∧ b=1
theorem excessReceipt : Bounded noisy () 0 ∧ Run noisy () () 0 1 1 := by
  refine ⟨(potential ..).mpr ⟨fun _ => 0,Nat.le_refl _,?_⟩,one ⟨rfl,rfl⟩⟩
  intro x y a b _ e;rcases e with ⟨rfl,rfl⟩;simp

-- Without a finite state bound, an infinite one-way chain can have
-- arbitrary cumulative undercount although all cycles are balanced.
def chain (x a b y : Nat) := y=x+1 ∧ a=1 ∧ b=0
theorem distance {x y a b n : Nat} (w : Run chain x y a b n) :
    y=x+a ∧ b=0 := by
  induction w with
  | nil => simp
  | step _ e _ ih => unfold chain at e;omega

theorem longer (x n : Nat) : Run chain x (x+n) n 0 n := by
  induction n generalizing x with
  | zero => exact .nil _ trivial
  | succ n h =>
    rw [show x+n.succ=x+1+n by omega]
    have t := Walk.step (p:=fun _ => True) trivial
      (show chain x 1 0 (x+1) from ⟨rfl,rfl,rfl⟩) (h (x+1))
    simpa [Nat.add_comm] using t

theorem acyclic : Balanced chain 0 ∧ ¬∃ k, Bounded chain 0 k := by
  constructor
  · intro x a b n _ w;have h := distance w;omega
  rintro ⟨k,h⟩
  have bad := h _ _ _ _ (longer 0 (k+1))
  omega
end TransientCases
