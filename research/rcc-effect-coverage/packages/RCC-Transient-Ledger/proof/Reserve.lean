import ShortTrace
namespace Reserve
open Transient ShortTrace
variable {S : Type} {g : Graph S} {r x y : S} {k N : Nat}

-- No quantification over arbitrarily long continuations in this predicate:
-- at an already reachable start, compare the prefix maxima at two depths.
def Stable (g : Graph S) (r : S) (N : Nat) :=
  ∀ x, Reach g r x → ∀ k, Short g x k N → Short g x k (N+1)

theorem follows (finite : List S) (cover : ∀ v, v∈finite)
    (b : Bounded g r k) : Stable g r finite.length := by
  intro x hx c sh y a d n w _
  obtain ⟨u,v,m,p⟩ := hx
  have start : Bounded g x (k+v) := by
    intro z e f i suffix
    have t := b z _ _ _ (join p suffix)
    omega
  exact ((ShortTrace.exact _ _ finite cover c).mpr
    ⟨required _ _ _ start,sh⟩) _ _ _ _ w

theorem propagate (stop : Stable g r N) (pos : 0<N) (x : S)
    (p : Reach g r x) (c : Nat) (w : Short g x c N) : Bounded g x c := by
  intro z u v j path
  induction path generalizing c with
  | nil => omega
  | @step x y z a b e f n _ edge tail ih =>
    have win := stop x p c w
    have first := win _ _ _ _ (one edge) (by omega)
    have after : Short g y (c+b-a) N := by
      intro w a' b' i rest lt
      have h := win _ _ _ _ (.step trivial edge rest) (by omega)
      omega
    have s := ih (reachStep p edge) _ after
    omega

theorem cutoff (finite : List S) (cover : ∀ v, v∈finite) :
    Bounded g r k ↔ Short g r k finite.length ∧ Stable g r finite.length := by
  constructor
  · intro b;exact ⟨fun z u v n path _ => b z u v n path,follows finite cover b⟩
  rintro ⟨s,h⟩
  have pos : 0<finite.length := by
    have m := cover r
    cases finite <;> simp_all
  exact propagate h pos r (atRoot _ _) k s

-- Concrete failure of checking stability only at the root.
-- One counted advance pays for THREE later repetitions, not all of them.
def delayed (x : Bool) (a b : Nat) (y : Bool) :=
  y=true ∧ if x then a=1 ∧ b=0 else a=0 ∧ b=3

theorem later {x y : Bool} {n a b : Nat} (w : Run delayed x y a b n) : a≤n :=
  by
    have h := size w 1 (by
      intro i j u v e
      unfold delayed at e
      cases i <;> simp at e <;> omega)
    simpa using h

theorem rootOnlyFails :
    Short delayed false 0 3 ∧ ¬∃ k, Bounded delayed false k := by
  constructor
  · intro y a b n path lt
    cases path with
    | nil => simp
    | step _ e t =>
      simp [delayed] at e
      have := later t
      omega
  rintro ⟨k,c⟩
  have enter : delayed false 0 3 true := by simp [delayed]
  have loop : delayed true 1 0 true := by simp [delayed]
  have f := required _ _ _ c true _ _ _ (reachStep (atRoot _ _) enter) (one loop)
  omega

-- The same step inventory in a larger union can acquire cycles that
-- no individual version possessed. The state persists across changes.
def way (i : Bool) (x : Bool) (a b : Nat) (y : Bool) :=
  x=i ∧ y=(!i) ∧ a=i.toNat ∧ b=0
def mix (x : Bool) (a b : Nat) (y : Bool) := ∃ i, way i x a b y

theorem individually (i x : Bool) : Bounded (way i) x 1 := by
  apply (potential ..).mpr
  refine ⟨fun u => if u=i then 1 else 0,by dsimp;split <;> omega,?_⟩
  intro u v a b _ e
  rcases e with ⟨rfl,rfl,rfl,rfl⟩
  cases u <;> decide

theorem unsafeSwitch : ¬∃ k, Bounded mix false k := by
  rintro ⟨k,c⟩
  have e : mix false 0 0 true := ⟨false,by simp [way]⟩
  have f : mix true 1 0 false := ⟨true,by simp [way]⟩
  have v := required _ _ _ c false _ _ _ (atRoot _ _) (join (one e) (one f))
  omega

-- Arbitrary hidden mode choice per edge is allowed here. If the
-- scheduler restricts changes, its state belongs in S instead.
theorem common {I : Type} (gs : I → Graph S) (r : S) (k : Nat) :
    Bounded (fun x u v y => ∃ i, gs i x u v y) r k ↔
    ∃ f : S → Nat, f r≤k ∧ ∀ i x y u v,
      Reach (fun x u v y => ∃ j, gs j x u v y) r x →
      gs i x u v y → u+f y≤v+f x := by
  rw [potential]
  constructor
  · rintro ⟨f,a,b⟩
    exact ⟨f,a,fun i x y u v reach h => b x y u v reach ⟨i,h⟩⟩
  rintro ⟨f,a,b⟩
  exact ⟨f,a,fun x y u v reach ⟨i,h⟩ => b i x y u v reach h⟩
end Reserve
