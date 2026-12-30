import Reality
namespace Boundary
open Reality
-- None is an intact world. Some n permits an extra physical event at version n.
-- The displayed approval bit is always true.
def delayed : Plant (Option Nat) Nat Nat Bool Bool where
  initial := fun _ s => s = 0
  view := fun _ n => n
  step := fun w n _ bad t => t = n+1 ∧ (bad = true → w = some n)
  permit := fun _ _ bad _ => bad = false

theorem allVersions (f : Nat → Bool) (w : Option Nat) (n : Nat) : Reach delayed f w n := by
  induction n with
  | zero => exact .root rfl
  | succ n ih => exact .next (e := false) ih ⟨rfl,by simp⟩

theorem delayedIff (f : Nat → Bool) (w : Option Nat) :
    Safe delayed f w ↔ w = none := by
  constructor
  · intro h
    cases w with
    | none => rfl
    | some n => exact Bool.noConfusion (show true = false from
        h n (allVersions f _ _) true (n+1) ⟨rfl,fun _ => rfl⟩)
  · rintro rfl s _ e t u
    cases e with
    | false => rfl
    | true => exact Option.noConfusion (u.2 rfl)

def inspect (k : Nat) (w : Option Nat) : Nat → Bool → Bool → Nat → Prop :=
  fun n a b t => n < k ∧ delayed.step w n a b t

theorem sameTests (k : Nat) : inspect k none = inspect k (some k) := by
  funext n a b t
  apply propext
  simp [inspect, delayed]
  by_cases h : n < k
  · simp [h, Nat.ne_of_gt h]
  · simp [h]

theorem noFiniteAudit (k : Nat) (f : Nat → Bool) :
    ¬ ∃ j : (Nat → Bool → Bool → Nat → Prop) → Prop, ∀ w, j (inspect k w) ↔ Safe delayed f w := by
  intro q
  have e := (auditIff _ _).mp q none (some k) (sameTests k)
  have h := (delayedIff f _).mp (e.mp ((delayedIff f _).mpr rfl))
  contradiction

theorem everyFiniteTestPasses (f : Nat → Bool) (k : Nat) :
    ∃ w, inspect k w = inspect k none ∧ ¬ Safe delayed f w :=
  ⟨some k,(sameTests k).symm,fun h => Option.noConfusion ((delayedIff f _).mp h)⟩

theorem fakeLog (f : Nat → Bool) (n : Nat) :
    delayed.step (some n) n (f n) true (n+1) ∧
    ¬ delayed.permit (some n) n true (n+1) :=
  ⟨⟨rfl,fun _ => rfl⟩, by intro h; exact Bool.noConfusion (show true = false from h)⟩

-- Hidden mode sets the required protective action. Any wrong choice
-- admits a prohibited event. Every action admits an ordinary successor.
def guard (showMode : Bool) : Plant Bool Nat (Nat × Bool) Bool Bool where
  initial := fun _ n => n = 0
  view := fun w n => (n,showMode && w)
  step := fun w n a bad t => t = n+1 ∧ (bad = true → a ≠ w)
  permit := fun _ _ bad _ => bad = false

theorem individual (m w : Bool) : Safe (guard m) (fun _ => w) w := by
  intro s _ e t r
  cases e with
  | false => rfl
  | true => exact False.elim (r.2 rfl rfl)

theorem blind : ¬ ∃ f, ∀ w, Safe (guard false) f w := by
  rintro ⟨f,h⟩
  let w := !(f (0,false))
  have ne : f (0,false) ≠ w := by unfold w; cases f (0,false) <;> decide
  exact Bool.noConfusion (show true = false from h w 0 (.root rfl) true 1 ⟨rfl,fun _ => ne⟩)

theorem informed : ∃ f, ∀ w, Safe (guard true) f w ∧ Live (guard true) f w := by
  refine ⟨Prod.snd, fun w => ⟨?_,fun s _ => ⟨false,s+1,rfl,by simp⟩⟩⟩
  intro s _ e t r
  cases e with
  | false => rfl
  | true => exact False.elim (r.2 rfl rfl)

-- Every controller action admits a bad successor at a reachable location.
theorem overrideImpossible {W S V A E : Type} (p : Plant W S V A E) (w : W)
    (unavoidable : ∀ f, ∃ s, Reach p f w s ∧
      ∀ a, ∃ e t, p.step w s a e t ∧ ¬p.permit w s e t) :
    ¬∃ f, Safe p f w := by
  rintro ⟨f,h⟩
  obtain ⟨s,r,q⟩ := unavoidable f
  obtain ⟨e,t,u,b⟩ := q (f (p.view w s))
  exact b (h s r e t u)

-- An auditor gets the entire visible trace (version, action, approval).
-- The physical event is hidden. Both worlds admit infinite runs even
-- when the auditor chooses the same arbitrary sequence of challenges.
def runs (w : Option Nat) (f bad : Nat → Bool) :=
  ∀ n, delayed.step w n (f n) (bad n) (n+1)
def visible (w : Option Nat) (log : Nat → Nat × Bool × Bool) :=
  ∃ f bad, runs w f bad ∧ ∀ n, log n = (n,f n,true)

theorem traceEqual (x y : Option Nat) : visible x = visible y := by
  have incl : ∀ a b l, visible a l → visible b l := by
    rintro a b l ⟨f,_,_,h⟩
    exact ⟨f,fun _ => false,fun _ => ⟨rfl,by simp⟩,h⟩
  funext l
  exact propext ⟨incl x y l,incl y x l⟩

theorem badRun (f : Nat → Bool) (k : Nat) :
    ∃ b, runs (some k) f b ∧ b k = true := by
  refine ⟨fun n => decide (k=n),fun n => ⟨rfl,?_⟩,by simp⟩
  simp

theorem noLogAudit (f : Nat → Bool) :
    ¬∃ j : ((Nat → Nat × Bool × Bool) → Prop) → Prop, ∀ w, j (visible w) ↔ Safe delayed f w := by
  intro q
  have e := (auditIff _ _).mp q none (some 0) (traceEqual _ _)
  exact Option.noConfusion ((delayedIff f _).mp (e.mp ((delayedIff f _).mpr rfl)))
end Boundary
