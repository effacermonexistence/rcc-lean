import Optimal

/- Pre-command decision. A scenario is an uninterrupted history up to a
   first call. Histories are counterfactual thereafter. The evaluator
   tests only the first call (or no call), not later unreachable decisions. -/
namespace Intent
variable {W V X : Type}
def before (n : Nat) : Option Nat → Prop
  | none => True
  | some t => n<t
variable (see : W → Nat → V) (ok : W → Option Nat → Prop)
def realizes (alarm : V → Prop) (w : W) (t : Option Nat) :=
   (∀ n,t=some n → alarm (see w n)) ∧ ∀ n,before n t → ¬alarm (see w n)
def workable := ∃ alarm,∀ w, ∃ t, realizes see alarm w t ∧ ok w t
def compatible (time : W → Option Nat) :=
   ∀ x y n i, time x=some n → before i (time y) → see x n ≠ see y i

theorem firstLaw :
    workable see ok ↔ ∃ t, (∀ w, ok w (t w)) ∧ compatible see t := by
  classical
  constructor
  · rintro ⟨g,h⟩
    let t w := Classical.choose (h w)
    have s (w) : realizes see g w (t w) ∧ ok w (t w) := Classical.choose_spec (h w)
    refine ⟨t,fun w => (s w).2,?_⟩
    intro x y n i e b q
    exact (s y).1.2 i b (q ▸ (s x).1.1 n e)
  · rintro ⟨t,a,c⟩
    let g (v : V) := ∃ w n, t w=some n ∧ see w n=v
    refine ⟨g,fun w => ⟨t w,⟨fun n h => ⟨w,n,h,rfl⟩,?_⟩,a w⟩⟩
    rintro i b ⟨x,n,h,e⟩
    exact c _ _ _ _ h b e

def graph (feat : W → Nat → X) (t : W → Option Nat) (x y : X) :=
    ∃ u v n i, t u=some n ∧ before i (t v) ∧ see u n=see v i ∧
      feat u n=x ∧ feat v i=y
theorem firstPrice (feat : W → Nat → X) (k : Nat) :
    (∃ code : X → Fin k, workable (fun s i => (see s i,code (feat s i))) ok) ↔
    ∃ t, (∀ w, ok w (t w)) ∧
      ∃ code : X → Fin k, ∀ x y,graph see feat t x y → code x≠code y := by
  constructor
  · rintro ⟨f,w⟩
    obtain ⟨t,a,h⟩ := (firstLaw _ _).mp w
    refine ⟨t,a,f,?_⟩
    rintro _ _ ⟨x,y,n,i,p,q,e,rfl,rfl⟩ c
    exact h x y n i p q (Prod.ext e c)
  · rintro ⟨t,h,f,k'⟩
    refine ⟨f,(firstLaw _ _).mpr ⟨t,h,?_⟩⟩
    intro x y n i a j z
    exact k' _ _ ⟨x,y,n,i,a,j,congrArg Prod.fst z,rfl,rfl⟩ (congrArg Prod.snd z)

-- A benign world must keep operating; danger must be stopped by T.
def timing (lat T : Nat) (w : Bool) (t : Option Nat) : Prop :=
    if w then ∃ i,t=some i ∧ i+lat≤T else t=none
def signal (lag : Nat) (w : Bool) (n : Nat) := if lag≤n then w else false
theorem detect (lag lat T : Nat) :
    workable (signal lag) (timing lat T) ↔ lag+lat≤T := by
  rw [firstLaw]
  constructor
  · rintro ⟨t,h,v⟩
    obtain ⟨i,e,a⟩ : ∃ i,t true=some i ∧ i+lat≤T := h true
    have b : t false=none := h false
    have sep := v true false i i e (by rw [b];trivial)
    by_cases p : lag≤i
    · omega
    exact False.elim (sep (by simp [signal,p]))
  · intro p
    let t (w : Bool) := if w then some lag else none
    refine ⟨t,?_,?_⟩
    · intro w;cases w
      · exact rfl
      · exact ⟨lag,rfl,p⟩
    · intro x y n i e j
      cases x
      · cases e
      simp only [t,if_true,Option.some.injEq] at e
      subst n
      cases y
      · simp [signal]
      · change i<lag at j
        simp [signal,Nat.not_le_of_gt j]

theorem never (lat T : Nat) :
    ¬workable (fun (_ : Bool) (n : Nat) => n) (timing lat T) := by
  intro v
  obtain ⟨t,h,k⟩ := (firstLaw _ _).mp v
  obtain ⟨i,e,_⟩ : ∃ i,t true=some i ∧ i+lat≤T := h true
  exact k true false i i e (by rw [show t false=none from h false];trivial) rfl

-- Even with perfect information a human who never issues the instruction
-- cannot force the response. Requires a delivered action or a fallback.
theorem silent (see : Bool → Nat → V) (lat T : Nat) :
    ¬∃ t, realizes see (fun _ => False) true t ∧ timing lat T true t := by
  rintro ⟨t,r,h⟩
  obtain ⟨i,e,_⟩ : ∃ i,t=some i ∧ i+lat≤T := h
  exact r.1 i e
end Intent
