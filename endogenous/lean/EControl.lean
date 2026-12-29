import EChoice
namespace RCC17.Control
variable {W S A X T : Type}

/- An acceptance rule can itself be part of S. This is a soundness
   contract for all states in scope, not a license to presume it. -/
structure Contract (W S A T : Type) where
  trusted : W → S → Prop
  succeeds : W → S → T → Prop
  admitMove : S → A → Prop
  next : S → A → S
  certified : ∀ w s a, trusted w s → admitMove s a →
    trusted w (next s a) ∧
    (∀ t, succeeds w s t → succeeds w (next s a) t) ∧
    ∃ t, succeeds w (next s a) t ∧ ¬succeeds w s t

def common (v : W → X) (safe : W → A → Prop) :=
  ∀ w, ∃ a, ∀ u, v u=v w → safe u a

theorem choice [Inhabited A] (v : W → X) (safe : W → A → Prop) :
    (∃ f : X → A, ∀ w, safe w (f (v w))) ↔ common v safe := by
  classical
  constructor
  · rintro ⟨f,h⟩ w
    exact ⟨f (v w),fun u e => e ▸ h u⟩
  · intro h
    refine ⟨fun x => if p : ∃ w, v w=x then Classical.choose (h (Classical.choose p)) else default,?_⟩
    intro w
    have q : ∃ u, v u=v w := ⟨w,rfl⟩
    dsimp only
    rw [dif_pos q]
    exact Classical.choose_spec (h (Classical.choose q)) w (Classical.choose_spec q).symm

theorem inductionLaw (c : Contract W S A T) (w : W) (s : Nat → S) (a : Nat → A)
    (seed : c.trusted w (s 0)) (gate : ∀ i, c.admitMove (s i) (a i))
    (update : ∀ i, s (i+1)=c.next (s i) (a i)) :
    (∀ n, c.trusted w (s n)) ∧
    (∀ i n, i≤n → ∀ t, c.succeeds w (s i) t → c.succeeds w (s n) t) ∧
    (∀ i, ∃ t, c.succeeds w (s (i+1)) t ∧ ¬c.succeeds w (s i) t) := by
  have good (n) : c.trusted w (s n) := by
    induction n with
    | zero => exact seed
    | succ i ih => rw [update];exact (c.certified _ _ _ ih (gate i)).1
  refine ⟨good,?_,fun i => by rw [update];exact (c.certified _ _ _ (good i) (gate i)).2.2⟩
  intro i n le t u
  induction n with
  | zero => rwa [show 0=i by omega]
  | succ j ih =>
    by_cases e : i=j+1
    · rwa [←e]
    rw [update]
    exact (c.certified _ _ _ (good j) (gate j)).2.1 _ (ih (by omega))

/- A fixed trusted semantics: program n answers exactly tasks i<n.
   It proposes its own successor and the gate checks the successor index. -/
def counter : Contract Bool Nat Nat Nat where
  trusted _ _ := True
  succeeds _ n i := i<n
  admitMove n m := m=n+1
  next _ m := m
  certified _ n m _ e := by
    subst m
    exact ⟨trivial,fun i h => Nat.lt_succ_of_lt h,n,Nat.lt_succ_self _,Nat.lt_irrefl _⟩

theorem selfUpdate (w : Bool) :
    (∀ n, counter.trusted w n) ∧
    (∀ i n, i≤n → ∀ t, counter.succeeds w i t → counter.succeeds w n t) ∧
    (∀ i, ∃ t, counter.succeeds w (i+1) t ∧ ¬counter.succeeds w i t) :=
  inductionLaw counter w id Nat.succ trivial (fun _ => rfl) (fun _ => rfl)

theorem saturation (bound : Nat) (rank : Nat → Nat)
    (cap : ∀ n, rank n ≤ bound) : ¬∀ n, rank n < rank (n+1) := by
  intro more
  have h (i) : i≤rank i := by
    induction i with
    | zero => omega
    | succ n ih => exact Nat.lt_of_le_of_lt ih (more n)
  exact Nat.not_succ_le_self _ (Nat.le_trans (h (bound+1)) (cap _))

/- Changed target, not new knowledge about the old state. -/
theorem intervention :
    (¬ common (fun _ : Bool => ()) (fun w a => a=w)) ∧
    common (fun _ : Bool => ()) (fun _ a => a=true) := by
  constructor
  · intro h
    obtain ⟨a,t⟩ := h false
    exact Bool.false_ne_true ((t false rfl).symm.trans (t true rfl))
  · exact fun _ => ⟨true,fun _ _ => rfl⟩
end RCC17.Control

#print axioms RCC17.Control.choice
#print axioms RCC17.Control.inductionLaw
#print axioms RCC17.Control.selfUpdate
#print axioms RCC17.Control.saturation
#print axioms RCC17.Control.intervention
