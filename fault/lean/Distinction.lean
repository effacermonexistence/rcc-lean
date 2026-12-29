import Profile
namespace DriftGuard.Continuation
variable {I : Type} (is : List I)
abbrev Worlds (I : Type) := Vec I → Prop
def permits (P : Worlds I) (A : Mask I) (k : Nat) := ∀ x,P x → mass A x is ≤ k
def dominates (P Q : Worlds I) :=
  ∀ A k,permits is Q A k → permits is P A k
def shift (P : Worlds I) (e : Pulse is) : Worlds I :=
  fun y => ∃ x,P x ∧ e.after x=y
def follow (P : Worlds I) : List (Pulse is) → Worlds I
  | [] => P
  | e::t => follow (shift is P e) t
def bounded (P : Worlds I) := ∃ k,permits is P all k
def tests (P Q : Worlds I) :=
  ∀ t k,permits is (follow is Q t) all k → permits is (follow is P t) all k

theorem step {P Q} (a : dominates is P Q) (n : ∃ x,Q x) (e : Pulse is) :
    dominates is (shift is P e) (shift is Q e) := by
  rintro A k ok _ ⟨x,h,rfl⟩
  apply (e.exactTest _ _ _).mpr
  intro B m
  have v : permits is Q (e.route.back B) (k+mass B e.repair is-mass B e.fresh is) := by
    intro y l
    have := (e.exactTest A y k).mp (ok _ ⟨y,l,rfl⟩) B m
    omega
  have b := a _ _ v _ h
  -- The additive term itself may exceed k. The empty world set is
  -- handled separately by the nonempty premise in the final form.
  have r : mass B e.fresh is ≤ k+mass B e.repair is := by
    obtain ⟨y,l⟩ := n
    have := (e.exactTest A y k).mp (ok _ ⟨y,l,rfl⟩) B m
    omega
  omega

theorem forward {P Q} (a : dominates is P Q) (n : ∃ x,Q x) :
    tests is P Q := by
  intro t
  induction t generalizing P Q with
  | nil => exact fun _ => a all _
  | cons e t ih =>
    obtain ⟨x,b⟩ := n
    exact ih (step is a ⟨x,b⟩ e) ⟨_,x,b,rfl⟩

def isolate (A : Mask I) (K : Nat) : Pulse is :=
  ⟨stay _,nilV,fun i => if A i then 0 else K⟩
theorem project (A : Mask I) (x : Vec I) (k : Nat) (h : mass all x is≤k) :
    mass all ((isolate is A k).after x) is=mass A x is := by
  induction is with
  | nil => rfl
  | cons i t ih =>
    have r : x i+mass all x t≤k := h
    have z := ih (by omega)
    change (x i+0-(if A i then 0 else k))+
      mass all ((isolate t A k).after x) t = (if A i then x i else 0)+mass A x t
    rw [z];cases A i <;> simp <;> omega

theorem backward {P Q} (a : tests is P Q) (u : bounded is P) (v : bounded is Q) :
    dominates is P Q := by
  obtain ⟨i,h⟩ := u
  obtain ⟨j,l⟩ := v
  intro A k b x y
  have q : permits is (follow is Q [isolate is A (i+j)]) all k := by
    rintro _ ⟨z,r,rfl⟩
    rw [project _ _ _ _ (Nat.le_trans (l _ r) (Nat.le_add_left _ _))]
    exact b _ r
  have t := a _ _ q _ ⟨x,y,rfl⟩
  rw [project _ _ _ _ (Nat.le_trans (h _ y) (Nat.le_add_right _ _))] at t
  exact t
theorem equivalence {P Q} (u : bounded is P) (v : bounded is Q) (n : ∃ x,Q x) :
    dominates is P Q ↔ tests is P Q :=
  ⟨fun w => forward is w n,fun z => backward is z u v⟩
end DriftGuard.Continuation
