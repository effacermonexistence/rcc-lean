import PriceThree
import Joint
namespace Combine
open ReadGame Blueprint Causal Actuation
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
-- Act first, then classify the resulting latch state. ALL final worlds
-- with a matching label are possible. The reader is given the feedback
-- history, not the latch value. No queries during actuation in this model.
def diagnoses (s : List I) (b h m n : Nat) :=
  ∃ (p : Policy) (q : List Bool → Tree I (Option Y) Bool), legal p ∧
  ∀ z, z.length=n →
    fits (reader C b) (q z) (Rounds.initial W h) m (stock s) ∧
    ∀ B : Mobile.Row, B.length≤2 → ∀ y, Latch B 1 (run p z) false y →
    ∀ l a, Lands (reader C b) (q z) (Rounds.initial W h) l a →
    ∀ w, l.1 w≤b → C.value w=y → y=a

theorem tree (s : List I) (b h m n : Nat) (pos : 0<n) :
    diagnoses C s b h m n ↔ 4≤n ∨ ∃ q, Rounds.certified C s b h m q := by
  classical
  constructor
  · rintro ⟨p,q,g,t⟩
    by_cases u : ∃ q, Rounds.certified C s b h m q
    · exact .inr u
    left
    apply (exactTime n).mp
    refine ⟨p,g,?_⟩
    intro z e B k y l
    cases y with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨j,d⟩ := t z e
      apply u
      refine ⟨q z,j,?_⟩
      intro f a i w r
      cases v : C.value w with
      | false => exact d B k false l f a i w r v
      | true => exact d [] (by decide) true (Joint.succeeds p g z (by omega)) f a i w r v
  · rintro (l|⟨q,f,t⟩)
    · obtain ⟨p,g,k⟩ := (exactTime n).mpr l
      refine ⟨p,fun _ => .leaf true,g,fun z e => ⟨trivial,?_⟩⟩
      intro B u y r f a i w _ _
      cases i
      exact k z e B u y r
    · exact ⟨plan,fun _ => q,upper.1,fun _ _ =>
        ⟨f,fun _ _ _ _ l a j w r eq => eq.symm.trans (t l a j w r)⟩⟩

theorem frontier (s : List I) (b h m n : Nat) (pos : 0<n) (nd : s.Nodup) :
    diagnoses C s b h m n ↔ 4≤n ∨ can C s b h m := by
  rw [tree C s b h m n pos]
  have t := (Blueprint.semantics (reader C b) m (Rounds.initial W h) (stock s)).trans
    (Blueprint.compile C b m h _ s nd).symm
  exact or_congr Iff.rfl t

open Inverse Triangular Depth
theorem all (s : List I) (b h : Nat) (nd : s.Nodup) (sp : dispersed C s) (ne : nontrivial C) :
    ∃ R, leastFee C s b h R ∧ R≤b+1 ∧ ∀ m n, 0<n →
      (diagnoses C s b h m n ↔ 4≤n ∨ enough C s b h ∧ 2*b+h+1+R≤m) := by
  obtain ⟨R,l,r,e⟩ := globalLaw C sp ne b h
  exact ⟨R,l,r,fun m n pos => (frontier C s b h m n pos nd).trans (or_congr Iff.rfl (e m))⟩

-- Read first, then enforce. The set of surviving worlds determines
-- a common physical schedule, not necessarily a unique world label.
variable (fail : W → Mobile.Row) (f : Nat) (menu : Mobile.Log → Prop)
def applies (n : Nat) (w : W) (xs : Mobile.Log) :=
  menu xs ∧ xs.length≤n ∧ ∀ y, Latch (fail w) f xs false y → y=true

def permits (n : Nat) (w : W) (xs : Mobile.Log) :=
  menu xs ∧ xs.length≤n ∧ ∃ r ∈ xs, f < (Mobile.outside r (fail w)).length


theorem perWorld (n : Nat) (w : W) (xs : Mobile.Log) :
    applies fail f menu n w xs ↔ permits fail f menu n w xs := by
  unfold applies permits
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  constructor
  · intro a
    apply Classical.byContradiction
    intro bad
    have t : Mobile.fits (fail w) f xs := fun r h => (Mobile.residual ..).mpr
      (Nat.le_of_not_gt (fun l => bad ⟨r,h,l⟩))
    exact Bool.false_ne_true (a _ ((Causal.fails ..).mpr t))
  · rintro ⟨r,h,l⟩ (_|_) t
    · exact False.elim (Nat.not_le_of_gt l ((Mobile.residual ..).mp (((Causal.fails ..).mp t) r h)))
    · rfl

theorem readFirst (b h m n : Nat) (s : List I) :
    realizes (actions C (applies fail f menu n) b) (Rounds.initial W h) m (stock s) ↔
    Blueprint.win (actions C (permits fail f menu n) b) m (Rounds.initial W h) (stock s) := by
  have eq : applies fail f menu n = permits fail f menu n :=
    funext (fun w => funext (fun xs => propext (perWorld fail f menu n w xs)))
  rw [eq,Blueprint.semantics]
end Combine
