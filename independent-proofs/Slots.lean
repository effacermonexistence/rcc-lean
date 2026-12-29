import Deadline
import RCCRounds
/- New transcript slots for different verdicts must be disjoint.
Only the elementary Fin injection lemma from the old study is needed here. -/
namespace RCC14.Slots
open RCC14.Deadline

def d (a b : Nat) (x : Fin a) (y : Fin b) : Fin (a*b) :=
  ⟨x.val*b+y.val,by
    have h := Nat.mul_le_mul_right b (show x.val+1 ≤ a by omega)
    rw [Nat.succ_mul] at h
    omega⟩

theorem dInj {a b : Nat} {x z : Fin a} {y w : Fin b}
    (e : d a b x y = d a b z w) : x = z ∧ y = w := by
  have h := congrArg Fin.val e
  dsimp [d] at h
  have aux (i j : Fin a) (l : i.val < j.val) : i.val*b+b ≤ j.val*b := by
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ l
  have e1 : x.val = z.val := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_lt fun l => by have := aux _ _ l;omega
    · exact Nat.le_of_not_lt fun l => by have := aux _ _ l;omega
  rw [e1] at h
  exact ⟨Fin.ext e1,Fin.ext (by omega)⟩

def Slots (fan : Nat → Nat) (t h u : Nat) : Prop :=
  match h with
  | 0 => Nonempty (Fin u)
  | n+1 => ∃ (v : Fin (fan t) → Nat) (route : (i : Fin (fan t)) → Fin (v i) → Fin (2*u)),
    (∀ i j x y, route i x = route j y → i = j ∧ x.val = y.val) ∧
    ∀ i, Slots fan (t+1) n (v i)

theorem optimal (fan : Nat → Nat) (t h u : Nat) :
    Slots fan t h u ↔ cost fan t h ≤ u := by
  induction h generalizing t u with
  | zero =>
    rw [Slots, cost]
    exact ⟨fun ⟨i⟩ => by have := i.isLt;omega,fun e => ⟨⟨0,e⟩⟩⟩
  | succ n ih =>
    rw [Slots,cost]
    let w := cost fan (t+1) n
    change _ ↔ (fan t * w + 1)/2 ≤ u
    constructor
    · rintro ⟨v,f,inj,children⟩
      have l (i) : w ≤ v i := (ih _ _).mp (children i)
      by_cases zero : w = 0
      · simp [zero]
      have pos : w > 0 := by omega
      let ix (x : Fin (fan t*w)) : Fin (fan t) :=
        ⟨x.val / w, (Nat.div_lt_iff_lt_mul pos).mpr x.isLt⟩
      let jx (x : Fin (fan t*w)) : Fin (v (ix x)) :=
        ⟨x.val % w, Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) (l _)⟩
      have sz := RCC.Battery.injectionSize (2*u) _ (fun x => f (ix x) (jx x)) (by
        intro x y eq
        obtain ⟨a,b⟩ := inj _ _ _ _ eq
        have q := congrArg Fin.val a
        dsimp [ix] at q
        dsimp [jx] at b
        apply Fin.ext
        exact (Nat.div_add_mod x.val w).symm.trans (by rw [q,b,Nat.div_add_mod]))
      omega
    · intro bound
      have sz : fan t * w ≤ 2*u := by omega
      refine ⟨fun _ => w, fun i j => Fin.castLE sz (d _ _ i j), ?_,
        fun _ => (ih _ _).mpr (Nat.le_refl w)⟩
      intro i j x y eq
      obtain ⟨p,q⟩ := dInj (x:=i) (z:=j) (y:=x) (w:=y) (Fin.ext (congrArg (@Fin.val (2*u)) eq))
      exact ⟨p,congrArg Fin.val q⟩

theorem fixedBudgetImpossible (K : Nat) :
    ∃ h, (∀ t, population oddFan t ≤ 2^t) ∧ ¬ Slots oddFan 0 h K := by
  obtain ⟨h,a,b⟩ := anyFixedAdviceFails K
  exact ⟨h,a,fun e => b ((exactBudget _ _ _ _).mpr ((optimal _ _ _ _).mp e))⟩

end RCC14.Slots

#print axioms RCC14.Slots.dInj
#print axioms RCC14.Slots.optimal
#print axioms RCC14.Slots.fixedBudgetImpossible
