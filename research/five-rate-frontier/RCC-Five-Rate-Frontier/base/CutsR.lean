import Execution

namespace Reveal.Tree
variable {I : Type}
-- Cut selects zero or more tips. Charge one available tick once even
-- when its decision is shared by several selected paths. Charging an
-- extra unused tick is allowed; it never increases the deficit.
inductive Cut (n : I → Nat) : Tree I → Nat → Nat → Prop where
  | empty (t) : Cut n t 0 0
  | one (i) : Cut n (.tip i) (n i) 0
  | fork {s t a b c d} : Cut n s a b → Cut n t c d →
      Cut n (.fork s t) (a+c) (b+d)
  | tick {s a b} : Cut n s a b → Cut n (.tick s) a (b+1)

theorem dual {t : Tree I} {n : I → Nat} {a b} (h : Cut n t a b) :
    a ≤ b+t.debt n := by
  induction h with
  | empty => exact Nat.zero_le _
  | one i => simp [debt]
  | tick _ k => rw [debt];omega
  | fork _ _ x y => rw [debt];omega

theorem attained (t : Tree I) (n : I → Nat) :
    ∃ a b,Cut n t a b ∧ a=b+t.debt n := by
  induction t with
  | tip i => exact ⟨_,_,.one i,by simp [debt]⟩
  | fork s t x y =>
    obtain ⟨_,_,a,u⟩ := x
    obtain ⟨_,_,b,v⟩ := y
    exact ⟨_,_,.fork a b,by rw [debt];omega⟩
  | tick s ih =>
    by_cases q : s.debt n=0
    · exact ⟨_,_,.empty _,by simp [debt,q]⟩
    obtain ⟨_,_,a,u⟩ := ih
    exact ⟨_,_,.tick a,by rw [debt];omega⟩

theorem boundary (t : Tree I) (n : I → Nat) (extra : Nat) :
    t.debt n≤extra ↔ ∀ a b,Cut n t a b → a≤b+extra := by
  constructor
  · intro w a b h;have := dual h;omega
  intro w
  obtain ⟨_,_,k,r⟩ := attained t n
  have := w _ _ k;omega

def slots : Nat → Tree I → Tree I
  | 0,t => t
  | k+1,t => .tick (slots k t)

theorem slotDebt (t : Tree I) (n k) : (slots k t).debt n=t.debt n-k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [slots,debt,ih];omega
theorem slotRoom (t : Tree I) (k) : (slots k t).room=t.room+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [slots,room,ih];omega
theorem slotDrop (t : Tree I) (k h) (a : h≤k) :
    (slots k t).drop h=slots (k-h) t := by
  induction h generalizing k with
  | zero => rw [dropZero,Nat.sub_zero]
  | succ h ih =>
    cases k with
    | zero => omega
    | succ k => rw [slots,drop,ih _ (by omega),Nat.succ_sub_succ_eq_sub]

variable [DecidableEq I]
theorem uniqueSlots {t : Tree I} (e : simple t) (k) : simple (slots k t) := by
  induction k with
  | zero => exact e
  | succ _ ih => exact ih

-- Minimum extra blind PRIVATE ticks before the indicated tree.
theorem privateTime {t : Tree I} (e : simple t) (n k) :
    (∃ p,(slots k t).protects n 0 p) ↔ t.debt n≤k := by
  rw [physical,exactSolo (uniqueSlots e k),slotDebt]
  omega

theorem obstruction {t : Tree I} (e : simple t) (B H : Nat) :
    (∃ p,t.protects (fun _ => B) H p) ↔
    B≤t.room ∧ ∀ a b,Cut (fun _ => B-H) (t.drop (min B H)) a b → a≤b := by
  rw [physical,optimum e]
  have u := boundary (t.drop (min B H)) (fun _ => B-H) 0
  simpa using (and_congr_right (a:=B≤t.room) (fun _ => u))
end Reveal.Tree
