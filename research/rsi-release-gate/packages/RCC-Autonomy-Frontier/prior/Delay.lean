import CutsR
namespace Reveal.Delay
open Tree
-- Each entry x describes x+1 distinct lanes with the same symbol.
-- Forking after the last tick gives the observer no actionable knowledge.
def block (a : Nat) : Nat → Tree Nat
  | 0 => .tip a
  | x+1 => .fork (block a x) (.tip (a+x+1))
def layout (a p : Nat) : List Nat → Tree Nat
  | [] => .tip a
  | [x] => slots p (block a x)
  | x::y::ys => .fork (slots p (block a x)) (layout (a+x+1) p (y::ys))

def loss (R p x : Nat) := (x+1)*R-p
def bill (R p : Nat) (xs : List Nat) := (xs.map (loss R p)).sum
theorem charge (R p x xs) : bill R p (x::xs)=loss R p x+bill R p xs := by
  simp [bill]
theorem blockFacts (a x n h : Nat) :
    (block a x).room=0 ∧ (block a x).drop h=block a x ∧
    (block a x).debt (fun _ => n)=(x+1)*n := by
  induction x with
  | zero => simp [block,room,drop,debt]
  | succ x ih =>
    obtain ⟨r,d,k⟩ := ih
    rw [block,room,r,drop,d,debt,k,debt,Nat.succ_mul (x+1)]
    exact ⟨rfl,rfl,rfl⟩

theorem liftOcc (t : Tree Nat) (p i) : (slots p t).occ i=t.occ i := by
  induction p <;> simp_all [slots,occ]

theorem interval (a x i : Nat) :
    (block a x).occ i=if a≤i ∧ i≤a+x then 1 else 0 := by
  induction x with
  | zero => rw [block,occ];split <;> split <;> omega
  | succ x ih => rw [block,occ,ih,occ];split <;> split <;> split <;> omega
theorem partition (a p i) (xs : List Nat) (h : xs≠[]) :
    (layout a p xs).occ i=if a≤i ∧ i<a+xs.length+xs.sum then 1 else 0 := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [layout,liftOcc,interval]
      simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
      split <;> split <;> omega
    | cons y ys =>
      rw [layout,occ,liftOcc,interval,ih _ (by simp)]
      simp only [List.length_cons,List.sum_cons]
      split <;> split <;> split <;> omega

theorem layoutFacts (a p R h) (xs : List Nat) (u : xs≠[]) (b : h≤p) :
    (layout a p xs).room=p ∧
    ((layout a p xs).drop h).debt (fun _ => R)=bill R (p-h) xs := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    have k := blockFacts a x R h
    cases xs with
    | nil =>
      rw [layout,slotRoom,k.1,slotDrop _ _ _ b,slotDebt,k.2.2]
      simp [bill,loss]
    | cons y ys =>
      obtain ⟨j,l⟩ := ih (a+x+1) (by simp)
      rw [layout,room,slotRoom,j,k.1,drop,debt,l,slotDrop _ _ _ b,slotDebt,k.2.2]
      simp [charge,loss]

def opened (w p : Nat) (xs : List Nat) := slots w (layout 0 p xs)
theorem debtAfter (xs : List Nat) (u : xs≠[]) (R w p h) (b : h≤p+w) :
    ((opened w p xs).drop h).debt (fun _ => R)=
      bill R (p-(h-w)) xs-(w-h) := by
  induction w generalizing h with
  | zero =>
    simp only [opened,slots,Nat.sub_zero,Nat.zero_sub]
    exact (layoutFacts 0 p R h _ u b).2
  | succ w ih =>
    cases h with
    | zero =>
      have a := (layoutFacts 0 p R 0 _ u (Nat.zero_le _)).2
      rw [dropZero,Nat.sub_zero] at a
      rw [dropZero,opened,slotDebt,a];simp
    | succ h =>
      rw [opened,slots,drop,←opened,ih _ (by omega),Nat.succ_sub_succ_eq_sub,
        Nat.succ_sub_succ_eq_sub]

theorem exact (xs : List Nat) (u : xs≠[]) (B H w p) :
    (∃ policy,(opened w p xs).protects (fun _ => B) H policy) ↔
    B≤p+w ∧ bill (B-H) (p-(min B H-w)) xs≤w-min B H := by
  have e : simple (layout 0 p xs) := by
    intro i;rw [partition _ _ _ _ u];split <;> decide
  rw [physical,opened,optimum (uniqueSlots e w),slotRoom,(layoutFacts 0 p B 0 _ u (by omega)).1]
  apply and_congr_right; intro a
  rw [←opened,debtAfter _ u _ _ _ _ (by omega)]
  omega
end Reveal.Delay
