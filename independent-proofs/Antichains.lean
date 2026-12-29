import Cells
import RCCRounds
/- Elementary symmetric chain proof of the Boolean antichain inequality.
Extra coordinate: a chain of heights 0,...,k. -/
namespace RCC14.Sperner

def layer : Nat → Nat → Nat → Nat
  | 0,k,r => if r ≤ k then 1 else 0
  | n+1,k,0 => layer n k 0
  | n+1,k,r+1 => layer n k (r+1) + layer n k r

def width (n k : Nat) := layer n k ((n+k)/2)
def binom (n r : Nat) := layer n 0 r

theorem pascal (n r : Nat) :
    binom 0 r = (if r = 0 then 1 else 0) ∧ binom n 0 = 1 ∧
    binom (n+1) (r+1) = binom n (r+1) + binom n r := by
  refine ⟨by simp [binom,layer],?_,rfl⟩
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem unit (n k : Nat) : layer n k 0 = 1 := by
  induction n with
  | zero => simp [layer]
  | succ n ih => exact ih

private theorem split0 (n r : Nat) : layer (n+1) 0 r = layer n 1 r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => rfl
    | succ r => simp [layer]
  | succ n ih =>
    cases r with
    | zero => simp only [unit]
    | succ r => rw [layer,ih,ih];rfl

private theorem splitK (n k r : Nat) :
    layer (n+1) (k+1) (r+1) = layer n (k+2) (r+1) + layer n k r := by
  induction n generalizing r with
  | zero => simp only [layer]; split <;> split <;> split <;> split <;> omega
  | succ n ih =>
    cases r with
    | zero =>
      conv => lhs; rw [layer]
      rw [ih 0]
      conv => rhs; lhs; rw [layer]
      simp only [unit]
    | succ r =>
      rw [layer,ih,ih]
      conv => rhs; lhs; rw [layer]
      conv => rhs; rhs; rw [layer]
      omega

theorem step (n k : Nat) :
    width (n+1) k = width n (k+1) + (if k = 0 then 0 else width n (k-1)) := by
  unfold width
  cases k with
  | zero => simp [split0]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel]
    rw [show (n+1+(k+1))/2 = (n+k)/2+1 by omega,splitK]
    rw [show (n+k)/2+1 = (n+(k+1+1))/2 by omega]

def sub {n : Nat} (a b : Fin n → Bool) := ∀ i, a i = true → b i = true
def Covers (n k : Nat) (tag : (Fin n → Bool) → Nat → Nat) :=
  (∀ a h, h ≤ k → tag a h < width n k) ∧
  ∀ a b h j, h ≤ k → j ≤ k → tag a h = tag b j →
    (sub a b ∧ h ≤ j) ∨ (sub b a ∧ j ≤ h)

def left (bit : Bool) (h : Nat) := bit = true ∨ h = 0
instance (bit : Bool) (h : Nat) : Decidable (left bit h) := by unfold left; infer_instance
def index (bit : Bool) (h : Nat) := if bit then h+1 else 0
def tail {n} (a : Fin (n+1) → Bool) (i : Fin n) := a i.succ

private theorem first {n} {a b : Fin (n+1) → Bool} {h j : Nat}
    (p : left (a 0) h) (q : left (b 0) j)
    (u : sub (tail a) (tail b) ∧ index (a 0) h ≤ index (b 0) j) :
    sub a b ∧ h ≤ j := by
  have e : (a 0 = true → b 0 = true) ∧ h ≤ j := by
    have t := u.2
    cases ha : a 0 <;> cases hb : b 0 <;> simp [ha,hb,index,left] at p q t ⊢ <;> omega
  exact ⟨fun i => Fin.cases e.1 (fun k => u.1 k) i,e.2⟩

private theorem second {n} {a b : Fin (n+1) → Bool} {h j : Nat}
    (p : ¬left (a 0) h) (q : ¬left (b 0) j)
    (u : sub (tail a) (tail b) ∧ h-1 ≤ j-1) : sub a b ∧ h ≤ j := by
  unfold left at p q
  exact ⟨fun i => Fin.cases (fun e => False.elim (p (.inl e))) (fun k => u.1 k) i, by omega⟩

theorem chainCover (n k : Nat) : ∃ tag, Covers n k tag := by
  induction n generalizing k with
  | zero =>
    refine ⟨fun _ _ => 0,fun _ _ _ => ?_,?_⟩
    · simp [width,layer,show k/2 ≤ k by omega]
    · intro a b h j _ _ _
      have e (x y : Fin 0 → Bool) : sub x y := fun i => Fin.elim0 i
      rcases Nat.le_total h j with t|t
      · exact .inl ⟨e _ _,t⟩
      · exact .inr ⟨e _ _,t⟩
  | succ n ih =>
    obtain ⟨f,lf,uf⟩ := ih (k+1)
    obtain ⟨g,lg,ug⟩ := ih (k-1)
    have le (a : Fin (n+1) → Bool) (h : Nat) (e : h ≤ k) :
        index (a 0) h ≤ k+1 := by unfold index;split <;> omega
    refine ⟨fun a h => if left (a 0) h then f (tail a) (index (a 0) h)
      else width n (k+1) + g (tail a) (h-1),?_,?_⟩
    · intro a h e
      rw [step]
      have := lf (tail a) _ (le a h e)
      have := lg (tail a) (h-1) (by omega)
      dsimp only
      split
      · omega
      · rename_i u
        unfold left at u
        split <;> omega
    · intro a b h j p q eq
      have u := lf (tail a) _ (le a h p)
      have w := lf (tail b) _ (le b j q)
      dsimp only at eq
      split at eq <;> split at eq
      · rename_i x y
        exact (uf _ _ _ _ (le a h p) (le b j q) eq).imp (first x y) (first y x)
      · omega
      · omega
      · rename_i x y
        exact (ug _ _ (h-1) (j-1) (by omega) (by omega)
          (Nat.add_left_cancel eq)).imp (second x y) (second y x)

theorem sperner {m q} (f : Fin m → Fin q → Bool)
    (anti : ∀ i j, sub (f i) (f j) → i = j) : m ≤ binom q (q/2) := by
  obtain ⟨tag,b,c⟩ := chainCover q 0
  apply RCC.Battery.injectionSize (width q 0) m (fun i => ⟨tag (f i) 0,b _ _ (by decide)⟩)
  intro i j eq
  rcases c (f i) (f j) 0 0 (by decide) (by decide) (congrArg (@Fin.val (width q 0)) eq) with a|a
  · exact anti i j a.1
  · exact (anti j i a.1).symm

variable {m q : Nat} {D : Type} (p : Fin q → Fin (m+1) → D)
noncomputable def agree (x : Fin m) (i : Fin q) : Bool := by
  classical
  exact decide (p i x.succ = p i 0)

theorem anchored (h : Sep One p) (i j : Fin m) :
    sub (agree p i) (agree p j) → i = j := by
  classical
  intro e
  apply Classical.byContradiction
  intro ne
  obtain ⟨t,yes,no⟩ := h 0 i.succ (fun z => z = j.succ) ⟨j.succ,fun _ => Iff.rfl⟩
    (by intro eq; have v := congrArg Fin.val eq; simp at v) (by simp [ne])
  have a := e t (by simp [agree,yes])
  exact no _ rfl (by simpa [agree] using a)

theorem numerical (h : Sep One p) : m ≤ binom q (q/2) :=
  sperner _ (anchored p h)
end RCC14.Sperner

#print axioms RCC14.Sperner.pascal
#print axioms RCC14.Sperner.step
#print axioms RCC14.Sperner.chainCover
#print axioms RCC14.Sperner.sperner
#print axioms RCC14.Sperner.anchored
#print axioms RCC14.Sperner.numerical
