import Distinction
/- Simultaneously encode an independent presence bit for every nonempty
   subset, with only n(n+1) total load. No decimals or probability priors. -/
namespace DriftGuard.Floor
open Continuation
variable {I : Type} (is : List I)
def ones : Vec I := fun _ => 1
def card (A : Mask I) := mass A ones is
def value (n t : Nat) := t*(2*n+1-t)
def point (A : Mask I) : Vec I :=
  fun i => if A i then 2*is.length+1-card is A else 0
def score (A : Mask I) := value is.length (card is A)
theorem size (A) : card is A ≤ is.length := by
  unfold card
  induction is with
  | nil => exact Nat.le_refl _
  | cons i t ih => rw [mass,List.length_cons];cases A i <;> simp [ones] <;> omega

theorem strictValue {i j n} (a : i<j) (b : j≤n) : value n i < value n j := by
  let x := 2*n+1-j
  have k : i<x := by unfold x;omega
  have s : i*(j-i)<x*(j-i) := Nat.mul_lt_mul_of_pos_right k (by omega)
  have l : 2*n+1-i=x+(j-i) := by unfold x;omega
  change i*(2*n+1-i)<j*x
  rw [l,Nat.mul_add,Nat.mul_comm x (j-i)] at *
  have t : i*x+(j-i)*x=j*x := by rw [←Nat.add_mul];congr 1;omega
  omega

theorem intersection (A B : Mask I) :
    mass B (point is A) is =
      card is (fun i => A i && B i)*(2*is.length+1-card is A) := by
  let c := 2*is.length+1-card is A
  suffices h : ∀ xs,mass B (point is A) xs = card xs (fun i => A i && B i)*c from h is
  intro xs
  induction xs with
  | nil => simp [mass,card]
  | cons i t ih =>
    unfold card at *
    rw [mass,mass,ih,Nat.add_mul]
    change (if B i then (if A i then c else 0) else 0)+_ = _
    cases A i <;> cases B i <;> simp [ones]

theorem diag (A) : mass A (point is A) is = score is A := by
  rw [intersection,show (fun i => A i && A i)=A by funext i;simp];rfl

theorem totalBound (A) : mass all (point is A) is ≤ is.length*(is.length+1) := by
  rw [intersection,show (fun i => A i && all i)=A by funext i;simp [all]]
  have z := size is A
  have b : value is.length (card is A)≤value is.length is.length := by
    rcases Nat.eq_or_lt_of_le z with k|k
    · rw [k];exact Nat.le_refl _
    exact Nat.le_of_lt (strictValue k (Nat.le_refl _))
  unfold value at b
  rw [show 2*is.length+1-is.length=is.length+1 by omega] at b;exact b

theorem agrees {A B : Mask I} (s : sub A B) (z : card is A=card is B) :
    ∀ i,i∈is → A i=B i := by
  unfold card at z
  induction is with
  | nil => simp
  | cons i t ih =>
    have a := included t A ones s
    have b : (if A i then ones i else 0)=(if B i then ones i else 0) ∧
        mass A ones t=mass B ones t := by
      rw [mass,mass] at z
      have c := s i
      cases x : A i <;> cases y : B i <;> simp [x,y,ones] at c z a ⊢ <;> omega
    intro j l
    rcases List.mem_cons.mp l with rfl|h
    · have q := b.1
      cases u : A j <;> cases v : B j <;> simp [u,v,ones] at q ⊢
    exact ih b.2 _ h

variable (cover : ∀ i,i∈is)
include cover
theorem strictCross (A B : Mask I) (p : 0<card is B) (ne : A≠B) :
    mass B (point is A) is < score is B := by
  let C : Mask I := fun i => A i && B i
  have ca : sub C A := fun i h => ((Bool.and_eq_true _ _).mp h).1
  have cb : sub C B := fun i h => ((Bool.and_eq_true _ _).mp h).2
  have u : card is C≤card is A := included is _ _ ca
  have w : card is C≤card is B := included is _ _ cb
  have n := size is B
  rw [intersection]
  change card is C*(2*is.length+1-card is A) < value is.length (card is B)
  rcases Nat.eq_or_lt_of_le w with l|l
  · have z : card is B<card is A := by
      apply Nat.lt_of_not_ge
      intro k
      have a : C=A := funext fun i => agrees _ ca (by omega) i (cover i)
      have b : C=B := funext fun i => agrees _ cb l i (cover i)
      exact ne (a.symm.trans b)
    rw [l,value]
    exact Nat.mul_lt_mul_of_pos_left (by omega) p
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (show 2*is.length+1-card is A ≤
    2*is.length+1-card is C by omega)) (strictValue l n)

omit cover
abbrev Bit (is : List I) := {A : Mask I // 0 < card is A}
def language (f : Bit is → Prop) : Worlds I :=
  fun x => x=nilV ∨ ∃ A : Bit is,f A ∧ x=point is A.val
theorem boundedLanguage (f : Bit is → Prop) :
    permits is (language is f) all (is.length*(is.length+1)) := by
  rintro _ (rfl|⟨A,_,rfl⟩)
  · rw [emptyMass];omega
  exact totalBound _ _

include cover
theorem recoverBit (f : Bit is → Prop) (B : Bit is) :
    permits is (language is f) B.val (score is B.val-1) ↔ ¬f B := by
  have v := size is B.val
  have s : 0<score is B.val := Nat.mul_pos B.property (by omega)
  constructor
  · intro h a
    have z := h _ (.inr ⟨B,a,rfl⟩)
    rw [diag] at z;omega
  rintro no _ (rfl|⟨A,b,rfl⟩)
  · rw [emptyMass];omega
  have k := strictCross is cover A.val B.val B.property
    (fun e => no ((Subtype.ext e : A=B) ▸ b))
  omega

theorem futureBit (f : Bit is → Prop) (B : Bit is) :
    permits is (follow is (language is f)
      [isolate is B.val (is.length*(is.length+1))]) all (score is B.val-1) ↔ ¬f B := by
  rw [←recoverBit is cover]
  constructor
  · intro h x a
    have w := h _ ⟨x,a,rfl⟩
    rw [project _ _ _ _ (boundedLanguage _ _ _ a)] at w
    exact w
  rintro h _ ⟨x,a,rfl⟩
  rw [project _ _ _ _ (boundedLanguage _ _ _ a)]
  exact h _ a

-- Any exact summary must have distinct values on all these families.
-- Even a one-step selective repair followed by one total test suffices.
theorem injective {M : Type} (encode : Worlds I → M)
    (exact : ∀ P Q,encode P=encode Q → tests is P Q)
    (f g : Bit is → Prop) (e : encode (language is f)=encode (language is g)) : f=g := by
  funext B
  apply propext
  have c (u v : Bit is → Prop) (l : encode (language is u)=encode (language is v)) :
      u B → v B := by
    intro a
    apply Classical.byContradiction
    intro no
    exact (futureBit is cover u B).mp
      (exact _ _ l _ _ ((futureBit is cover v B).mpr no)) a
  exact ⟨c _ _ e,c _ _ e.symm⟩
end DriftGuard.Floor
