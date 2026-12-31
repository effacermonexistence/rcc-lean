import Adequacy
import Anchor
/- Intangible capabilities, not secrets. Each vertex may be a pair
(principal, right) or (resource, latent state). All prerequisites in a
rule have to coexist; any one complete rule suffices. Facts persist
within an epoch. Cross-epoch persistence is modeled separately. -/
namespace Ingredients
open Anchor
variable {n : Nat}
structure Rule (n : Nat) where
  need : List (Fin n)
  give : Fin n
  deriving DecidableEq, Repr

abbrev Book (n : Nat) := List (Rule n)
def fire (r : Rule n) (s : Sites n) (i : Fin n) :=
  decide (r.give=i) && r.need.all s
def spread (rs : Book n) (s : Sites n) (i : Fin n) :=
  s i || rs.any (fun r => fire r s i)
def roundAt (rs : Book n) (seed : Sites n) : Nat → Sites n
  | 0 => seed
  | k+1 => spread rs (roundAt rs seed k)
def close (rs : Book n) (seed : Sites n) := roundAt rs seed n

-- A proof tree is independent of the bounded fixed-point program.
inductive Derives (rs : Book n) (seed : Sites n) : Fin n → Prop
  | input {i} : seed i=true → Derives rs seed i
  | join {r} : r∈rs → (∀ j, j∈r.need → Derives rs seed j) → Derives rs seed r.give

theorem spreadIff (rs : Book n) (s : Sites n) (i : Fin n) :
    spread rs s i=true ↔ s i=true ∨
      ∃ r, r∈rs ∧ r.give=i ∧ ∀ j, j∈r.need → s j=true := by
  simp [spread,fire,List.any_eq_true,List.all_eq_true]

theorem increases (rs : Book n) (s : Sites n) (h : spread rs s≠s) :
    size s<size (spread rs s) := by
  have a := fun i (x : s i=true) => (spreadIff rs s i).mpr (Or.inl x)
  have diff : ∃ i, s i=false ∧ spread rs s i=true := by
    apply Classical.byContradiction;intro no;apply h
    funext i
    cases v : s i with
    | true => exact a i v
    | false => exact Bool.eq_false_iff.mpr (fun e => no ⟨i,v,e⟩)
  obtain ⟨i,b,c⟩ := diff
  unfold size
  apply strictCount _ i.val i.isLt
  · simpa [bits] using b
  · simpa [bits] using c
  intro j e;simpa [bits,e] using a ⟨j,e⟩

theorem stable (rs : Book n) (s : Sites n) : spread rs (close rs s)=close rs s := by
  have rests : ∀ k, roundAt rs s (k+1)=roundAt rs s k →
      ∀ d, roundAt rs s (k+d+1)=roundAt rs s (k+d) := by
    intro k e d
    induction d with
    | zero => exact e
    | succ d h => rw [Nat.add_succ];exact congrArg (spread rs) h
  apply Classical.byContradiction;intro bad
  have grow : ∀ j, j≤n → size (roundAt rs s j)<size (roundAt rs s (j+1)) := by
    intro j le
    apply increases
    intro eq
    have fixed := rests j eq (n-j)
    rw [Nat.add_sub_of_le le] at fixed
    exact bad fixed
  have lower : ∀ j, j≤n+1 → j≤size (roundAt rs s j) := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j h => intro p;have := grow j (by omega);have := h (by omega);omega
  have x := lower (n+1) (Nat.le_refl _)
  have y : size (roundAt rs s (n+1))≤n := Window.bounded _ _
  omega

theorem exact (rs : Book n) (s : Sites n) (i : Fin n) :
    close rs s i=true ↔ Derives rs s i := by
  constructor
  · have sound : ∀ k i, roundAt rs s k i=true → Derives rs s i := by
      intro k
      induction k with
      | zero => exact fun _ h => .input h
      | succ k h =>
        intro v x
        rcases (spreadIff ..).mp x with old|⟨r,m,rfl,u⟩
        · exact h v old
        exact .join m (fun j a => h j (u j a))
    exact sound n i
  intro tree
  induction tree with
  | @input i a =>
    have stays : ∀ k, roundAt rs s k i=true := by
      intro k;induction k with
      | zero => exact a
      | succ k h => exact (spreadIff ..).mpr (Or.inl h)
    exact stays n
  | @join r m _ h =>
    have w := (spreadIff rs (close rs s) r.give).mpr (Or.inr ⟨r,m,rfl,h⟩)
    rw [stable] at w;exact w

def clear (rs : Book n) (s target : Sites n) :=
  (List.finRange n).all fun i => !(target i && close rs s i)

theorem safeIff (rs : Book n) (s target : Sites n) :
    clear rs s target=true ↔ ∀ i, target i=true → ¬Derives rs s i := by
  simp only [clear,List.all_eq_true,listed,forall_const,Bool.not_eq_true',Bool.and_eq_false_imp]
  constructor
  · intro h i p v
    have := h i
    have := (exact ..).mpr v
    simp_all
  intro h i
  cases a : target i
  · simp
  have : close rs s i=false := Bool.eq_false_iff.mpr (fun v => h i a ((exact ..).mp v))
  simp [this]
end Ingredients
