import Thousand

/- No query can see a hidden world or a future answer. The list is an
   inventory of unused coordinates. A duplicate label denotes a second
   independent channel, not a free reread. The main construction is distinct. -/
namespace ReadGame
variable {W I Y : Type} [DecidableEq Y]

structure System (W I Y : Type) where
  value : W → Bool
  read : I → W → Y

def miss (u v : Y) : Nat := if u=v then 0 else 1

theorem triangle (u v z : Y) : miss u v ≤ miss u z + miss v z := by
  by_cases h : u=z
  · subst z; simp [miss,eq_comm]
  simp [miss,h];split <;> omega

variable (C : System W I Y)
def dist (x y : W) : List I → Nat
  | [] => 0
  | i::s => miss (C.read i x) (C.read i y) + dist x y s

theorem across (x y : W) (s t : List I) :
    dist C x y (s++t)=dist C x y s+dist C x y t := by
  induction s with
  | nil => simp [dist]
  | cons i s h => simp [dist,h,Nat.add_assoc]

theorem permutation (x y : W) {s t : List I} (p : s.Perm t) :
    dist C x y s = dist C x y t := by
  induction p with
  | nil => rfl
  | cons i _ h => simp [dist,h]
  | swap => simp only [dist]; omega
  | trans _ _ h k => exact h.trans k

theorem lengthCap (x y : W) (s : List I) : dist C x y s ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s h => rw [dist,List.length_cons];unfold miss;split <;> omega

theorem aligned (x y : W) (s : List I) :
    dist C x y s=0 ↔ ∀ i ∈ s, C.read i x=C.read i y := by
  induction s with
  | nil => simp [dist]
  | cons i s h =>
    simp [dist,miss,h]

def close (C : System W I Y) (b : Nat) (l : W → Nat) :=
  ∀ x y, l x≤b → l y≤b → C.value x=C.value y

def bump (l : W → Nat) (i : I) (r : Y) :=
  fun x => l x+miss (C.read i x) r

-- Win is a finite decision tree with arbitrary branching alphabets.
-- Erasures are marked and do not spend the substitution budget.
def win (b : Nat) : Nat → List I → (W → Nat) → Nat → Prop
  | 0,_,l,_ => close C b l
  | m+1,s,l,h => close C b l ∨
    ∃ i t, s.Perm (i::t) ∧
    (∀ r, win b m t (bump C l i r) h) ∧ (0<h → win b m t l (h-1))

def can (s : List I) (b h m : Nat) := win C b m s (fun _ => 0) h
def enough (s : List I) (b h : Nat) :=
  ∀ x y, C.value x ≠ C.value y → 2*b+h<dist C x y s
def thin (s : List I) (a : Nat) :=
  ∀ x y, C.value x = C.value y → x≠y → s.length≤a+dist C x y s

theorem noConfusion {b m h : Nat} {s : List I} {l : W → Nat}
    (w : win C b m s l h) (x y : W) (ne : C.value x ≠ C.value y)
    (lx : l x ≤ b) (ly : l y ≤ b) :
    2*b+h < l x+l y+dist C x y s ∧ 2*b+h < l x+l y+m := by
  induction m generalizing s l h with
  | zero => exact False.elim (ne (w x y lx ly))
  | succ m ih =>
    rw [win] at w
    rcases w with z | ⟨i,t,p,r,e⟩
    · exact False.elim (ne (z x y lx ly))
    rw [permutation C x y p,dist]
    by_cases j : C.read i x=C.read i y
    · have a : bump C l i (C.read i y) x=l x := by simp [bump,miss,j]
      have c : bump C l i (C.read i y) y=l y := by simp [bump,miss]
      have u := ih (r _) (a.symm ▸ lx : bump C l i (C.read i y) x≤b) (by rwa [c])
      omega
    have d : miss (C.read i x) (C.read i y)=1 := if_neg j
    by_cases k : 0<h
    · have u := ih (e k) lx ly
      omega
    by_cases q : l x<b
    · have a : bump C l i (C.read i y) x=l x+1 := by simp [bump,d]
      have c : bump C l i (C.read i y) y=l y := by simp [bump,miss]
      have u := ih (r (C.read i y)) (by omega) (by omega)
      omega
    by_cases v : l y<b
    · have a : bump C l i (C.read i x) y=l y+1 := by simp [bump,miss,Ne.symm j]
      have c : bump C l i (C.read i x) x=l x := by simp [bump,miss]
      have u := ih (r (C.read i x)) (by omega) (by omega)
      omega
    omega

theorem necessity {s : List I} {b h m : Nat} (w : can C s b h m) : enough C s b h := by
  intro x y ne
  simpa using (noConfusion C w x y ne (Nat.zero_le b) (Nat.zero_le b)).1
end ReadGame
