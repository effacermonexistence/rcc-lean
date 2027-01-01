import Economy
namespace ReadGame
variable {W I Y : Type} [DecidableEq Y]
variable (C : System W I Y)
variable {s : List I} {b h : Nat} {l : W → Nat}

-- Always reads exactly the listed coordinates in the given order.
def allReads (b : Nat) : List I → (W → Nat) → Nat → Prop
  | [],l,_ => close C b l
  | i::t,l,h => (∀ r, allReads b t (bump C l i r) h) ∧
      (0<h → allReads b t l (h-1))

def fixed (s : List I) (b h : Nat) := allReads C b s (fun _ => 0) h

theorem forget (v : allReads C b s l h) : win C b s.length s l h := by
  induction s generalizing l h with
  | nil => exact v
  | cons i t ih =>
    rw [List.length_cons,win]
    rw [allReads] at v
    exact Or.inr ⟨i,t,.refl _,fun r => ih (v.1 r),fun k => ih (v.2 k)⟩

theorem readAll (gap : ∀ x y, C.value x≠C.value y → 2*b+h<l x+l y+dist C x y s) :
    allReads C b s l h := by
  induction s generalizing l h with
  | nil =>
    intro x y u v
    apply Classical.byContradiction
    intro e
    have p := gap x y e
    rw [dist] at p;omega
  | cons i t ih =>
    rw [allReads]
    constructor
    · intro r
      apply ih
      intro x y ne
      have p := gap x y ne
      rw [dist] at p
      have := triangle (C.read i x) (C.read i y) r
      unfold bump
      omega
    intro k
    apply ih
    intro x y ne
    have p := gap x y ne
    rw [dist] at p
    unfold miss at p
    split at p <;> omega

theorem fixedIff (s : List I) (b h : Nat) : fixed C s b h ↔ enough C s b h :=
  ⟨fun v => necessity C (m:=s.length) (forget C v),fun v => readAll C (by simpa using v)⟩

theorem availability (s : List I) (b h : Nat) :
    (∃ m, can C s b h m) ↔ fixed C s b h := by
  constructor
  · rintro ⟨_,w⟩
    exact (fixedIff ..).mpr (necessity C w)
  intro v
  exact ⟨s.length,forget C v⟩

theorem restricted (w : enough C s b h) {i : I} (z : ∀ x y, C.value x≠C.value y →
    C.read i x=C.read i y) : enough C (i::s) b h := by
  intro x y a
  rw [dist,miss,if_pos (z x y a),Nat.zero_add]
  exact w x y a
end ReadGame
