import Ceiling
namespace Panel
open Arrow Arrow.Higher ReadGame
open scoped Classical
variable {n : Nat} {B : List Nat}

theorem joint (g : 3≤n) (four : 4∣n) (base : basis n B)
    (s : List (Fin n)) (b h m : Nat) :
    can (channel n) s b h m ↔
    multi s B (2*b+h+1) ∧ 3*b+h+2≤m := by
  rw [frontier g four,residueIff g base]
  simp only [show 3*b+2+h=3*b+h+2 by omega]

theorem fixedGap (k b h : Nat) :
    ∃ (n : Nat) (s : List (Fin n)), 3≤n ∧ 4∣n ∧ s.Nodup ∧
    s.length=(2*b+h+1)*(k+2) ∧ fixed (channel n) s b h ∧
    (∀ i t, s.Perm (i::t) → ¬fixed (channel n) t b h) ∧
    ∀ m, (can (channel n) s b h m ↔ 3*b+h+2≤m) := by
  obtain ⟨n,s,g,f,u,l,a,w⟩ := design k b h
  refine ⟨n,s,g,f,u,l,(availability ..).mp ⟨_,(w _).mpr (Nat.le_refl _)⟩,?_,?_⟩
  · intro i t p z
    obtain ⟨m,v⟩ := (availability ..).mpr z
    exact a i t p m v
  intro m
  rw [w]
  omega

theorem liftBasis {N : Nat} (g : basis n B) (c : cover n N) : basis N B := by
  constructor
  · intro q h
    exact ⟨(g.1 _ h).1,Nat.dvd_trans (g.1 _ h).2 c.1⟩
  intro p lo h
  obtain ⟨r,l,d,t⟩ := c.2 _ lo h
  obtain ⟨q,m,v⟩ := g.2 _ l d
  exact ⟨q,m,Nat.dvd_trans v t⟩

theorem smallBasis : basis 60 [3,4,5] := by
  constructor
  · intro q h
    simp at h;rcases h with rfl|rfl|rfl <;> decide
  intro p l d
  have e : ∀ a : Fin 61, 3≤a.val → a.val∣60 →
      3∣a.val ∨ 4∣a.val ∨ 5∣a.val := by decide +kernel
  have u := Nat.le_of_dvd (by decide : 0<60) d
  rcases e ⟨p,by omega⟩ l d with v|v|v
  · exact ⟨3,by simp,v⟩
  · exact ⟨4,by simp,v⟩
  exact ⟨5,by simp,v⟩

theorem medium : cover 60 240 :=
  double (by decide : 4∣60) (double (by decide : 4∣60)
    ⟨Nat.dvd_refl _,fun p h v => ⟨p,h,v,Nat.dvd_refl _⟩⟩)

def sample := array (N:=240) triad 4 (by decide)
theorem example240 :
    sample.Nodup ∧ sample.length=12 ∧ fixed (channel 240) sample 1 1 ∧
    critical sample 1 1 ∧ (∀ m, can (channel 240) sample 1 1 m ↔ 6≤m) ∧
    (∀ t : List (Fin 240), fixed (channel 240) t 1 1 → critical t 1 1 → t.length≤12) ∧
    (∀ budget, (∃ s : List (Fin 240), s.Nodup ∧ s.length≤budget ∧
      can (channel 240) s 1 1 6) ↔ 8≤budget) := by
  have g : 3≤240 := by decide
  have f : 4∣240 := by decide
  have w : 4*triad.n≤240 := by decide
  have v : enough (channel 240) sample 1 1 :=
    fun x y ne => separation triad g medium w x y ne
  refine ⟨(geometry triad w).2,(geometry triad w).1,(fixedIff ..).mpr v,
    indispensable triad g medium 1 1 w,?_,?_,?_⟩
  · intro m
    rw [frontier g f]
    exact ⟨And.right,fun z => ⟨v,z⟩⟩
  · intro t ok z
    exact ceiling g (liftBasis smallBasis medium) ok z
  intro budget
  rw [economic g f]
  omega
end Panel
