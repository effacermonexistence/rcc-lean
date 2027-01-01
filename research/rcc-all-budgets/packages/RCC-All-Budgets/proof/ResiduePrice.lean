import MatchingDepth
namespace Depth
open ReadGame Panel Inverse Geometry Triangular
open scoped Classical
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
variable {s : List I} {b h r : Nat}

def manyCut (s : List I) (b h r : Nat) :=
  ∀ x y T, peers C x y T → T.length*r≤b →
    h+b<count s (away C x y T)+T.length*r

theorem simple (g : thin C s 0) (b h r : Nat) :
    stars C s b h r ↔ enough C s b h ∧ manyCut C s b h r := by
  constructor
  · intro v
    refine ⟨supports C v,?_⟩
    intro x y T d e
    cases T with
    | nil =>
      have := singletons C v x y (d.2 y (by simp))
      omega
    | cons a T =>
      have := v x y (a::T) d e
      rw [noShared C (unpack C g) d (by simp)] at this
      omega
  rintro ⟨d,a⟩
  intro x y T p e
  have k := a x y T p e
  cases T with
  | nil =>
    right
    have v := hist C ((sameCondition ..).mp (relax C g)) p
    rw [weight,weight,agreeCount] at v
    have := d x y (p.2 y (by simp))
    have := lengthCap C x y s
    omega
  | cons a T =>
    left
    rw [noShared C (unpack C g) p (by simp)]
    exact k

-- Extract a duplicate-free support of at most the same length.
theorem shrink (s : List W) :
    ∃ u : List W, u.Nodup ∧ u.length≤s.length ∧ ∀ x, x ∈ u ↔ x ∈ s := by
  induction s with
  | nil => exact ⟨[],by simp⟩
  | cons a t ih =>
    obtain ⟨u,d,m,e⟩ := ih
    by_cases v : a ∈ u
    · refine ⟨u,d,by simp;omega,?_⟩
      intro x
      rw [List.mem_cons,←e]
      exact ⟨Or.inr,fun k => k.elim (by rintro rfl;assumption) id⟩
    exact ⟨a::u,List.nodup_cons.mpr ⟨v,d⟩,by simpa,fun x => by simp [e]⟩

omit [DecidableEq Y] in
theorem extension (g : manyCut C s b h r) (x y : W) (T : List W)
    (d : ∀ z ∈ y::T, opposed C x z) (cap : T.length*r≤b) :
    h+b<count s (away C x y T)+T.length*r := by
  obtain ⟨u,v,e,k⟩ := shrink (y::T)
  cases u with
  | nil =>
    have := (k y).mpr (by simp)
    contradiction
  | cons z a =>
    have l : a.length≤T.length := Nat.le_of_succ_le_succ e
    have m := Nat.mul_le_mul_right r l
    have w := g x z a ⟨v,fun j t => d _ ((k j).mp t)⟩ (by omega)
    have eq : away C x z a=away C x y T := by
      funext i
      apply propext
      unfold away
      simp only [k]
    rw [eq] at w;omega

end Depth
namespace RingPrice
open ReadGame Inverse Panel Geometry Depth Arrow Arrow.Trains
open scoped Classical
variable {n : Nat} {B : List Nat} {s : List (Fin n)} {b h r : Nat}

def exterior (q : Nat) (R : List Nat) (i : Fin n) := 2*i.val%q ∉ R
def spread (s : List (Fin n)) (B : List Nat) (b h r : Nat) :=
  ∀ q ∈ B, ∀ a T, T.length*r≤b →
    h+b<count s (exterior q (a::T))+T.length*r

theorem exactSpread (g : 3≤n) (base : basis n B) :
    manyCut (channel n) s b h r ↔ spread s B b h r := by
  constructor
  · intro v q m a T cap
    obtain ⟨x,f⟩ := twoPhases g (base.1 q m).1 (base.1 q m).2
    let w := fun a => Classical.choose (f a)
    have e (a) := Classical.choose_spec (f a)
    have d : ∀ z ∈ w a::T.map w, opposed (channel n) x z := by
      intro z t
      rcases List.mem_cons.mp t with rfl|p
      · exact (e _).1
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp p
      exact (e _).1
    have j := extension _ v x (w a) (T.map w) d (by simpa)
    rw [List.length_map] at j
    apply Nat.lt_of_lt_of_le j
    apply Nat.add_le_add_right
    apply monoCount
    intro i _ u z
    have y := (e (2*i.val%q)).2 i rfl
    have m : w (2*i.val%q) ∈ (a::T).map w :=
      List.mem_map.mpr ⟨_,z,rfl⟩
    exact u _ m y
  intro v x y T p cap
  obtain ⟨q,m,e⟩ := singleClass g base x
  let residue := fun z => if k : opposed (channel n) x z then Classical.choose (e z k) else 0
  have aligned (z) (u : opposed (channel n) x z) (i : Fin n)
      (r : (channel n).read i x=(channel n).read i z) : 2*i.val%q=residue z := by
    unfold residue
    rw [dif_pos u]
    exact Classical.choose_spec (e z u) i r
  have j := v q m (residue y) (T.map residue) (by simpa)
  rw [List.length_map] at j
  apply Nat.lt_of_lt_of_le j
  apply Nat.add_le_add_right
  apply monoCount
  intro i _ k z u eq
  apply k
  rw [aligned z (p.2 z u) i eq]
  change residue z ∈ (y::T).map residue
  exact List.mem_map.mpr ⟨_,u,rfl⟩

theorem law (g : 3≤n) (base : basis n B) (s : List (Fin n)) (b h m : Nat) :
    can (channel n) s b h m ↔ 2*b+h+1<m ∧
      multi s B (2*b+h+1) ∧ spread s B b h (m-(2*b+h+1)) := by
  let C := channel n
  have no : count s (fullAt C)=0 := by
    induction s with
    | nil => rfl
    | cons i t ih => rw [cut (List.Perm.refl _),fail (notFull g i),ih]
  have non := Geometry.realTask g
  have thin0 := noSlack g s
  by_cases v : 2*b+h+1<m
  · have eq := allBudgets C ((Triangular.sameCondition ..).mp (relax _ thin0)) non b h m
    rw [eq,check,simple C thin0,residueIff g base,exactSpread g base]
    have := Nat.le_of_lt v
    simp [v,this,show m-(2*b+h+1)≠0 by omega]
  have impossible : ¬can (channel n) s b h m := by
    intro w
    have a := (compressed _ thin0 non b h m).mp w
    have := a.2.2.1 (by omega)
    change h<count s (fullAt C) at this
    omega
  simp [v,impossible]
end RingPrice
