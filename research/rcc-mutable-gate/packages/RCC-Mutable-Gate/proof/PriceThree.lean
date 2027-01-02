import Version
namespace RingPrice
open ReadGame Inverse Panel Geometry
open scoped Classical
variable {n b h r m : Nat} {s : List (Fin n)}

theorem twoCount (s : List (Fin n)) (a c : Nat) :
    count s (exterior 3 [a,c])=weight (faces n 3 a c) s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [cut (List.Perm.refl _),weight,ih,faces]
    split
    · rename_i u
      have k : ¬exterior 3 [a,c] i := by simp [exterior,u]
      rw [fail k]
    · rename_i u
      have k : exterior 3 [a,c] i := by simpa [exterior] using u
      rw [hit k]

theorem firstCount (s : List (Fin n)) (a : Nat) :
    count s (exterior 3 [a])=weight (outside 3 a) s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [cut (List.Perm.refl _),weight,ih,outside,miss]
    split
    · rename_i u
      have k : ¬exterior 3 [a] i := by simp [exterior,u]
      rw [fail k]
    · rename_i u
      have k : exterior 3 [a] i := by simpa [exterior] using u
      rw [hit k]

theorem tri (d : multi s [3] (2*b+h+1)) :
    spread s [3] b h r ↔ b<2*r ∧
      (r≤b → ∀ a c, b+h<weight (faces n 3 a c) s+r) := by
  constructor
  · intro v
    have f (u : List (Fin n)) : count u (exterior 3 [0,1,2])=0 := by
      induction u with
      | nil => rfl
      | cons i s ih =>
        have j : ¬exterior 3 [0,1,2] i := by simp [exterior];omega
        rw [cut (List.Perm.refl _),ih,fail j]
    constructor
    · by_cases k : 2*r≤b
      · have a : h+b<count s (exterior 3 [0,1,2])+2*r := v 3 (by simp) 0 [1,2] k
        rw [f] at a;omega
      omega
    intro z a c
    have k := v 3 (by simp) a [c] (by simpa)
    rw [twoCount] at k;simp only [List.length_cons,List.length_nil,Nat.one_mul] at k
    omega
  rintro ⟨ratio,p⟩ q l a T ok
  simp at l;subst q
  cases T with
  | nil =>
    rw [firstCount]
    have := d 3 (by simp) a
    omega
  | cons c t =>
    cases t with
    | nil =>
      rw [twoCount];simp only [List.length_cons,List.length_nil,Nat.one_mul]
      have := p (by simpa using ok) a c;omega
    | cons j u =>
      have := Nat.mul_le_mul_right r (by simp : 2≤(c::j::u).length)
      omega

theorem concrete (g : 3≤n) (base : basis n [3]) (s : List (Fin n))
    (V : Nat) (lo : ∀ a c, V≤weight (faces n 3 a c) s)
    (hi : ∃ a c, weight (faces n 3 a c) s=V) (b h m : Nat) :
    can (channel n) s b h m ↔
      multi s [3] (2*b+h+1) ∧
      2*b+h+1+max (b/2+1) (b+1-(V-h)) ≤ m := by
  rw [law g base]
  obtain ⟨a,c,k⟩ := hi
  constructor
  · rintro ⟨z,d,f⟩
    obtain ⟨v,u⟩ := (tri d).mp f
    by_cases q : m-(2*b+h+1)≤b
    · have := u q a c
      exact ⟨d,by omega⟩
    exact ⟨d,by omega⟩
  rintro ⟨d,z⟩
  refine ⟨by omega,d,(tri d).mpr ⟨by omega,?_⟩⟩
  intro k p q
  have := lo p q
  omega

def twelve : List (Fin 27) := [0,1,2,3,4,5,6,7,8,9,10,11]

theorem basis27 : basis 27 [3] := by
  constructor
  · intro i e
    simp at e;subst i;decide
  intro p a d
  have := Nat.le_of_dvd (by decide : 0<27) d
  have v : ∀ i : Fin 28, 3≤i.val → i.val∣27 → 3∣i.val := by decide +kernel
  exact ⟨3,by simp,v ⟨p,by omega⟩ a d⟩

theorem exactTwelve (b h m : Nat) :
    can (channel 27) twelve b h m ↔
    2*b+h+1≤8 ∧ 2*b+h+1+max (b/2+1) (b+1-(4-h)) ≤ m := by
  have lo (a c : Nat) : 4≤weight (faces 27 3 a c) twelve := by
    have small : ∀ p q : Fin 3, 4≤weight (faces 27 3 p.val q.val) twelve := by decide +kernel
    apply Nat.le_trans (small ⟨a%3,by omega⟩ ⟨c%3,by omega⟩)
    apply weightLE
    intro i
    change faces 27 3 (a%3) (c%3) i ≤ faces 27 3 a c i
    unfold faces;split <;> split <;> omega
  have hi : ∃ a c, weight (faces 27 3 a c) twelve=4 := ⟨0,1,by decide +kernel⟩
  rw [concrete (by decide) basis27 twelve 4 lo hi]
  apply and_congr_left
  intro _
  constructor
  · intro d
    have a := d 3 (by simp) 0
    rwa [show weight (outside 3 0) twelve=8 by decide +kernel] at a
  intro v p q a
  simp at q;subst p
  have sm : ∀ j : Fin 3, 8≤weight (outside 3 j.val) twelve := by decide +kernel
  apply Nat.le_trans (Nat.le_trans v (sm ⟨a%3,by omega⟩))
  apply weightLE
  intro i
  change miss (2*i.val%3) (a%3)≤miss (2*i.val%3) a
  unfold miss;split <;> split <;> omega

theorem milestones (m : Nat) :
    (can (channel 27) twelve 1 1 m ↔ 5≤m) ∧
    (can (channel 27) twelve 2 1 m ↔ 8≤m) ∧
    (can (channel 27) twelve 3 1 m ↔ 10≤m) ∧
    ¬can (channel 27) twelve 4 1 m := by
  simp only [exactTwelve];omega
end RingPrice
