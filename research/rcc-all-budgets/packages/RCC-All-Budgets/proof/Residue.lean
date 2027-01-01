import Static
namespace Panel
open Arrow Arrow.Trains ReadGame
open scoped Classical
variable {n : Nat} {I : Type}

def weight (f : I → Nat) : List I → Nat
  | [] => 0
  | i::s => f i + weight f s

theorem weightPerm (f : I → Nat) {s t : List I} (p : s.Perm t) : weight f s=weight f t := by
  induction p with
  | nil => rfl
  | cons _ _ h => simp [weight,h]
  | swap => simp only [weight];omega
  | trans _ _ h k => exact h.trans k

def basis (n : Nat) (B : List Nat) :=
  (∀ q ∈ B, 3≤q ∧ q∣n) ∧ ∀ p, 3≤p → p∣n → ∃ q ∈ B, q∣p
def outside (q r : Nat) (i : Fin n) := miss (2*i.val%q) r
def multi (s : List (Fin n)) (B : List Nat) (d : Nat) :=
  ∀ q ∈ B, ∀ r, d≤weight (outside q r) s

theorem modDiff (i j q : Nat) (same : 2*i%q=2*j%q) : q∣2*(j-i) := by
  have e : 2*(j-i)=q*(2*j/q)-q*(2*i/q) := by
    have a := Nat.mod_add_div (2*j) q
    have b := Nat.mod_add_div (2*i) q
    omega
  rw [e]
  exact Nat.dvd_sub (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)

theorem diffMod (i j q : Nat) (a : q∣2*(j-i)) (b : q∣2*(i-j)) : 2*i%q=2*j%q := by
  have h (i j : Nat) (k : i≤j) (d : q∣2*(j-i)) : 2*i%q=2*j%q := by
    obtain ⟨z,u⟩ := d
    rw [show 2*j=2*i+q*z by omega,Nat.add_mul_mod_self_left]
  rcases Nat.le_total i j with l|l
  · exact h i j l a
  exact (h j i l b).symm

theorem pressure (g : 3≤n) (q r : Nat) (a : 3≤q) (b : q∣n) :
    ∃ x y : World n, (channel n).value x≠(channel n).value y ∧
      ∀ s, dist (channel n) x y s ≤ weight (outside q r) s := by
  let S : Mask := fun i => i<n ∧ 2*i%q=r
  have bad : aliases n S :=
    ⟨q,a,b,fun i j h k => modDiff i j q (h.2.trans k.2.symm)⟩
  obtain ⟨x,y,v,u,e⟩ := hidden g (fun i p => p.1) bad
  let f : World n := ⟨true,_,v⟩
  let w : World n := ⟨false,_,u⟩
  refine ⟨f,w,(by decide : true≠false),?_⟩
  intro s
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    rw [dist,weight]
    apply Nat.add_le_add _ ih
    by_cases z : 2*i.val%q=r
    · have t : (channel n).read i f=(channel n).read i w :=
        funext fun m => e i.val ⟨i.isLt,z⟩ m.val
      simp [t,miss]
    simp [outside,miss,z]; split <;> omega

theorem matchClass {B : List Nat} (g : 3≤n) (c : basis n B) (x y : World n)
    (ne : (channel n).value x≠(channel n).value y) :
    ∃ q ∈ B, ∃ r, ∀ i : Fin n,
      (channel n).read i x=(channel n).read i y → 2*i.val%q=r := by
  let S : Mask := fun j => ∃ i : Fin n, i.val=j ∧ (channel n).read i x=(channel n).read i y
  have valid : ∀ i, S i → i<n := by rintro _ ⟨i,rfl,_⟩;exact i.isLt
  have e : view n S x.2.val x.1=view n S y.2.val y.1 := by
    funext j
    rcases j with ⟨_,⟨i,rfl,z⟩⟩
    exact z
  have bad : aliases n S := by
    change x.1≠y.1 at ne
    cases dx : x.1 <;> cases dy : y.1
    · exact False.elim (ne (dx.trans dy.symm))
    · rw [dx,dy] at e;exact sound g valid y.2.property x.2.property e.symm
    · rw [dx,dy] at e;exact sound g valid x.2.property y.2.property e
    exact False.elim (ne (dx.trans dy.symm))
  obtain ⟨p,hp,pn,same⟩ := bad
  obtain ⟨q,m,v⟩ := c.2 p hp pn
  refine ⟨q,m,?_⟩
  by_cases any : ∃ j, S j
  · obtain ⟨j,k⟩ := any
    refine ⟨2*j%q,?_⟩
    intro i f
    have a : S i.val := ⟨i,rfl,f⟩
    exact diffMod _ _ q (Nat.dvd_trans v (same _ _ a k)) (Nat.dvd_trans v (same _ _ k a))
  exact ⟨0,fun i f => False.elim (any ⟨_,i,rfl,f⟩)⟩

theorem residueIff {B : List Nat} (g : 3≤n) (c : basis n B)
    (s : List (Fin n)) (b h : Nat) :
    enough (channel n) s b h ↔ multi s B (2*b+h+1) := by
  constructor
  · intro d q u r
    obtain ⟨x,y,ne,p⟩ := pressure g q r (c.1 q u).1 (c.1 q u).2
    exact Nat.le_trans (d x y ne) (p s)
  intro d x y ne
  obtain ⟨q,u,r,v⟩ := matchClass g c x y ne
  apply Nat.le_trans (d q u r)
  clear d
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    rw [weight,dist]
    apply Nat.add_le_add _ ih
    by_cases e : (channel n).read i x=(channel n).read i y
    · simp [outside,miss,v i e]
    simp [outside,miss,e];split <;> omega
end Panel
