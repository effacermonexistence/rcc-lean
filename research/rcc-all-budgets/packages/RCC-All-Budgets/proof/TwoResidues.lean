import Compile
namespace Geometry
open ReadGame Panel Inverse Arrow Arrow.Trains
open scoped Classical
variable {n q : Nat} {B : List Nat} {s : List (Fin n)}

def faces (n q r z : Nat) (i : Fin n) :=
  if 2*i.val%q=r ∨ 2*i.val%q=z then 0 else 1
def doubleCover (s : List (Fin n)) (B : List Nat) (h : Nat) :=
  ∀ q ∈ B, ∀ r z, h<weight (faces n q r z) s

theorem singleClass (g : 3≤n) (c : basis n B) (x : World n) :
    ∃ q ∈ B, ∀ y, opposed (channel n) x y →
      ∃ r, ∀ i, (channel n).read i x=(channel n).read i y → 2*i.val%q=r := by
  obtain ⟨p,a,b,v⟩ := primitive g x.2.property
  obtain ⟨q,m,d⟩ := c.2 p a b
  refine ⟨q,m,?_⟩
  intro y e
  change x.1≠y.1 at e
  let ok (i : Fin n) := (channel n).read i x=(channel n).read i y
  have per (i j : Fin n) (u : ok i) (w : ok j) : q∣2*(j.val-i.val) := by
    by_cases k : j.val≤i.val
    · rw [Nat.sub_eq_zero_of_le k,Nat.mul_zero]
      exact Nat.dvd_zero _
    apply Nat.dvd_trans d
    apply v
    intro t
    change view n (fun j => j<n) x.2.val x.1 ⟨i.val,i.isLt⟩ =
      view n (fun j => j<n) y.2.val y.1 ⟨i.val,i.isLt⟩ at u
    change view n (fun j => j<n) x.2.val x.1 ⟨j.val,j.isLt⟩ =
      view n (fun j => j<n) y.2.val y.1 ⟨j.val,j.isLt⟩ at w
    cases ex : x.1 <;> cases ey : y.1
    · exact False.elim (e (ex.trans ey.symm))
    · rw [ex,ey] at u w
      let z := t+n+n-2*i.val
      have l := projection g y.2.property x.2.property i.val i.isLt
        (fun t h => congrFun u.symm ⟨t,h⟩) z
      have r := projection g y.2.property x.2.property j.val j.isLt
        (fun t h => congrFun w.symm ⟨t,h⟩) z
      have eq := r.symm.trans l
      rw [show z+2*j.val=(t+2*(j.val-i.val))+n+n by unfold z;omega,
        show z+2*i.val=t+n+n by unfold z;omega,x.2.property.cyc,x.2.property.cyc,
        x.2.property.cyc,x.2.property.cyc] at eq
      exact eq
    · rw [ex,ey] at u w
      have l := projection g x.2.property y.2.property i.val i.isLt
        (fun t v => congrFun u ⟨t,v⟩) (t+2*(j.val-i.val))
      have r := projection g x.2.property y.2.property j.val j.isLt
        (fun t v => congrFun w ⟨t,v⟩) t
      rw [show t+2*(j.val-i.val)+2*i.val=t+2*j.val by omega] at l
      exact l.trans r.symm
    exact False.elim (e (ex.trans ey.symm))
  by_cases any : ∃ i, ok i
  · obtain ⟨j,l⟩ := any
    exact ⟨2*j.val%q,fun i u => diffMod _ _ _ (per i j u l) (per j i l u)⟩
  exact ⟨0,fun i u => False.elim (any ⟨i,u⟩)⟩

-- Both opponents are constructed against one and the same central world.
theorem twoPhases (g : 3≤n) (a : 3≤q) (d : q∣n) :
    ∃ x : World n, ∀ r, ∃ y, opposed (channel n) x y ∧
      ∀ i : Fin n, 2*i.val%q=r → (channel n).read i x=(channel n).read i y := by
  have h := legalRegular a d
  refine ⟨⟨true,_,h⟩,?_⟩
  intro r
  have z := shifted (by omega : 0<n) h (n-r)
  refine ⟨⟨false,_,z⟩,(by decide : true≠false),?_⟩
  intro i k
  have eq := Nat.mod_add_div (2*i.val) q
  rw [k] at eq
  have b := Nat.le_of_dvd (by omega : 0<n) d
  have v := Nat.mod_lt (2*i.val) (by omega : 0<q)
  funext t
  change listen n (row n (regular q) true 0) i.val t.val =
    listen n (row n (Nine.Sep.skip (regular q) (n-r)) false 0) i.val t.val
  rw [tap g h true _ _ i.isLt,tap g z false _ _ i.isLt]
  change regular q (t.val+(n-i.val))=regular q (t.val+i.val+(n-r))
  rw [show t.val+i.val+(n-r)=t.val+(n-i.val)+(2*i.val/q)*q by
        rw [Nat.mul_comm (2*i.val/q)];omega, Nine.Sep.cycles (regularPeriod q)]

theorem weightLE {I : Type} {f k : I → Nat} (l : List I)
    (h : ∀ i, f i≤k i) : weight f l≤weight k l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i t ih => exact Nat.add_le_add (h i) ih

theorem equalFace (x y : World n) (s : List (Fin n)) :
    weight (outsideBoth (channel n) x y y) s = dist (channel n) x y s := by
  induction s with
  | nil => rfl
  | cons i t ih =>
    rw [weight,dist,ih]
    simp [outsideBoth,miss]

theorem equivalence (g : 3≤n) (c : basis n B) {b h : Nat} (d : enough (channel n) s b h) :
    escape (channel n) s h ↔ doubleCover s B h := by
  constructor
  · intro v q m r z
    obtain ⟨x,f⟩ := twoPhases g (c.1 q m).1 (c.1 q m).2
    obtain ⟨y,u,k⟩ := f r
    obtain ⟨w,l,t⟩ := f z
    have low : h<weight (outsideBoth (channel n) x y w) s := by
      by_cases eq : y=w
      · subst w
        rw [equalFace]
        have := d x y u;omega
      exact v _ _ _ u l eq
    apply Nat.lt_of_lt_of_le low
    apply weightLE
    intro i
    unfold outsideBoth
    split
    · exact Nat.zero_le _
    rename_i no
    unfold faces
    split
    · rename_i e
      rcases e with e|e
      · exact False.elim (no (.inl (k i e)))
      exact False.elim (no (.inr (t i e)))
    omega
  intro v x y z a b' _
  obtain ⟨q,m,k⟩ := singleClass g c x
  obtain ⟨r,e⟩ := k y a
  obtain ⟨j,f⟩ := k z b'
  apply Nat.lt_of_lt_of_le (v q m r j)
  apply weightLE
  intro i
  unfold faces
  split
  · exact Nat.zero_le _
  rename_i no
  unfold outsideBoth
  split
  · rename_i p
    rcases p with p|p
    · exact False.elim (no (.inl (e i p)))
    exact False.elim (no (.inr (f i p)))
  omega
end Geometry
