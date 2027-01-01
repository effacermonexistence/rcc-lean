import Array
namespace Panel
open Arrow Arrow.Trains Arrow.Higher ReadGame
open scoped Classical
variable {k N d : Nat} (L : Layout k)

theorem columnLaw (g : 3≤N) (ok : cover L.n N) (j : Fin k) :
    ∃ x y : World N, (channel N).value x≠(channel N).value y ∧
    ∀ r (h : (r+1)*L.n≤N) i,
     ((channel N).read (pin L r h i) x = (channel N).read (pin L r h i) y ↔ i≠j) := by
  obtain ⟨p,a,b,w⟩ := L.missing j
  have v := legalRegular a (Nat.dvd_trans b ok.1)
  let x : World N := ⟨true,_,v⟩
  let y : World N := ⟨false,_,v⟩
  have ne : (channel N).value x≠(channel N).value y := by exact (by decide : true≠false)
  refine ⟨x,y,ne,?_⟩
  intro r h
  have localEq (i : Fin k) (u : i≠j) :
      (channel N).read (pin L r h i) x = (channel N).read (pin L r h i) y := by
    let z := pin L r h i
    have hi := z.isLt
    have q : p∣2*z.val := by
      change p∣2*(r*L.n+L.site i)
      rw [Nat.mul_add]
      exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd b r) 2) (w i u)
    have per := scale (regularPeriod p) q
    funext t
    change listen N (row N (regular p) true 0) z.val t.val =
      listen N (row N (regular p) false 0) z.val t.val
    rw [tap g v true _ _ hi,tap g v false _ _ hi]
    have e := per (t.val+(N-z.val))
    rw [show t.val+(N-z.val)+2*z.val=t.val+z.val+N by omega,v.cyc] at e
    exact e.symm
  intro i
  refine ⟨?_,localEq i⟩
  rintro eq rfl
  have m := rowWorks L g ok r h x y ne
  have z : dist (channel N) x y (block (pin L r h))=0 := by
    apply (aligned ..).mpr
    intro u hu
    obtain ⟨a,rfl⟩ := (member ..).mp hu
    by_cases e : a=i
    · subst a;exact eq
    exact localEq a e
  omega

theorem identify (hd : d*L.n≤N) (i : Fin N) (v : i ∈ array L d hd) :
    ∃ r, ∃ (h : (r+1)*L.n≤N), ∃ j, pin L r h j=i := by
  induction d with
  | zero => simp [array] at v
  | succ r ih =>
    rw [array,List.mem_append] at v
    rcases v with w|w
    · exact ⟨r,hd,(member ..).mp w⟩
    exact ih _ w

theorem tightColumn (hd : d*L.n≤N) (x y : World N) (j : Fin k)
    (u : ∀ r (h : (r+1)*L.n≤N) i, i≠j →
       (channel N).read (pin L r h i) x=(channel N).read (pin L r h i) y) :
    dist (channel N) x y (array L d hd)≤d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [array,across]
    have e := cap (channel N) (pin L r hd) j x y (u r hd)
    have a := ih (by rw [Nat.succ_mul] at hd;omega)
    omega

def critical (s : List (Fin N)) (b h : Nat) :=
  ∀ i t, s.Perm (i::t) → ∀ m, ¬can (channel N) t b h m

theorem indispensable (g : 3≤N) (ok : cover L.n N) (b h : Nat)
    (hd : (2*b+h+1)*L.n≤N) : critical (array L (2*b+h+1) hd) b h := by
  intro i t perm m possible
  have mem := perm.mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨r,u,j,rfl⟩ := identify L hd i mem
  obtain ⟨x,y,ne,pair⟩ := columnLaw L g ok j
  have top := tightColumn L hd x y j (fun a z k => (pair a z k).mpr)
  have bot := necessity _ possible x y ne
  have diff : (channel N).read (pin L r u j) x≠(channel N).read (pin L r u j) y :=
    fun e => ((pair _ _ _).mp e) rfl
  rw [permutation _ x y perm,dist,miss,if_neg diff] at top
  omega

theorem design (k b h : Nat) :
    ∃ (n : Nat) (s : List (Fin n)), 3≤n ∧ 4∣n ∧ s.Nodup ∧
    s.length=(2*b+h+1)*(k+2) ∧ critical s b h ∧
    ∀ m, (can (channel n) s b h m ↔ 3*b+2+h≤m) := by
  let L := witness k
  let d := 2*b+h+1
  obtain ⟨n,c,w⟩ := wide (fourWitness k) d
  have base := L.cells
  have q := Nat.le_mul_of_pos_left L.n (by unfold d;omega : 0<d)
  change d*L.n≤n at w
  have g : 3≤n := by omega
  have four := Nat.dvd_trans (fourWitness k) c.1
  let s := array L d w
  obtain ⟨len,nd⟩ := geometry L w
  refine ⟨n,s,g,four,nd,len,indispensable L g c b h w,?_⟩
  intro m
  rw [frontier g four]
  exact ⟨And.right,fun ok => ⟨fun x y ne => separation L g c w x y ne,ok⟩⟩
end Panel
