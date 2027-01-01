import Lift
namespace Panel
open Arrow Arrow.Trains Arrow.Higher ReadGame
open scoped Classical
variable {k N d : Nat} (L : Layout k)
def pin (r : Nat) (h : (r+1)*L.n≤N) (i : Fin k) : Fin N :=
  ⟨r*L.n+L.site i,by have := (L.inside i).2;rw [Nat.succ_mul] at h;omega⟩

def array : (r : Nat) → r*L.n≤N → List (Fin N)
  | 0,_ => []
  | r+1,h => block (pin L r h) ++ array r (by rw [Nat.succ_mul] at h;omega)

theorem contained (hd : d*L.n≤N) (i : Fin N) (m : i ∈ array L d hd) : i.val<d*L.n := by
  induction d with
  | zero => simp [array] at m
  | succ r a =>
    rw [array,List.mem_append] at m
    rw [Nat.succ_mul]
    rcases m with x|x
    · obtain ⟨j,rfl⟩ := (member ..).mp x
      exact Nat.add_lt_add_left (L.inside j).2 _
    have := a _ x
    omega

theorem geometry (hd : d*L.n≤N) :
    (array L d hd).length=d*k ∧ (array L d hd).Nodup := by
  induction d with
  | zero => simp [array]
  | succ r a =>
    have h : r*L.n≤N := by rw [Nat.succ_mul] at hd;omega
    obtain ⟨len,uniq⟩ := a h
    rw [array,List.length_append,size,len,Nat.succ_mul]
    refine ⟨by omega,List.pairwise_append.mpr ⟨separate _ ?_,uniq,?_⟩⟩
    · intro i j same
      have e := congrArg Fin.val same
      exact distinct L i j (Nat.add_left_cancel e)
    intro i u j v
    obtain ⟨x,rfl⟩ := (member ..).mp u
    intro same
    subst j
    have e := contained L h _ v
    unfold pin at e;simp at e;omega

theorem rowWorks (g : 3≤N) (ok : cover L.n N) (r : Nat) (h : (r+1)*L.n≤N)
    (x y : World N) (ne : (channel N).value x≠(channel N).value y) :
    0<dist (channel N) x y (block (pin L r h)) := by
  let S := fun i => ∃ j, r*L.n+L.site j=i
  have valid : ∀ i, S i → i<N := by
    rintro i ⟨j,rfl⟩;exact (pin L r h j).isLt
  apply Nat.pos_of_ne_zero
  intro zero
  have same := (aligned ..).mp zero
  have mem (j) : S (r*L.n+L.site j) := ⟨j,rfl⟩
  have e : view N S x.2.val x.1=view N S y.2.val y.1 := by
    funext j
    rcases j with ⟨i,⟨a,rfl⟩⟩
    exact same (pin L r h a) ((member ..).mpr ⟨a,rfl⟩)
  have bad : aliases N S := by
    change x.1≠y.1 at ne
    cases dx : x.1 <;> cases dy : y.1
    · exact False.elim (ne (dx.trans dy.symm))
    · rw [dx,dy] at e
      exact sound g valid y.2.property x.2.property e.symm
    · rw [dx,dy] at e
      exact sound g valid x.2.property y.2.property e
    exact False.elim (ne (dx.trans dy.symm))
  obtain ⟨p,hp,pN,split⟩ := bad
  obtain ⟨q,l,a,b⟩ := ok.2 p hp pN
  have u : q∣2 := by
    apply L.span q 2 (Nat.dvd_mul_left_of_dvd a 2)
    intro i j
    have v := Nat.dvd_trans b (split _ _ (mem i) (mem j))
    rw [Nat.add_sub_add_left] at v
    exact v
  have := Nat.le_of_dvd (by decide : 0<2) u
  omega

theorem separation (g : 3≤N) (ok : cover L.n N) (hd : d*L.n≤N)
    (x y : World N) (ne : (channel N).value x≠(channel N).value y) :
    d≤dist (channel N) x y (array L d hd) := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have a := rowWorks L g ok r hd x y ne
    have b := ih (by rw [Nat.succ_mul] at hd;omega)
    rw [array,across]
    omega
end Panel
