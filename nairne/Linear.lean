import Growth
namespace Oxford
-- Only external number theory used. Fixed bases, polynomial relative gap.
def PowerGap := ∃ D : Nat, ∀ d a : Nat, 0<d → a≤d →
    3^a ≤ 2^d → 2^d ≤ (2*d)^D * (2^d-3^a)

theorem scales (B k C : Nat) (hb : B≤k) (hk : 6≤k) :
    let N := 2^(8*k)
    let L := B*k
    let R := N*L
    let G := 2^(C*k)
    2*(2^(k+k)*(L*L+1)) ≤ N ∧ R ≤ 2^(10*k) ∧
    2*((6*(3*R*G)+1)*L) ≤ 2^((C+20)*k) ∧ 4*R ≤ 2^((C+20)*k) := by
  intro N L R G
  have z := Nat.lt_two_pow_self (n:=k)
  have l : L ≤ 2^(2*k) := by
    rw [show 2*k=k+k by omega,Nat.pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  have w : L*L ≤ 2^(4*k) := by
    rw [show 4*k=2*k+2*k by omega,Nat.pow_add];exact Nat.mul_le_mul l l
  have r : R ≤ 2^(10*k) := by
    rw [show 10*k=8*k+2*k by omega,Nat.pow_add];exact Nat.mul_le_mul_left N l
  refine ⟨?_,r,?_,?_⟩
  · have q : L*L+1 ≤ 2^(4*k+1) := by
      have : 0<2^(4*k) := Nat.pow_pos (by decide)
      rw [Nat.pow_succ];omega
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ q))
    rw [←Nat.pow_add,Nat.mul_comm 2,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have g : R*G ≤ 2^(10*k+C*k) := by
      rw [Nat.pow_add]; exact Nat.mul_le_mul_right G r
    have p : 0<2^(10*k+C*k) := Nat.pow_pos (by decide)
    have q : 6*(3*R*G)+1 ≤ 2^(10*k+C*k+5) := by
      rw [Nat.mul_assoc 3,Nat.pow_add,show (2:Nat)^5=32 by decide];omega
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul q l))
    rw [←Nat.pow_add,Nat.mul_comm 2,←Nat.pow_succ,Nat.add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply Nat.le_trans (Nat.mul_le_mul_left 4 r)
    rw [show 4=2^2 by decide,←Nat.pow_add,Nat.add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem linear (b e x m : S) (o : Orbit b e x m) (gap : PowerGap) :
    ∃ c n : Nat, 0<c ∧ ∀ h : Nat, n≤h → h ≤ c*x h ∧ x h ≤ 4*h := by
  obtain ⟨D,gd⟩ := gap
  let C := 11*D
  let B := 2*(C+20)
  have hp : 0<B := by unfold B;omega
  refine ⟨48*B*B,2^(B*B),Nat.mul_pos (Nat.mul_pos (by decide) hp) hp,?_⟩
  intro h hbig
  have hh : 0<h := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hbig
  let k := h.log2/B+2
  have bb := (Nat.le_log2 (by omega : h≠0)).mpr hbig
  have lb := (Nat.le_div_iff_mul_le hp).mpr bb
  have bk : B ≤ k := Nat.le_trans lb (Nat.le_add_right _ _)
  have hk : 6≤k := by unfold B at bk;omega
  have lo : 2^((C+20)*k) ≤ h := by
    apply (Nat.le_log2 (by omega : h≠0)).mp
    have z := Nat.div_mul_le_self h.log2 B
    have tw : 2≤B := by unfold B;omega
    have zz := Nat.mul_le_mul_left (C+20) (show 2≤h.log2/B by omega)
    rw [Nat.mul_comm _ B] at z
    change 2*(C+20)*(h.log2/B) ≤ h.log2 at z
    rw [Nat.mul_assoc] at z
    unfold k
    rw [Nat.mul_add]
    omega
  have sh : 2+2*h < 2^(B*k) := by
    have t := Nat.lt_log2_self (n:=h)
    have v : h.log2 < (h.log2/B+1)*B := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul,Nat.mul_comm _ B] at v
    have z' : 2^(h.log2+1+2) ≤ 2^(B*k) := by
      apply Nat.pow_le_pow_right (by decide)
      unfold k;rw [Nat.mul_add];have : 2≤B := by unfold B;omega
      omega
    rw [Nat.pow_add _ _ 2,show (2:Nat)^2=4 by decide] at z'
    omega
  obtain ⟨room,r,en,ti⟩ := scales B k C bk hk
  have p : Sep (2^(8*k)*(B*k)) (2^(C*k)) := by
    intro d a hd dr ad g
    apply Nat.le_trans (gd d a hd ad g)
    apply Nat.mul_le_mul_right
    rw [show C*k=11*k*D by unfold C;ac_rfl,Nat.pow_mul]
    apply Nat.pow_le_pow_left
    have u := Nat.mul_le_mul_left 2 (Nat.le_trans dr r)
    rw [Nat.mul_comm 2 (2^_),←Nat.pow_succ] at u
    exact Nat.le_trans u (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨mainBound o B k _ h _ hp (by omega) room p sh (Nat.le_trans en lo) (Nat.le_trans ti lo),
      by have := (bounds o h).2; omega⟩
end Oxford
#print axioms Oxford.linear
