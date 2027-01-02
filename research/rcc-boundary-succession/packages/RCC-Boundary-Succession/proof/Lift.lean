import RingRead
namespace Panel
open Arrow Arrow.Higher ReadGame
open scoped Classical
variable {I W Y : Type} {k n N : Nat}

-- Enumerate an indexed block without passing an oracle to the reader.
def block : {j : Nat} → (Fin j → I) → List I
  | 0, _ => []
  | j+1, f => f 0 :: block (fun i : Fin j => f i.succ)

theorem size (f : Fin k → I) : (block f).length=k := by
  induction k with
  | zero => rfl
  | succ k h => rw [block,List.length_cons,h]

theorem member (f : Fin k → I) (u : I) :
    u ∈ block f ↔ ∃ i, f i=u := by
  induction k with
  | zero => simp [block];exact fun i => Fin.elim0 i
  | succ k h =>
    rw [block,List.mem_cons,h]
    constructor
    · rintro (rfl|⟨i,e⟩)
      · exact ⟨0,rfl⟩
      exact ⟨i.succ,e⟩
    rintro ⟨i,rfl⟩
    induction i using Fin.cases with
    | zero => exact .inl rfl
    | succ i => exact .inr ⟨i,rfl⟩

theorem separate (f : Fin k → I) (unique : ∀ i j, f i=f j → i=j) :
    (block f).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k h =>
    rw [block,List.nodup_cons,member]
    constructor
    · rintro ⟨i,e⟩
      exact Fin.succ_ne_zero i (unique _ _ e)
    exact h _ (fun i j e => Fin.succ_inj.mp (unique _ _ e))

theorem cap [DecidableEq Y] (C : System W I Y) (f : Fin k → I) (r : Fin k) (x y : W)
    (same : ∀ i, i≠r → C.read (f i) x=C.read (f i) y) : dist C x y (block f)≤1 := by
  induction k with
  | zero => exact Fin.elim0 r
  | succ k h =>
    rw [block,dist]
    induction r using Fin.cases with
    | zero =>
      have v : dist C x y (block (fun i : Fin k => f i.succ))=0 := by
        apply (aligned ..).mpr
        intro z hz
        obtain ⟨i,rfl⟩ := (member ..).mp hz
        exact same i.succ i.succ_ne_zero
      rw [v];unfold miss;split <;> omega
    | succ r =>
      rw [miss,if_pos (same _ (Ne.symm r.succ_ne_zero)),Nat.zero_add]
      exact h _ r (fun i ne => same i.succ (fun z => ne (Fin.succ_inj.mp z)))

def cover (n N : Nat) :=
  n∣N ∧ ∀ p, 3≤p → p∣N → ∃ q, 3≤q ∧ q∣n ∧ q∣p

theorem double (four : 4∣n) (g : cover n N) : cover n (2*N) := by
  refine ⟨Nat.dvd_mul_left_of_dvd g.1 2,?_⟩
  rintro p hp ⟨t,e⟩
  by_cases a : t%2=0
  · have k : p∣N := by
      refine ⟨t/2,?_⟩
      rw [show t=2*(t/2) by omega] at e
      rw [Nat.mul_left_comm] at e
      omega
    exact g.2 _ hp k
  have eq : p*t=p*2*(t/2)+p := by
    rw [Nat.mul_assoc,Nat.mul_comm 2,← Nat.mul_succ]
    congr 1;omega
  rw [show p*2*(t/2)=p*(t/2)*2 by ac_rfl] at eq
  have h : p=2*(p/2) := by omega
  by_cases small : p<6
  · exact ⟨4,by decide,four,by rw [show p=4 by omega]; decide⟩
  have k : p/2∣N := by
    refine ⟨t,?_⟩
    rw [h,Nat.mul_assoc] at e;omega
  obtain ⟨q,lo,d,j⟩ := g.2 _ (by omega) k
  exact ⟨q,lo,d,Nat.dvd_trans j ⟨2,by omega⟩⟩

theorem wide (four : 4∣n) (d : Nat) : ∃ N, cover n N ∧ d*n≤N := by
  induction d with
  | zero => exact ⟨n,⟨Nat.dvd_refl _,fun p e h => ⟨p,e,h,Nat.dvd_refl _⟩⟩,by simp⟩
  | succ d h =>
    by_cases z : d=0
    · exact ⟨n,⟨Nat.dvd_refl _,fun p e a => ⟨p,e,a,Nat.dvd_refl _⟩⟩,by simp [z]⟩
    obtain ⟨m,r,a⟩ := h
    have := Nat.le_mul_of_pos_left n (by omega : 0<d)
    exact ⟨2*m,double four r,by rw [Nat.succ_mul];omega⟩

theorem fourWitness (k : Nat) : 4∣(witness k).n := by
  induction k with
  | zero => exact (by decide : 4∣12)
  | succ k h => exact Nat.dvd_mul_right_of_dvd h _
end Panel
