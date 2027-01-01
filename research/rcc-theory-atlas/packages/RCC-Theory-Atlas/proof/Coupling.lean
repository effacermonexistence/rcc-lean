import Mind
import CutsAndRates

/- A switched, nonnegative, discrete two-layer interpretation of DLCA-U.
   The switch model is our additional question, not part of the text. -/
namespace AtlasCoupling
open AtlasMind.DLCA
structure Row where
  diag : Nat
  link : Nat
  deriving Repr, DecidableEq

def spare (m : Nat) (r : Row) := m-r.diag
def dominates (m : Nat) (r s : Row) :=
  s.link*spare m r ≤ r.link*spare m s
def regular (m : Nat) (xs : List Row) := ∀ x, x∈xs → x.diag < m
def mixOK (m : Nat) (xs ys : List Row) :=
  ∀ r, r∈xs → ∀ s, s∈ys → r.link*s.link < spare m r*spare m s
def norm (m x y : Nat) (r : Row) := r.diag*x+r.link*y<m*x
def common (m : Nat) (xs ys : List Row) :=
  ∃ x y : Nat, 0<x ∧ 0<y ∧ (∀ r, r∈xs → norm m x y r) ∧ (∀ s, s∈ys → norm m y x s)

theorem trans {m : Nat} {r s t : Row} (h : s.diag<m)
    (a : dominates m r s) (b : dominates m s t) : dominates m r t := by
  unfold dominates at *
  apply Nat.le_of_mul_le_mul_right _ (show 0<spare m s from Nat.sub_pos_of_lt h)
  calc
    _ = t.link*spare m s*spare m r := by ac_rfl
    _ ≤ s.link*spare m t*spare m r := Nat.mul_le_mul_right _ b
    _ = s.link*spare m r*spare m t := by ac_rfl
    _ ≤ r.link*spare m s*spare m t := Nat.mul_le_mul_right _ a
    _ = _ := by ac_rfl

theorem peak (m : Nat) (xs : List Row) (ok : regular m xs) (e : xs≠[]) :
    ∃ r, r∈xs ∧ ∀ s, s∈xs → dominates m r s := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs=[]
    · subst xs;exact ⟨x,by simp,fun y g => by simp at g;subst y;exact Nat.le_refl _⟩
    obtain ⟨z,k,l⟩ := ih (fun a b => ok a (List.mem_cons_of_mem _ b)) h
    rcases Nat.le_total (z.link*spare m x) (x.link*spare m z) with left|right
    · refine ⟨x,by simp,?_⟩
      intro a b
      rcases List.mem_cons.mp b with rfl|j
      · exact Nat.le_refl _
      exact trans (ok _ (List.mem_cons_of_mem _ k)) left (l a j)
    refine ⟨z,List.mem_cons_of_mem _ k,?_⟩
    intro a b
    rcases List.mem_cons.mp b with rfl|j
    · exact right
    exact l a j

theorem ratio (m x y : Nat) (r : Row) :
    norm m x y r ↔ r.link*y < spare m r*x := by
  unfold norm spare
  rw [Nat.sub_mul];omega

theorem inheritWeight {m x y : Nat} {r s : Row}
    (regS : s.diag<m) (ok : norm m x y r) (d : dominates m r s) :
    norm m x y s := by
  apply (ratio ..).mpr
  apply Nat.lt_of_mul_lt_mul_right (a:=spare m r)
  calc
    _ = s.link*spare m r*y := by ac_rfl
    _ ≤ r.link*spare m s*y := Nat.mul_le_mul_right _ d
    _ = r.link*y*spare m s := by ac_rfl
    _ < spare m r*x*spare m s :=
      Nat.mul_lt_mul_of_pos_right ((ratio ..).mp ok) (Nat.sub_pos_of_lt regS)
    _ = _ := by ac_rfl

theorem exact (m : Nat) (xs ys : List Row) (hx : regular m xs) (hy : regular m ys)
    (xok : xs≠[]) (yok : ys≠[]) : common m xs ys ↔ mixOK m xs ys := by
  constructor
  · rintro ⟨x,y,p,q,r,s⟩ i u j v
    exact (threshold _ _ _ _ _ (hx i u) (hy j v)).mp
      ⟨x,y,p,q,r i u,by rw [Nat.add_comm];exact s j v⟩
  intro ok
  obtain ⟨r,a,u⟩ := peak _ _ hx xok
  obtain ⟨s,b,v⟩ := peak _ _ hy yok
  obtain ⟨x,y,p,q,g,h⟩ :=
    (threshold _ _ _ _ _ (hx r a) (hy s b)).mpr (ok r a s b)
  rw [Nat.add_comm] at h
  exact ⟨x,y,p,q,fun i k => inheritWeight (hx i k) g (u i k),
    fun j k => inheritWeight (hy j k) h (v j k)⟩

abbrev Mode := Row × Row
def inside (xs ys : List Row) (a : Mode) := a.1∈xs ∧ a.2∈ys
def applyM (a : Mode) (z : Nat × Nat) :=
  step a.1.diag a.2.diag a.1.link a.2.link z
def run (a : Nat → Mode) (z : Nat × Nat) : Nat → Nat × Nat
  | 0 => z
  | n+1 => applyM (a n) (run a z n)

theorem uniform (m x y : Nat) (i j : Row) (h : norm m x y i) (g : norm m y x j)
    (p : 0<x) (q : 0<y) :
    let c := x*y
    c*(i.diag*x+i.link*y) ≤ (c*m-1)*x ∧
    c*(j.diag*y+j.link*x) ≤ (c*m-1)*y := by
  unfold norm at h g
  rw [Nat.add_comm] at g
  obtain ⟨k,u,l,r⟩ := common_factor m i.diag j.diag i.link j.link x y p q h g
  rw [Nat.add_comm (j.link*x)] at r
  exact ⟨Nat.le_trans l (Nat.mul_le_mul_right x (by omega)),
    Nat.le_trans r (Nat.mul_le_mul_right y (by omega))⟩

theorem switching {m : Nat} {xs ys : List Row} (ok : common m xs ys) (hm : 0<m) :
    ∃ x y c k : Nat, 0<x ∧ 0<y ∧ 0<c ∧ k<c*m ∧
      ∀ (a : Nat → Mode), (∀ i, inside xs ys (a i)) →
      ∀ z : Nat × Nat, z.1≤x → z.2≤y → ∀ n,
        c^n*(run a z n).1≤k^n*x ∧ c^n*(run a z n).2≤k^n*y := by
  obtain ⟨x,y,p,q,f,g⟩ := ok
  let c := x*y
  let k := c*m-1
  have t : 0<c := Nat.mul_pos p q
  have r := Nat.mul_pos t hm
  refine ⟨x,y,c,k,p,q,t,by unfold k;omega,?_⟩
  intro a h z l e n
  induction n with
  | zero => simpa [run] using And.intro l e
  | succ n ih =>
    have w := uniform m x y (a n).1 (a n).2 (f _ (h n).1) (g _ (h n).2) p q
    simp only [Nat.pow_succ,run,applyM,step]
    rw [Nat.add_comm ((a n).2.link*_)]
    exact ⟨row_bound _ _ _ _ _ _ _ _ _ _ ih.1 ih.2 w.1,
      row_bound _ _ _ _ _ _ _ _ _ _ ih.2 ih.1 w.2⟩

-- If arbitrary row recombinations are actually permitted, failing
-- even one pair gives a nondecreasing positive trajectory.
theorem noDecrease (m : Nat) (r s : Row) (p : r.diag<m) (q : s.diag<m)
    (bad : spare m r*spare m s ≤ r.link*s.link) :
    ∃ z : Nat × Nat, 0<z.1 ∧ 0<z.2 ∧
      ∀ n, m^n*z.1 ≤ (run (fun _ => (r,s)) z n).1 ∧
           m^n*z.2 ≤ (run (fun _ => (r,s)) z n).2 := by
  let x := m-s.diag+r.link
  let y := m-r.diag+s.link
  have a : m*x ≤ r.diag*x+r.link*y := by
    have j := row_balance m r.diag s.diag r.link s.link p
    unfold spare at bad
    unfold x y;omega
  have b : m*y ≤ s.diag*y+s.link*x := by
    have j := row_balance m s.diag r.diag s.link r.link q
    rw [Nat.mul_comm (m-s.diag),Nat.mul_comm s.link r.link] at j
    unfold spare at bad
    unfold x y;omega
  refine ⟨(x,y),Nat.add_pos_left (Nat.sub_pos_of_lt q) _,Nat.add_pos_left (Nat.sub_pos_of_lt p) _,?_⟩
  intro n
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have grow (i j h k z t : Nat) (l : m*z≤i*z+j*t) (a1 : m^n*z≤h) (a2 : m^n*t≤k) :
        m^(n+1)*z≤i*h+j*k := by
      calc
        _ = m^n*(m*z) := by rw [Nat.pow_succ,Nat.mul_assoc]
        _ ≤ m^n*(i*z+j*t) := Nat.mul_le_mul_left _ l
        _ = i*(m^n*z)+j*(m^n*t) := by rw [Nat.mul_add];ac_rfl
        _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ a2)
    exact ⟨grow _ _ _ _ _ _ a ih.1 ih.2,
      Nat.le_trans (grow _ _ _ _ _ _ b ih.2 ih.1) (Nat.le_of_eq (Nat.add_comm ..))⟩
end AtlasCoupling
