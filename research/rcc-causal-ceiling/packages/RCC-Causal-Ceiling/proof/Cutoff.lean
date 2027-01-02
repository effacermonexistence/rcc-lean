import Lineage
namespace Lineage
open TraceBudget
variable {K : Type} (R : Menu K) {s : List K} {x : K} {n : Nat}

def mature (n : Nat) (x : K) := ∀ j, level R j x ≤ level R n x
def first (j : Nat) (x : K) := mature R (j+1) x ∧ ¬mature R j x

theorem older {j} (l : n≤j) (h : mature R n x) : mature R j x :=
  fun k => Nat.le_trans (h k) (inc R l _)

theorem spent {c u y} (v : active R s x) (r : (c,u)∈R x) (m : y∈u) :
    active R s y := by
  obtain ⟨j,t,k,l⟩ := v
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp l
  exact ⟨_,_,cat _ k (single _ (Rewrite.issue a b r)),by simp [m]⟩

theorem inSeed {y} (h : y∈s) : active R s y := ⟨_,_,.nil _,h⟩

theorem saturates {b} (k : cap (Rewrite R) s b) (t : active R s x) :
    ∃ n, mature R n x := by
  obtain ⟨c,u,h,m⟩ := t
  have ub : cap (Rewrite R) u b := by
    intro a y q
    have := k _ _ (cat _ h q);omega
  have one : cap (Rewrite R) [x] b := by
    apply (depthIff ..).mpr
    intro n
    have f := (depthIff ..).mp ub n
    have l := credit m (level R n)
    simpa [total] using Nat.le_trans l f
  obtain ⟨j,t',y,e⟩ := attainable _ one
  obtain ⟨n,v⟩ := finiteHeight R e
  simp [total] at v
  exact ⟨n,fun a => Nat.le_trans (by simpa [total] using (depthIff ..).mp t' a) v⟩

theorem raises {v w : K → Nat} {u : List K} {i : K}
    (l : ∀ j, w j≤v j) (h : i∈u) (b : total v u ≤ total w u) : v i≤w i := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp h
  rw [add,add,total,total] at b
  have := totalMono p (fun j _ => l j)
  have := totalMono q (fun j _ => l j)
  omega

-- If the first optimizing height is k+2, some child first optimizes
-- at k+1. Consuming the parent never makes an inactive child relevant.
theorem predecessor {k} (v : active R s x) (b : first R (k+1) x) :
    ∃ y, active R s y ∧ first R k y := by
  classical
  have l : level R (k+1) x < level R (k+2) x := by
    apply Nat.lt_of_not_ge
    exact fun t => b.2 (fun i => Nat.le_trans (b.1 i) t)
  have eq : best (level R (k+1)) (R x) = level R (k+2) x := by
    have step : level R (k+2) x =
        max (level R (k+1) x) (best (level R (k+1)) (R x)) := rfl
    omega
  obtain ⟨c,u,h,j⟩ := chosen (level R (k+1)) (R x) (by omega)
  have child (y) (m : y∈u) : mature R (k+1) y := by
    intro d
    let w := max d (k+1)
    have ht : c+total (level R w) u ≤ level R (k+2) x :=
      Nat.le_trans (earns R h w) (b.1 _)
    have bound : total (level R w) u ≤ total (level R (k+1)) u := by omega
    exact Nat.le_trans (inc R (Nat.le_max_left ..) _)
      (raises (fun i => inc R (Nat.le_max_right ..) i) m bound)
  apply Classical.byContradiction
  intro bad
  have all (i) (m : i∈u) : level R (k+1) i≤level R k i := by
    have z : mature R k i := Classical.byContradiction fun e =>
      bad ⟨_,spent R v h m,child i m,e⟩
    exact z _
  have := totalMono u all
  have := earns R h k
  omega

theorem lengthBound [DecidableEq K] (k : Nat) (L : List K)
    (h : ∀ j, j≤k → ∀ y, active R s y → first R j y → y∈L)
    (v : active R s x) (b : first R k x) : k+1≤L.length := by
  induction k generalizing x L with
  | zero => exact List.length_pos_of_mem (h _ (Nat.le_refl _) _ v b)
  | succ k ih =>
    have q := h _ (Nat.le_refl _) _ v b
    obtain ⟨y,m,e⟩ := predecessor R v b
    have less : ∀ j, j≤k → ∀ z, active R s z → first R j z → z∈L.erase x := by
      intro j d z a f
      have ne : z≠x := by
        intro u
        subst z
        exact b.2 (older R (by omega) f.1)
      exact (List.mem_erase_of_ne ne).mpr (h j (by omega) z a f)
    have k1 := ih _ less m e
    rw [List.length_erase_of_mem q] at k1
    omega

theorem cutoff {b} (L : List K) (covers : ∀ i, active R s i → i∈L)
    (p : cap (Rewrite R) s b) (u : active R s x) :
    mature R L.length x := by
  classical
  obtain ⟨n,h,l⟩ := Nine.TDR.least _ (saturates R p u)
  have k : n≤L.length := by
    cases n with
    | zero => omega
    | succ j =>
      have a : first R j x := ⟨h,fun g => by have := l _ g;omega⟩
      exact lengthBound R j L (fun _ _ i t _ => covers i t) u a
  exact older R k h

-- Kinds may be covered by a larger finite list. Unreachable production
-- rules are not required to satisfy inequalities.
theorem testIff (L : List K) (covers : ∀ i, active R s i → i∈L) :
    (∃ b, cap (Rewrite R) s b) ↔ prices R s (level R L.length) := by
  constructor
  · rintro ⟨b,h⟩ i v a u q
    exact Nat.le_trans (earns R q L.length) (cutoff R L covers h v _)
  exact fun g => ⟨_,soundPrices R s g⟩

theorem exactBudget (L : List K) (covers : ∀ i, active R s i → i∈L)
    (ok : prices R s (level R L.length)) :
    exactAt (Rewrite R) s (total (level R L.length) s) :=
  ⟨soundPrices R s ((testIff R L covers).mp ⟨_,soundPrices R s ok⟩),
    sumWitness R s _ (realize R L.length)⟩

theorem tightIff (L : List K) (covers : ∀ i, active R s i → i∈L) (B : Nat) :
    cap (Rewrite R) s B ↔ prices R s (level R L.length) ∧ total (level R L.length) s≤B := by
  constructor
  · intro p;exact ⟨(testIff R L covers).mp ⟨_,p⟩,(depthIff ..).mp p _⟩
  rintro ⟨g,h⟩ n y w
  exact Nat.le_trans (soundPrices R s g n y w) h

theorem unbounded (L : List K) (covers : ∀ i, active R s i → i∈L)
    (v : ¬prices R s (level R L.length)) (b : Nat) :
    ∃ c y, Walk (Rewrite R) s c y ∧ b<c := by
  apply Classical.byContradiction
  intro h
  exact v ((testIff R L covers).mp ⟨b,fun c y w => Nat.le_of_not_gt fun e => h ⟨c,y,w,e⟩⟩)
end Lineage
