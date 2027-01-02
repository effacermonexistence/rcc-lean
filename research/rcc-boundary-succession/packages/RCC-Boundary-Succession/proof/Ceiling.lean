import Residue
namespace Panel
open ReadGame
open scoped Classical
variable {n b h : Nat} {s : List (Fin n)} {B : List Nat}

theorem uniqueHeavy {q r z d : Nat} (large : 2*d<s.length)
    (a : weight (outside q r) s=d) (c : weight (outside q z) s=d) : r=z := by
  apply Classical.byContradiction
  intro ne
  suffices ∀ t : List (Fin n), t.length ≤ weight (outside q r) t + weight (outside q z) t by
    have := this s;omega
  intro t
  induction t with
  | nil => simp
  | cons i t ih =>
    rw [List.length_cons,weight,weight]
    have e : 1 ≤ outside q r i + outside q z i := by
      unfold outside miss
      split <;> split <;> omega
    omega

def total (f : Nat → Fin n → Nat) (B : List Nat) (i : Fin n) := weight (fun q => f q i) B

theorem bound (f : Nat → Fin n → Nat) (d : Nat) (B : List Nat)
    (lim : ∀ q ∈ B, weight (f q) s≤d) : weight (total f B) s≤B.length*d := by
  induction B with
  | nil =>
    simp
    induction s with
    | nil => rfl
    | cons i s h => simpa [weight,total] using h (by simp)
  | cons q t ih =>
    have e (l : List (Fin n)) :
        weight (total f (q::t)) l=weight (f q) l + weight (total f t) l := by
      induction l with
      | nil => rfl
      | cons i l h =>
        rw [weight,weight,weight,h]
        have k : total f (q::t) i=f q i+total f t i := rfl
        omega
    have a := lim q (by simp)
    have b := ih (fun j h => lim j (by simp [h]))
    rw [e,List.length_cons,Nat.succ_mul]
    omega

theorem assigned (f : Nat → Fin n → Nat)
    (all : ∀ i ∈ s, ∃ q ∈ B, f q i=1) : s.length≤weight (total f B) s := by
  have incl (i : Fin n) (u : i ∈ s) : 0<total f B i := by
    obtain ⟨q,k,v⟩ := all i u
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp k
    unfold total
    rw [weightPerm _ List.perm_middle,weight,v];omega
  clear all
  induction s with
  | nil => exact Nat.zero_le _
  | cons i s h =>
    have a := incl i (by simp)
    have b := h (fun j m => incl j (by simp [m]))
    rw [weight,List.length_cons];omega

-- Every essential site lies outside a tight heavy class. Each basis
-- modulus can contribute at most d sites once panel size exceeds 2*d.
theorem ceiling (g : 3≤n) (c : basis n B)
    (good : fixed (channel n) s b h) (core : critical s b h) :
    s.length≤max 2 B.length*(2*b+h+1) := by
  classical
  let d := 2*b+h+1
  by_cases small : s.length≤2*d
  · exact Nat.le_trans small (Nat.mul_le_mul_right d (Nat.le_max_left ..))
  have large : 2*d<s.length := by omega
  have m := (residueIff g c s b h).mp ((fixedIff ..).mp good)
  let tightAt (q r) := weight (outside q r) s=d
  let f (q : Nat) : Fin n → Nat :=
    if v : ∃ r, tightAt q r then outside q (Classical.choose v) else fun _ => 0
  have cap (q) (_a : q ∈ B) : weight (f q) s≤d := by
    unfold f
    split
    · rename_i e
      exact Nat.le_of_eq (Classical.choose_spec e)
    have zero (l : List (Fin n)) : weight (fun _ => 0) l=0 := by
      induction l <;> simp_all only [weight,Nat.zero_add]
    rw [zero];exact Nat.zero_le _
  have find (i : Fin n) (u : i ∈ s) : ∃ q ∈ B, f q i=1 := by
    obtain ⟨a,z,e⟩ := List.mem_iff_append.mp u
    have p : s.Perm (i::(a++z)) := e.symm ▸ List.perm_middle
    have v : ∃ q ∈ B, ∃ r, weight (outside q r) (a++z)<d := by
      apply Classical.byContradiction
      intro no
      have w : multi (a++z) B d :=
        fun q r t => Nat.le_of_not_gt fun k => no ⟨q,r,t,k⟩
      have fixed' := (fixedIff ..).mpr ((residueIff g c (a++z) b h).mpr w)
      obtain ⟨count,j⟩ := (availability ..).mpr fixed'
      exact core i _ p count j
    obtain ⟨q,l,r,y⟩ := v
    have t : d≤weight (outside q r) s := m q l r
    have le : outside q r i≤1 := by unfold outside miss;split <;> omega
    have eq := weightPerm (outside q r) p
    rw [weight] at eq
    have b' : tightAt q r := by unfold tightAt;omega
    have existsR : ∃ r, tightAt q r := ⟨r,b'⟩
    have id := uniqueHeavy large (Classical.choose_spec existsR : weight (outside q _) s=d)
        (show weight (outside q r) s=d from b')
    refine ⟨q,l,?_⟩
    unfold f
    rw [dif_pos existsR,id];omega
  exact Nat.le_trans (assigned f find)
    (Nat.le_trans (bound f d B cap) (Nat.mul_le_mul_right d (Nat.le_max_right ..)))
end Panel
