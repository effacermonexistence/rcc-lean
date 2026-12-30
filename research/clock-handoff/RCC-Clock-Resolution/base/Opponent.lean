import Tracking

namespace Drift
variable {d : Nat}
theorem spare {d : Nat} {l : List Nat} (h : l.length≤d) :
    ∃ i : Fin (d+1), i.val ∉ l := by
  induction d generalizing l with
  | zero =>
    have a : l=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨⟨0,by decide⟩,by simp [a]⟩
  | succ n ih =>
    by_cases p : n+1 ∈ l
    · have short : (l.erase (n+1)).length≤n := by rw [List.length_erase_of_mem p];omega
      obtain ⟨i,k⟩ := ih short
      exact ⟨⟨i.val,by omega⟩,fun u => k ((List.mem_erase_of_ne (by omega : i.val≠n+1)).mpr u)⟩
    · exact ⟨⟨n+1,by omega⟩,p⟩

theorem hole (a : Nat → Mode d) : ∃ x : Mode d, ∀ i,i<d → a i≠x := by
  obtain ⟨x,z⟩ := spare (l:=(List.range d).map (fun i => (a i).val)) (d:=d) (by simp)
  refine ⟨x,?_⟩
  intro i h q
  exact z (List.mem_map.mpr ⟨i,List.mem_range.mpr h,congrArg Fin.val q⟩)

noncomputable def avoid (a : Nat → Mode d) := (hole a).choose
theorem avoidSpec (a : Nat → Mode d) : ∀ i,i<d → a i≠avoid a := (hole a).choose_spec

variable (p : Policy d) (F : Nat → Nat) (H : Nat)
noncomputable def first := avoid (fun i => p (List.replicate i false))
noncomputable def flat : World d := fun _ => first p
theorem opening (i : Nat) (u : i≤d) : log p (flat p) i=List.replicate i false := by
  induction i with
  | zero => rfl
  | succ n ih =>
    have a : p (List.replicate n false)≠flat p n :=
      avoidSpec (fun j => p (List.replicate j false)) n u
    rw [log,ih (by omega),List.replicate_succ]
    simp [a]
theorem warm : wins p (flat p) (H+d)≤H := by
  have a : wins p (flat p) d=0 := by simp [wins,opening p d (by omega),List.count_replicate]
  induction H with
  | zero => simpa using a
  | succ h ih =>
    have := outcome p (flat p) (h+d)
    rw [Nat.succ_add]
    change wins p (flat p) (h+d+1) ≤ h+1
    omega

/- Let the first target persist through H+d steps, including d forced
   misses. Simulate only the all-miss continuation after that prefix.
   One missing mode can be fixed for each block of length d. -/
noncomputable def transcript (i : Nat) :=
  List.replicate (i-(H+d)) false ++ log p (flat p) (H+d)
noncomputable def block (k : Nat) : Mode d :=
  if k=0 then first p else avoid (fun j => p (transcript p H (H+d*k+j)))
def epoch (d : Nat) (i : Nat) := min ((i-H)/d) (F (i+1))
noncomputable def path (i : Nat) := block p H (epoch F H d i)

theorem epochMono (f : Rising F) (n) :
    epoch F H d (n-1) ≤ epoch F H d n := by
  unfold epoch
  have a : (n-1-H)/d≤(n-H)/d := by
    by_cases h : 0<d
    · apply (Nat.le_div_iff_mul_le h).mpr
      exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le_sub_right (Nat.sub_le _ _) _)
    simp [show d=0 by omega]
  have := f (n-1+1) (n+1) (by omega)
  omega

theorem legalPath (f : Rising F) : Allowed F (path p F H) := by
  have le (n) : switches (path p F H) n ≤ epoch F H d (n-1) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [switches,Nat.add_sub_cancel]
      have u := epochMono (d:=d) F H f n
      by_cases h : epoch F H d (n-1)=epoch F H d n
      · have z : path p F H (n-1)=path p F H n := congrArg (block p H) h
        rw [if_pos z];omega
      split <;> omega
  intro t
  cases t with
  | zero => exact Nat.zero_le _
  | succ n =>
    have j := le (n+1)
    rw [Nat.add_sub_cancel,epoch] at j
    omega

theorem initialPart (i) (l : i≤H+d) : log p (path p F H) i=log p (flat p) i := by
  apply prefixOnly
  intro j z
  have e : (j-H)/d=0 := by
    by_cases hd : d=0
    · simp [hd]
    exact Nat.div_eq_of_lt (by omega)
  simp [path,epoch,e,block,flat]

theorem evades (pos : 0<d) (i : Nat) (l : H+d≤i)
    (afford : i+1 ≤ H+d*(F (i+1)+1)) :
    p (transcript p H i) ≠ path p F H i := by
  have b : (i-H)/d ≤ F (i+1) := by
    rw [Nat.mul_succ,Nat.mul_comm d (F _)] at afford
    rw [Nat.div_le_iff_le_mul pos]; omega
  have n : (i-H)/d≠0 := by
    have : 1≤(i-H)/d := (Nat.le_div_iff_mul_le pos).mpr (by simp;omega)
    omega
  unfold path epoch
  rw [Nat.min_eq_left b,block,if_neg n]
  have a := avoidSpec (fun j => p (transcript p H (H+d*((i-H)/d)+j))) ((i-H)%d)
    (Nat.mod_lt _ pos)
  have eq : H+d*((i-H)/d)+(i-H)%d=i := by have := Nat.mod_add_div (i-H) d;omega
  change p (transcript p H (H+d*((i-H)/d)+(i-H)%d)) ≠ _ at a
  rw [eq] at a
  exact a

theorem reproduce (pos : 0<d) (i : Nat) (l : H+d≤i)
    (bound : ∀ t,t≤i → t≤H+d*(F t+1)) :
    log p (path p F H) i=transcript p H i := by
  induction l with
  | refl => simp [initialPart p F H _ (Nat.le_refl _),transcript]
  | @step n l ih =>
    have q := evades p F H pos n l (bound _ (Nat.le_refl _))
    rw [log,ih (fun t k => bound _ (by omega))]
    simp only [q,decide_false]
    unfold transcript
    rw [Nat.succ_sub l,List.replicate_succ,List.cons_append]

theorem hard (pos : 0<d) (f : Rising F) :
    ∃ x : World d, Allowed F x ∧
    ∀ T, (∀ i,i≤T → i≤H+d*(F i+1)) → wins p x T ≤ H := by
  refine ⟨path p F H,legalPath p F H f,?_⟩
  intro T h
  have z := warm p H
  rcases Nat.le_total T (H+d) with l|l
  · unfold wins
    rw [initialPart _ _ _ _ l]
    exact Nat.le_trans (up p (flat p) _ _ l) z
  unfold wins
  rw [reproduce _ _ _ pos T l h]
  simpa [transcript,List.count_replicate] using (show (log p (flat p) (H+d)).count true ≤ H from z)
end Drift
