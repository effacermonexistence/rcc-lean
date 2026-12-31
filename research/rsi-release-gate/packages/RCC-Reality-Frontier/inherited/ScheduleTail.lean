import Response
namespace Drain.Queue
variable {I : Type} [DecidableEq I]
abbrev Word (I : Type) := List (Option I)
def total (L : List I) (f : I → Nat) := (L.map f).sum
def solo (p : Word I) (i : I) := p.count (some i)
def shared (p : Word I) := p.count none
-- None: serve all lanes for one unit of damage. Some i: serve one
-- lane without damage. A finished job ignores ALL later pulses.
def serves (L : List I) (p : Word I) (n : I → Nat) (b : Nat) :=
  ∃ u v,p=u++v ∧ shared u≤b ∧ ∀ i,i∈L → n i≤solo u i+shared u
def serial : List I → (I → Nat) → Word I
  | [],_ => []
  | i::l,f => List.replicate (f i) (some i) ++ serial l f

omit [DecidableEq I] in
theorem cons (f : I → Nat) (i) (l : List I) :
    total (i::l) f=f i+total l f := by simp [total]
theorem accounting (L : List I) (f : I → Nat) :
    (serial L f).length=total L f ∧ shared (serial L f)=0 ∧
    ∀ i,i∈L → f i≤solo (serial L f) i := by
  induction L with
  | nil => simp [serial,total,shared]
  | cons i l ih =>
    obtain ⟨a,b,h⟩ := ih
    rw [serial,cons]
    refine ⟨by simp [a],by simpa [shared,List.count_replicate] using b,?_⟩
    intro j k
    rw [solo,List.count_append,List.count_replicate]
    rcases List.mem_cons.mp k with rfl|k
    · simp
    exact Nat.le_trans (h j k) (Nat.le_add_left _ _)

theorem weights (L : List I) (f : I → Nat) (a : I)
    (u : a∉L) : total L (fun i => if a=i then f i+1 else f i)=total L f := by
  unfold total
  apply congrArg List.sum;apply List.map_congr_left;intro j h;exact if_neg (fun e : a=j => u (e.symm ▸ h))

theorem pulse (L : List I) (f : I → Nat) (a : I) (h : L.Nodup) :
    total L (fun i => if a=i then f i+1 else f i) ≤ total L f+1 := by
  induction L with
  | nil => simp [total]
  | cons i l ih =>
    obtain ⟨k,r⟩ := List.nodup_cons.mp h
    rw [cons,cons]
    by_cases q : a=i
    · subst a;rw [if_pos rfl,weights l f i k];omega
    rw [if_neg q];have := ih r;omega

theorem charged (L : List I) (h : L.Nodup) (p : Word I) :
    total L (solo p)+shared p≤p.length := by
  induction p with
  | nil =>
    clear h
    induction L with
    | nil => exact Nat.le_refl _
    | cons i l ih => rw [cons,show solo ([] : Word I) i=0 by simp [solo],Nat.zero_add];exact ih
  | cons a p ih =>
    cases a with
    | none =>
      have e : solo (none::p)=solo p := by funext i;simp [solo]
      rw [e,show shared (none::p)=shared p+1 by simp [shared],List.length_cons];omega
    | some i =>
      have e : solo (some i::p)=(fun j => if i=j then solo p j+1 else solo p j) := by
        funext j;by_cases u : i=j <;> simp [solo,List.count_cons,u]
      rw [e,show shared (some i::p)=shared p by simp [shared],List.length_cons]
      have := pulse L (solo p) i h;omega

theorem front {L : List I} {p : Word I} {n : I → Nat} {b}
    (a : serves L p n b) {i} (u : i∈L) :
    n i≤solo p i+b ∧ n i≤solo p i+shared p := by
  obtain ⟨x,y,rfl,h,z⟩ := a
  have w := z i u
  unfold solo shared at *
  rw [List.count_append,List.count_append];omega

theorem late {L : List I} {f n : I → Nat} {b k}
    (h : ∀ i,i∈L → n i≤f i+b ∧ n i≤f i+k) :
    serves L (serial L f ++ List.replicate k none) n b := by
  let j := min k b
  obtain ⟨_,e,u⟩ := accounting L f
  refine ⟨serial L f ++ List.replicate j none,List.replicate (k-j) none,?_,?_,?_⟩
  · have split (d r : Nat) : List.replicate d (none : Option I) ++ List.replicate r none=List.replicate (d+r) none := by
      induction d with
      | zero => simp
      | succ d ih => rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]
    rw [List.append_assoc,split,show j+(k-j)=k by unfold j;omega]
  · unfold shared at e ⊢;simp [e,j];omega
  intro i w
  have a := h i w
  have z := u i w
  unfold shared at e ⊢;unfold solo at z ⊢
  simp [e];unfold j;omega
end Drain.Queue
