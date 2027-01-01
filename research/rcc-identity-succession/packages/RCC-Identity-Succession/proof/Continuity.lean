import Identity
namespace IW.Shadow
variable {r : Nat}
abbrev Witness (r : Nat) := State (Fin r) Bool

-- A lab exactly preserving the pre-probe bit; the hidden address
-- suffix changes. In particular the third reply really is a symbol.
theorem bitPersists (x : Witness r) (q : Fin r) (z : Option Bool) (y : Witness r)
    (e : (lab (Fin r) binary).step x q z y) : y.2=x.2 := by
  rw [e.2];rfl

-- No number of additional queries can recover an exhausted address.
theorem noTime (hr : 0<r) (d n : Nat) (C : Cell (Witness r)) (full : allAt C d) :
    ¬can (lab (Fin r) binary) n C := by
  induction n generalizing d C with
  | zero =>
    intro good
    obtain ⟨a,h⟩ := (zero ..).mp good
    let xs := List.replicate d (⟨0,by omega⟩ : Fin r)
    have p : a=false := h (xs,false) (full _ (List.length_replicate ..))
    have q : a=true := h (xs,true) (full _ (List.length_replicate ..))
    exact Bool.false_ne_true (p.symm.trans q)
  | succ n ih =>
    intro good
    obtain ⟨q,_,yes⟩ := (IW.split ..).mp good
    cases d with
    | succ d => exact ih d _ (blanks binary q C d full) (yes none)
    | zero =>
      apply ih 0 _ _ (yes none)
      rintro ⟨xs,t⟩ l
      change xs.length=0 at l
      rw [List.length_eq_zero_iff.mp l]
      exact ⟨([],t),full _ rfl,rfl,rfl⟩

def tag (hr : 2≤r) (x : Witness r) : Bool := decide (x.1.head? = some ⟨0,by omega⟩)

theorem tagIndependent (hr : 2≤r) (xs : List (Fin r)) :
    tag hr (xs,false)=tag hr (xs,true) := rfl

-- A retained bit about the address alone suffices.
theorem addressHelps (hr : 2≤r) (d : Nat) :
    route (lab (Fin r) binary) (d+1) (fun _ : Unit => level (d+1))
      (fun _ => tag hr) id := by
  rw [represent (by omega)]
  intro _ k same
  let rest := List.replicate d (⟨0,by omega⟩ : Fin r)
  have v (i : Fin r) := same (i::rest,false) (by simp [level,rest])
  have a := v ⟨0,by omega⟩
  have b := v ⟨1,by omega⟩
  simp [tag,Fin.ext_iff] at a b
  cases k <;> simp_all

def twoReads (a b : Fin r) (x : Witness r) := (answer a x).getD ((answer b x).getD false)
theorem separateCopies (a b : Fin r) (diff : a≠b) (xs : List (Fin r)) (v : Bool)
    (pos : 0<xs.length) : twoReads a b (xs,v) = v := by
  cases xs with
  | nil => simp at pos
  | cons c tail =>
    by_cases e : a=c
    · subst c;simp [twoReads,answer,Ne.symm diff]
    simp [twoReads,answer,e]

-- Asking every possible *first* question is a counterfactual table.
-- It suffices even though no actual single-copy decision tree does.
theorem gap (hr : 2≤r) (d : Nat) :
    (∃ f : (Fin r → Option Bool) → Bool, ∀ x : Witness r, level (d+1) x →
      f (fun q => answer q x)=x.2) ∧
    (∀ n, ¬can (lab (Fin r) binary) n (level (d+1))) := by
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,by omega⟩
  exact ⟨⟨fun t => (t a).getD ((t b).getD false),fun x h =>
    separateCopies a b (by intro e;have := congrArg Fin.val e;simp [a,b] at this)
      x.1 x.2 (by unfold level at h;omega)⟩,fun n => noTime (by omega) _ n _ (fun _ h => h)⟩

end IW.Shadow
