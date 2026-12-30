import Quantifier
namespace Window
open Meter Meter.Clock Drain Drain.Machine
variable {K : Type} (f : Nat → K)
theorem length (l) : (times l).length=l.length+1 := by
  induction l with
  | nil => rfl
  | cons i l h => rw [times,List.length_cons,List.length_map,h,List.length_cons]

theorem hitsZero (l) : 0∈times l := by cases l <;> exact List.mem_cons_self

-- Compile an arbitrary list of read positions into increasing positive
-- gaps. Zero is always read, and repetitions need not be purchased.
theorem arrange (L : List Nat) :
    ∃ l : List Nat,l.length≤L.length ∧ ∀ j,j∈L → j∈times l := by
  suffices z : ∀ m,∀ R : List Nat,R.length≤m →
      ∃ l : List Nat,l.length≤m ∧ ∀ j,j∈R → j∈times l from z _ _ (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    rintro R b;have := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero b)
    exact ⟨[],Nat.le_refl _,by simp [this]⟩
  | succ m ih =>
    intro R a
    by_cases h : ∃ i,i∈R ∧ 0<i
    · obtain ⟨i,⟨k,u⟩,e⟩ := Info.attain (fun j => j∈R ∧ 0<j) h
      let T := (R.erase i).map (fun j => j-i)
      have z : T.length≤m := by
        unfold T;rw [List.length_map,List.length_erase_of_mem k];omega
      obtain ⟨l,y,q⟩ := ih T z
      refine ⟨(i-1)::l,by rw [List.length_cons];omega,?_⟩
      intro j b
      by_cases zero : j=0
      · subst j;exact hitsZero _
      have v := e j ⟨b,by omega⟩
      have good : j-i∈times l := by
        by_cases eq : i=j
        · rw [eq,Nat.sub_self];exact hitsZero _
        exact q _ (List.mem_map.mpr ⟨j,(List.mem_erase_of_ne (Ne.symm eq)).mpr b,rfl⟩)
      rw [times]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j-i,good,by omega⟩)
    refine ⟨[],Nat.zero_le _,?_⟩
    intro j b
    have z : j=0 := Nat.eq_zero_of_not_pos (fun v => h ⟨j,b,v⟩)
    subst j;exact hitsZero _

theorem allCuts (C t h n) :
    Cover f C t h n ↔ zero C ∨
      ∀ L : List Nat,L.length≤n → Valid f C t h (0::L) := by
  constructor
  · rintro (z|w)
    · exact .inl z
    right;intro L b
    obtain ⟨l,r,x⟩ := arrange L
    obtain ⟨u,i,v,j,p,q,a,d,e,y,k⟩ := w l (by omega)
    refine ⟨u,i,v,j,p,q,a,d,e,y,?_⟩
    intro j₀ l₀
    exact k _ ((List.mem_cons.mp l₀).elim (fun eq => eq.symm ▸ hitsZero l) (x j₀))
  rintro (z|w)
  · exact .inl z
  right;intro l b
  have g := length l
  obtain ⟨u,i,v,j,p,q,a,d,e,y,k⟩ := w (times l).tail
    (by rw [List.length_tail];omega)
  refine ⟨u,i,v,j,p,q,a,d,e,y,?_⟩
  intro j₀ h₀
  apply k
  cases l <;> exact h₀

def pair (C : Pool) (t h u v : Nat) :=
  (∃ i,C u i) ∧ (∃ j,C v j ∧ j≤h) ∧ 0<u ∧ u≤t ∧ u≤v

-- A sample is a transversal of all numerically eligible witness pairs.
def blocks (C : Pool) (t h : Nat) (L : List Nat) :=
  ∀ u v,pair C t h u v → ∃ j,j∈(0::L) ∧ ¬agrees f u v t j

theorem invalid (C t h L) :
    ¬Valid f C t h (0::L) ↔ blocks f C t h L := by
  constructor
  · rintro no u v ⟨⟨i,p⟩,⟨j,q,l⟩,a,b,c⟩
    apply Classical.byContradiction
    intro w;apply no
    exact ⟨u,i,v,j,p,q,a,b,c,l,fun m k => Classical.byContradiction (fun e => w ⟨m,k,e⟩)⟩
  rintro w ⟨u,i,v,j,p,q,a,b,c,l,k⟩
  obtain ⟨m,g,y⟩ := w u v ⟨⟨i,p⟩,⟨j,q,l⟩,a,b,c⟩
  exact y (k _ g)

theorem threshold (C t h n) :
    ¬inherits f C t h n ↔ ¬zero C ∧ ∃ L : List Nat,L.length≤n ∧ blocks f C t h L := by
  rw [exact,allCuts]
  constructor
  · intro no
    refine ⟨fun z => no (.inl z),?_⟩
    apply Classical.byContradiction
    intro v;apply no;right;intro L l
    exact Classical.byContradiction (fun e => v ⟨L,l,(invalid _ _ _ _ _).mp e⟩)
  rintro ⟨q,L,l,b⟩ (z|a)
  · exact q z
  exact (invalid _ _ _ _ _).mpr b (a _ l)
end Window
