import Front
namespace Trust.Packing
variable {J : Type}
-- Discrete closed intervals. No finiteness hypothesis on the number of regimes.
variable (l r : J → Nat)
def spread (p : J → Prop) : Nat → Prop
  | 0 => True
  | n+1 => ∃ i, p i ∧ spread (fun j => p j ∧ r i < l j) n
def hits (p : J → Prop) (L : List Nat) :=
  ∀ i, p i → ∃ x, x∈L ∧ l i≤x ∧ x≤r i
theorem lower (p : J → Prop) (L : List Nat) (h : hits l r p L)
    (n : Nat) (q : spread l r p n) : n ≤ L.length := by
  induction n generalizing p L with
  | zero => omega
  | succ n ih =>
    obtain ⟨i,k,s⟩ := q
    obtain ⟨x,a,_,u⟩ := h i k
    have z : hits l r (fun j => p j ∧ r i < l j) (L.erase x) := by
      intro j t
      obtain ⟨y,d,e,f⟩ := h j t.1
      exact ⟨y,(List.mem_erase_of_ne (by omega : y≠x)).mpr d,e,f⟩
    have := ih _ _ z s
    rw [List.length_erase_of_mem a] at this
    have pos := List.length_pos_of_mem a
    omega

theorem leftmost (p : J → Prop) (a : ∃ j, p j) :
    ∃ i, p i ∧ ∀ j, p j → r i≤r j := by
  suffices ∀ n, (∃ j, p j ∧ r j≤n) → ∃ i, p i ∧ ∀ j,p j → r i≤r j by
    obtain ⟨j,t⟩ := a
    exact this (r j) ⟨j,t,Nat.le_refl _⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨i,z,t⟩
    by_cases low : ∃ j, p j ∧ r j < r i
    · obtain ⟨j,u,k⟩ := low
      exact ih (r j) (by omega) ⟨j,u,Nat.le_refl _⟩
    exact ⟨i,z,fun j k => Nat.le_of_not_lt (fun h => low ⟨j,k,h⟩)⟩

theorem upper (p : J → Prop) (nonempty : ∀ i,p i → l i≤r i) (n : Nat)
    (block : ¬spread l r p (n+1)) : ∃ L : List Nat, L.length ≤ n ∧ hits l r p L := by
  induction n generalizing p with
  | zero =>
    exact ⟨[],Nat.le_refl _,fun i a => False.elim (block ⟨i,a,trivial⟩)⟩
  | succ n ih =>
    by_cases a : ∃ i,p i
    · obtain ⟨i,d,first⟩ := leftmost r p a
      let q := fun j => p j ∧ r i < l j
      have no : ¬spread l r q (n+1) := fun v => block ⟨i,d,v⟩
      obtain ⟨L,v,k⟩ := ih q (fun j m => nonempty j m.1) no
      refine ⟨r i::L,by simp [v],?_⟩
      intro j b
      by_cases c : l j ≤ r i
      · exact ⟨r i,by simp,c,first j b⟩
      obtain ⟨x,h,u,z⟩ := k j ⟨b,Nat.lt_of_not_le c⟩
      exact ⟨x,List.mem_cons_of_mem _ h,u,z⟩
    exact ⟨[],Nat.zero_le _,fun i h => False.elim (a ⟨i,h⟩)⟩

variable (a b : J → Nat) (C : Nat)
def group (m : Nat) := ∃ tag : J → Fin m, ∀ i j, tag i=tag j → a i+b j<C
theorem interval (m : Nat) :
    group a b C m ↔ (∀ i,a i+b i<C) ∧
      ¬spread a (fun j => C-1-b j) (fun _ => True) (m+1) := by
  classical
  constructor
  · rintro ⟨tag,h⟩
    have eq (i) := h i i rfl
    refine ⟨eq,?_⟩
    let P := fun (j : Fin m) (v : Nat) => v=0 ∨ ∃ i, tag i=j ∧ a i=v
    have bound (j) := Human.largest (P j) (.inl rfl) C (by
      rintro _ (rfl|⟨i,_,rfl⟩)
      · omega
      · have := eq i;omega)
    let x j := Classical.choose (bound j)
    have any (j) : P j (x j) ∧ ∀ v,P j v → v≤x j := Classical.choose_spec (bound j)
    have cut : hits a (fun j => C-1-b j) (fun _ => True) (List.ofFn x) := by
      intro i _
      refine ⟨x (tag i),List.mem_ofFn.mpr ⟨_,rfl⟩,
        (any _).2 _ (.inr ⟨i,rfl,rfl⟩),?_⟩
      change x (tag i) ≤ C-1-b i
      rcases (any (tag i)).1 with z|⟨j,k,e⟩
      · omega
      · have := h j i k;omega
    intro bad
    have := lower _ _ _ _ cut _ bad
    rw [List.length_ofFn] at this
    omega
  · rintro ⟨ok,h⟩
    obtain ⟨L,v,k⟩ := upper _ _ _ (fun i _ => by have := ok i;omega) m h
    have idx (i) : ∃ j : Fin L.length, a i≤L.get j ∧ L.get j ≤ C-1-b i := by
      obtain ⟨x,g,e⟩ := k i trivial
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp g
      exact ⟨j,e⟩
    let f i := Classical.choose (idx i)
    have u (i) : a i≤L.get (f i) ∧ L.get (f i) ≤ C-1-b i := Classical.choose_spec (idx i)
    refine ⟨fun i => Fin.castLE v (f i),?_⟩
    intro i j d
    have z : f i=f j := Fin.ext (congrArg (@Fin.val m) d)
    have a1 := (u i).1
    rw [z] at a1
    have := (u j).2
    have := ok j
    omega
end Trust.Packing
