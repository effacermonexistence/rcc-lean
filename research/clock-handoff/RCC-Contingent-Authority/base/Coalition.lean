import Examples
namespace Team.Coalition
open Examples
abbrev Vote := Fin 3 → Bool
def majority (r : Vote) := r 0 && r 1 || r 0 && r 2 || r 1 && r 2
def corrupt (all : Bool) (a r : Vote) :=
  all = true ∨ ∃ j, ∀ i, i ≠ j → r i = a i
-- Each generation has a required choice. At most one arbitrary vote
-- per generation, or all three. No fixed reliable identity is assumed.
def system (all : Bool) : Game State (Fin 3) Bool Bool where
  initial := fun s => s.ok = true ∧ s.level = 0
  safe := fun s => s.ok = true
  view := fun _ s => s.data false
  step := fun s a t => ∃ r, corrupt all a r ∧ t.level = s.level+1 ∧
    (t.ok = true ↔ majority r = s.data false)
  gain := fun s t => s.level < t.level

theorem reliable (b : Bool) (r : Vote) (h : corrupt false (fun _ => b) r) :
    majority r = b := by
  rcases h with h | ⟨j,h⟩
  · cases h
  have u := h 0
  have v := h 1
  have w := h 2
  unfold majority
  revert u v w
  generalize r 0 = x
  generalize r 1 = y
  generalize r 2 = z
  clear h r
  revert x y z b j
  decide

theorem rotatingOne : ∃ p, (system false).Growing State.level p := by
  apply ((system false).growthLaw State.level (fun _ _ => Iff.rfl)).mpr
  refine ⟨fun s => s.ok = true,fun s _ => s.data false,?_,?_⟩
  · constructor
    · exact fun _ h => h.1
    · exact fun _ h => h
    · exact fun _ _ _ _ _ e => e
    · intro s _
      have c : corrupt false (fun _ => s.data false) (fun _ => s.data false) :=
        Or.inr ⟨0,fun _ _ => rfl⟩
      exact ⟨{s with level:=s.level+1,ok:=true},_,c,rfl,
        fun _ => reliable _ _ c,fun _ => rfl⟩
    · rintro s t _ ⟨r,h,_,e⟩
      exact e.mpr (reliable _ _ h)
    · constructor
      intro s
      constructor
      rintro t ⟨_,⟨_,_,e,_⟩,n⟩
      exact (n (Nat.lt_of_succ_le (Nat.le_of_eq e.symm))).elim
  · rintro s t _ ⟨_,_,e,_⟩
    exact Nat.le_of_lt (Nat.lt_of_succ_le (Nat.le_of_eq e.symm))

theorem allCollude : ¬∃ p, (system true).wins p := by
  rintro ⟨p,h⟩
  let s := fresh false false false
  let t := {s with ok:=false,level:=1}
  have e : (system true).edge ((system true).play p) s t :=
    ⟨fun _ => true,Or.inl rfl,rfl,by change (false = true ↔ true = false); decide⟩
  have b : false = true := (h.1 t (.more (.start ⟨rfl,rfl⟩) e)).1
  cases b
end Team.Coalition
