import Workshop
namespace TraceBudget

-- General finite transitions also allow interactions and shared state.
-- Zero-weight cycles are harmless. No budget is passed to the test.
variable {S : Type}
abbrev Table (S : Type) := List (S × Nat × S)
def diagram (L : Table S) : Graph S := fun x c y => (x,c,y)∈L

variable (E : Graph S)
def noPump (s : S) := ∀ x, reach E s x → ∀ c y, E x c y → reach E y x → c=0

noncomputable def item (x : S) (e : S × Nat × S) : Nat := by
  classical
  exact if reach E x e.1 then e.2.1 else 0

noncomputable def future (x : S) : Table S → Nat
  | [] => 0
  | e::t => item E x e + future x t

variable {x y : S} {c : Nat}
theorem backwards (k : E x c y) {z} (u : reach E y z) : reach E x z := by
  obtain ⟨_,p⟩ := u
  exact ⟨_,.step k p⟩

theorem weakenItem (k : E x c y) (e : S × Nat × S) : item E y e≤item E x e := by
  classical
  by_cases h : reach E y e.1
  · simp [item,h,backwards E k h]
  simp [item,h]

theorem shrink (k : E x c y) (a : Table S) : future E y a≤future E x a := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons e l ih => exact Nat.add_le_add (weakenItem E k e) ih

theorem departure (k : E x c y) (h : reach E y x → c=0) {a : Table S}
    (p : (x,c,y)∈a) : c+future E y a ≤ future E x a := by
  classical
  induction a with
  | nil => simp at p
  | cons e l ih =>
    rw [future,future]
    rcases List.mem_cons.mp p with rfl|t
    · have u := shrink E k l
      have v : reach E x x := ⟨_,.nil _⟩
      by_cases w : reach E y x
      · have z := h w
        simp [item,w,v,z];omega
      simp [item,w,v];omega
    have := ih t
    have := weakenItem E k e
    omega

theorem noPositive {s} (b : ∃ B, cap E s B) : noPump E s := by
  intro x e k y g j
  obtain ⟨m,p⟩ := j
  by_cases h : k=0
  · exact h
  exact False.elim (profitableReturn E e (.step g p) (by omega) b)

theorem tableIff (L : Table S) (s : S) :
    (∃ B, cap (diagram L) s B) ↔ noPump (diagram L) s := by
  constructor
  · exact noPositive _
  intro h
  apply (finiteIff ..).mpr
  exact ⟨fun x => future (diagram L) x L,fun x r c y v =>
    departure _ v (h x r c y v) v⟩

-- For a fixed task, a second system with extra steps needs its own bridge:
-- pooling alternatives may introduce a positive cycle absent from each.
def red : Table Bool := [(false,1,true)]
def blue : Table Bool := [(true,1,false)]
theorem redOnly : cap (diagram red) false 1 := by
  refine (capIff ..).mpr ⟨fun b => if b then 0 else 1,?_,by decide⟩
  intro x _ c y e
  simp [diagram,red] at e
  rcases e with ⟨rfl,rfl,rfl⟩
  decide
theorem blueOnly : cap (diagram blue) true 1 := by
  refine (capIff ..).mpr ⟨fun b => if b then 1 else 0,?_,by decide⟩
  intro x _ c y e
  simp [diagram,blue] at e
  rcases e with ⟨rfl,rfl,rfl⟩
  decide
theorem pooled : ¬∃ B, cap (diagram (red++blue)) false B := by
  intro t
  have a : diagram (red++blue) false 1 true := by simp [diagram,red,blue]
  have b : diagram (red++blue) true 1 false := by simp [diagram,red,blue]
  have := noPositive _ t _ ⟨_,.nil _⟩ _ _ a ⟨_,single _ b⟩
  contradiction
end TraceBudget

namespace Workshop
theorem accelerating (n : Nat) : n < skills (n+1)-skills n := by
  have := beyond n
  have h : skills (n+1)=skills n + skills n + 1 := rfl
  omega
end Workshop
