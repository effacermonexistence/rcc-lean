import Channels
namespace Interlock
variable {n k b : Nat}
-- A fault family may change freely except that the first w ticks share
-- a common mask (or a common superset of possible failures).
def stable (c : Controller n k b) (D f w : Nat) :=
  ∀ F : Nat → List Nat, (∀ i, (F i).length ≤ f) →
    (∀ i, i < w → F i = F 0) → hits c D F

theorem stableLaw (n k b D f w : Nat) (pw : 0 < w) :
    (∃ c : Controller n k b, stable c D f w) ↔
    f < n ∧ f < k*b ∧ f < D*b ∧ f < w*b := by
  constructor
  · rintro ⟨c,h⟩
    have z := lower (c:=c) (D:=D) (f:=f) (fun F m => h (fun _ => F) (fun _ => m) (fun _ _ => rfl))
    refine ⟨z.1,z.2.1,z.2.2,?_⟩
    apply Nat.lt_of_not_ge
    intro a
    let F := fun i => if i < w then collect (fun t => c.emit (c.atTick t)) w b
      else (List.range b).map (c.emit (c.atTick i))
    have sizes : ∀ i, (F i).length ≤ f := by
      intro i
      dsimp [F]
      split
      · rw [collectLen]; exact a
      · simp only [List.length_map,List.length_range]
        exact Nat.le_trans (Nat.le_mul_of_pos_left _ pw) a
    obtain ⟨i,_,j,l,u⟩ := h F sizes (by intro i t; simp [F,t,pw])
    dsimp [F] at u
    split at u
    · rename_i t
      exact u (collected (fun x => c.emit (c.atTick x)) t l)
    · exact u (List.mem_map.mpr ⟨j,List.mem_range.mpr l,rfl⟩)
  · rintro ⟨x,y,z,t⟩
    have lim : f < min D w * b := by
      rcases Nat.le_total D w with l|l
      · rwa [Nat.min_eq_left l]
      · rwa [Nat.min_eq_right l]
    obtain ⟨c,h⟩ := (staticLaw n k b (min D w) f).mpr ⟨x,y,lim⟩
    refine ⟨c,?_⟩
    intro F a eq
    obtain ⟨i,l,j,m,u⟩ := h (F 0) (a 0)
    have v := Nat.lt_min.mp l
    exact ⟨i,v.1,j,m,by rw [eq i v.2]; exact u⟩

-- A fixed per-tick time and exposure cost. Success is required inside both.
def ticks (D M time risk : Nat) := min (D/time) (M/risk)
theorem joint (n k b f w D M time risk : Nat) (pw : 0 < w)
    (pb : 0 < b) (pt : 0 < time) (pr : 0 < risk) :
    (∃ c : Controller n k b, stable c (ticks D M time risk) f w) ↔
    f < n ∧ f/b+1 ≤ k ∧ f/b+1 ≤ w ∧
    (f/b+1)*time ≤ D ∧ (f/b+1)*risk ≤ M := by
  rw [stableLaw _ _ _ _ _ _ pw]
  simp only [← Nat.div_lt_iff_lt_mul pb,ticks,Nat.lt_min]
  rw [← Nat.le_div_iff_mul_le pt,← Nat.le_div_iff_mul_le pr]
  omega

-- A single rotating controller works unchanged across generations, even
-- if the hidden faults, deadlines and stability windows vary.
def lifetime (n k b : Nat) (D f w : Nat → Nat) :=
  ∃ c : Controller n k b, ∀ g, stable c (D g) (f g) (w g)
theorem lifetimeLaw (n k b : Nat) (D f w : Nat → Nat) (pw : ∀ g, 0 < w g) :
    lifetime n k b D f w ↔
    ∀ g, f g < n ∧ f g < k*b ∧ f g < D g*b ∧ f g < w g*b := by
  constructor
  · rintro ⟨c,h⟩ g
    exact (stableLaw _ _ _ _ _ _ (pw g)).mp ⟨c,h g⟩
  intro h
  have pn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (h 0).1
  have pk : 0 < k := Nat.pos_of_ne_zero (by intro e;have := (h 0).2.1;simp [e] at this)
  have pb : 0 < b := Nat.pos_of_ne_zero (by intro e;have := (h 0).2.1;simp [e] at this)
  refine ⟨rotate n k b pn pk,?_⟩
  intro g F a eq
  obtain ⟨i,t,u⟩ := missing (a 0)
  obtain ⟨x,y,z,l⟩ := h g
  have ik : i/b < k := (Nat.div_lt_iff_lt_mul pb).mpr (by omega)
  have iw : i/b < w g := (Nat.div_lt_iff_lt_mul pb).mpr (by omega)
  refine ⟨i/b,(Nat.div_lt_iff_lt_mul pb).mpr (by omega),i%b,Nat.mod_lt _ pb,?_⟩
  rw [eq _ iw,tick pn pk _ ik]
  change (i/b*b+i%b)%n ∉ F 0
  rw [Nat.mul_comm,Nat.div_add_mod,Nat.mod_eq_of_lt (by omega : i<n)]
  exact u

def cap (n k b D w : Nat) := min n (min (k*b) (min (D*b) (w*b)))
theorem threshold (n k b D f w : Nat) (pw : 0 < w) :
    (∃ c : Controller n k b, stable c D f w) ↔ f < cap n k b D w := by
  simp only [stableLaw _ _ _ _ _ _ pw,cap,Nat.lt_min]

-- A finite number of unchanged generations cannot establish the infinite tail.
theorem finiteData (H : Nat) :
    ∃ f g : Nat → Nat, (∀ i, i < H → f i = g i) ∧
    lifetime 3 3 1 (fun _ => 3) f (fun _ => 3) ∧
    ¬lifetime 3 3 1 (fun _ => 3) g (fun _ => 3) := by
  refine ⟨fun _ => 2,fun i => if i < H then 2 else 3,?_,?_,?_⟩
  · intro i h; simp [h]
  · apply (lifetimeLaw _ _ _ _ _ _ (fun _ => by decide)).mpr
    intro; decide
  · intro h
    have z := ((lifetimeLaw _ _ _ _ _ _ (fun _ => by decide)).mp h H).1
    simp at z

theorem erosion (n k b D w f e i : Nat) (pw : 0 < w)
    (a : f < cap n k b D w) (u : 0 < e) :
    (∃ c : Controller n k b, stable c D (f+i*e) w) ↔
    i ≤ (cap n k b D w - 1 - f)/e := by
  rw [threshold _ _ _ _ _ _ pw,Nat.le_div_iff_mul_le u];omega
end Interlock
