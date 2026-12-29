import Lifetime
namespace Interlock
open Human.Boundary
variable {n k b : Nat}
-- A surviving command latches the system off. Check each prefix, not merely
-- the final command. Failure to reach the latch is charged as an overrun.
def fired (c : Controller n k b) (F : Nat → List Nat) (t : Nat) :=
  ∃ j, j < b ∧ c.emit (c.atTick t) j ∉ F t
def latched (c : Controller n k b) (F : Nat → List Nat) : Nat → Prop
| 0 => False
| i+1 => latched c F i ∨ fired c F i

theorem latchLaw (c : Controller n k b) (F : Nat → List Nat) (t : Nat) :
    latched c F t ↔ hits c t F := by
  induction t with
  | zero => simp [latched,hits]
  | succ t ih =>
    rw [latched,ih]
    constructor
    · rintro (⟨i,a,z⟩|z)
      · exact ⟨i,by omega,z⟩
      · exact ⟨t,Nat.lt_succ_self _,z⟩
    · rintro ⟨i,a,z⟩
      by_cases h : i = t
      · subst i;exact Or.inr z
      · exact Or.inl ⟨i,by omega,z⟩

-- Search up to H. If no route has worked, return H (zero-based timeout).
def firstTick (c : Controller n k b) (F : Nat → List Nat) : Nat → Nat
| 0 => 0
| i+1 => if ((List.range b).any (fun j => !(F i).contains (c.emit (c.atTick i) j))) then
           min (firstTick c F i) i
         else if firstTick c F i < i then firstTick c F i else i+1

theorem firstSpec (c : Controller n k b) (F : Nat → List Nat) (H : Nat) :
    firstTick c F H ≤ H ∧ ∀ t, t ≤ H → (firstTick c F H < t ↔ hits c t F) := by
  classical
  induction H with
  | zero =>
    refine ⟨Nat.le_refl _,?_⟩
    intro t a
    have : t=0 := by omega
    subst t; simp [hits]
  | succ i ih =>
    have e : firstTick c F (i+1) =
        if firstTick c F i < i ∨ fired c F i then firstTick c F i else i+1 := by
      classical
      rw [firstTick]
      simp only [List.any_eq_true,List.mem_range,Bool.not_eq_true',Bool.eq_false_iff, ne_eq,List.contains_iff,
        Nat.min_eq_left ih.1]
      unfold fired
      by_cases z : ∃ j, j < b ∧ c.emit (c.atTick i) j ∉ F i
      · rw [if_pos z,if_pos (Or.inr z)]
      · rw [if_neg z]; simp only [z,or_false]
    rw [e]
    constructor
    · split <;> omega
    intro t l
    by_cases h : t ≤ i
    · rw [← ih.2 t h]
      split <;> omega
    · have : t = i+1 := by omega
      subst t
      rw [← latchLaw,latched,latchLaw,← ih.2 i (Nat.le_refl _)]
      split <;> simp_all <;> omega

-- Simultaneously require robustness over all per-generation masks and
-- exact queue limits. One tick is the unit of time. No claim about real
-- systems that can relaunch after the first unblocked request.
def admissible (f w : Nat) (F : Nat → List Nat) :=
  (∀ i, (F i).length ≤ f) ∧ (∀ i, i < w → F i = F 0)
def combined (n k b f w D q r v M : Nat) :=
  ∃ c : Controller n k b, ∀ F, admissible f w F →
    latched c F D ∧ (model (flow q r v (firstTick c F D) D M)).control

theorem combinedLaw (n k b f w D q r v M : Nat) (pw : 0 < w)
    (pb : 0 < b) (pr : 0 < r) :
    combined n k b f w D q r v M ↔
    f < n ∧ f/b+1 ≤ k ∧ f/b+1 ≤ w ∧ f/b+1 ≤ D ∧
    q + r*(f/b+1) ≤ M ∧ r ≤ v := by
  let L := min D ((M-q)/r)
  constructor
  · rintro ⟨c,h⟩
    have empty := h (fun _ => []) ⟨fun _ => Nat.zero_le _,fun _ _ => rfl⟩
    obtain ⟨_,e,u⟩ := (sustainable _ _ _ _ _ _).mp empty.2
    have z : stable c L f w := by
      intro F a d
      obtain ⟨t,m,_⟩ := (sustainable _ _ _ _ _ _).mp (h F ⟨a,d⟩).2
      rw [Nat.mul_comm r] at m
      have y : firstTick c F D + 1 ≤ (M-q)/r :=
        (Nat.le_div_iff_mul_le pr).mpr (by omega)
      exact ((firstSpec c F D).2 L (Nat.min_le_left _ _)).mp (Nat.le_min.mpr ⟨t,y⟩)
    obtain ⟨a,l,x,y⟩ := (stableLaw _ _ _ _ _ _ pw).mp ⟨c,z⟩
    have z1 := Nat.lt_min.mp ((Nat.div_lt_iff_lt_mul pb).mpr x)
    have z2 := (Nat.le_div_iff_mul_le pr).mp
      (show f/b+1 ≤ (M-q)/r from z1.2)
    rw [Nat.mul_comm _ r] at z2
    exact ⟨a,(Nat.div_lt_iff_lt_mul pb).mpr l,(Nat.div_lt_iff_lt_mul pb).mpr y,z1.1,by omega,u⟩
  · rintro ⟨a,l,x,y,m,u⟩
    obtain ⟨c,h⟩ := (stableLaw n k b (f/b+1) f w pw).mpr
      ⟨a,(Nat.div_lt_iff_lt_mul pb).mp l,(Nat.div_lt_iff_lt_mul pb).mp (Nat.lt_succ_self _),
       (Nat.div_lt_iff_lt_mul pb).mp x⟩
    refine ⟨c,?_⟩
    rintro F ⟨a1,a2⟩
    have t := ((firstSpec c F D).2 _ y).mpr (h F a1 a2)
    have t1 : firstTick c F D + 1 ≤ f/b+1 := t
    have t2 := Nat.le_trans t1 y
    exact ⟨(latchLaw c F D).mpr (((firstSpec c F D).2 D (Nat.le_refl _)).mp t2),
      (sustainable _ _ _ _ _ _).mpr ⟨t2,Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left r t1) q) m,u⟩⟩
end Interlock
