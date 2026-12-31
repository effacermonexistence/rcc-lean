import OptimalSuite7
namespace MovingSuite
open Suite7 Portfolio7
variable {I J S Y K : Type}
def up (L : Library I S Y) (d : Nat) : Library I S Y :=
 ⟨L.enabled,fun i => L.cost i + d,L.cells⟩
theorem same (L : Library I S Y) (d : Nat) (x : Trial S) :
 passes (up L d) x d ↔ passes L x 0 := by
 unfold passes Feasible up
 simp
theorem good (L : Library I S Y) (d : Nat) : Holds L (up L d) d := by
 intro Z B C M e n h
 obtain ⟨i,a,b,c⟩ := h
 exact ⟨i,a,Nat.add_le_add_right b d,c⟩

noncomputable def bit (L : Library I S Y) (d : Nat) (x : Trial S) : Bool := by
 classical
 exact decide (passes L x d)
theorem bitEq (L : Library I S Y) (d : Nat) (x : Trial S) :
 bit L d x = true ↔ passes L x d := by simp [bit]

abbrev Query (S : Type) := List Bool → Trial S
noncomputable def hist (q : Query S) (L : Library I S Y) (d : Nat) : Nat → List Bool
 | 0 => []
 | n+1 => let l := hist q L d n; bit L d (q l) :: l

variable (L : Library I S Y) (d : Nat) (q : Query S)
noncomputable def asked (n : Nat) := q (hist q (up L d) d n)
theorem repeatTrace (R : Library J S Y) (n : Nat)
 (h : ∀ k : Fin n, passes R (asked L d q k.val) d ↔ passes L (asked L d q k.val) 0) :
 hist q R d n = hist q (up L d) d n := by
 induction n with
 | zero => rfl
 | succ n ih =>
   have a := ih (fun k => h k.castSucc)
   simp only [hist,a,List.cons.injEq,and_true]
   apply Bool.eq_iff_iff.mpr
   rw [bitEq,bitEq,same]
   exact h ⟨n,Nat.lt_succ_self n⟩

def Pos (n : Nat) := {k : Fin n // passes L (asked L d q k.val) 0}
-- A restricted class only needs to include this witness copy for each selection.
theorem matched (n : Nat) (p : Pos L d q n → I)
 (w : ∀ k, L.enabled (p k) ∧ L.cost (p k) ≤ (asked L d q k.val.val).budget ∧
  ∀ y, JointUniversal.pass (asked L d q k.val.val).plant (asked L d q k.val.val).state (L.cells (p k) y)) :
 hist q (copyMenu L p d) d n = hist q (up L d) d n := by
 apply repeatTrace
 intro k
 constructor
 · rintro ⟨j,_,b,c⟩
   change L.cost (p j)+d ≤ _ at b
   exact ⟨p j,(w j).1,by omega,c⟩
 · intro e
   let j : Pos L d q n := ⟨k,e⟩
   exact ⟨j,trivial,Nat.add_le_add_right (w j).2.1 d,(w j).2.2⟩

theorem adaptiveLower (n : Nat) (accept : List Bool → Prop)
 (yes : accept (hist q (up L d) d n))
 (sound : ∀ (J : Type) (R : Library J S Y), accept (hist q R d n) → Holds L R d) :
 ∃ p : Pos L d q n → I, Basis L p := by
 have e (k : Pos L d q n) : ∃ i,L.enabled i ∧ L.cost i ≤ (asked L d q k.val.val).budget ∧
     ∀ y, JointUniversal.pass (asked L d q k.val.val).plant (asked L d q k.val.val).state (L.cells i y) :=
   k.property
 let p := fun k => (e k).choose
 have w := fun k => (e k).choose_spec
 have ok := sound _ (copyMenu L p d) ((matched L d q n p w).symm ▸ yes)
 refine ⟨p,fun k => (w k).1,?_⟩
 intro i a
 obtain ⟨k,_,l,o⟩ := (priceIff _ _ _).mp ok i a
 change L.cost (p k)+d ≤ L.cost i+d at l
 exact ⟨k,(w k).1,by omega,o⟩
#print axioms adaptiveLower
end MovingSuite
namespace MovingSuite
open Suite7 Portfolio7
def dropLane (n : Nat) (i : Fin n) (d : Nat) : Library (Fin n) (Fin n) Unit :=
 ⟨fun j => j ≠ i, fun _ => d,(lanes n).cells⟩
theorem loses (n : Nat) (i : Fin n) (d : Nat) : ¬ Holds (lanes n) (dropLane n i d) d := by
 intro h
 obtain ⟨j,a,_,o⟩ := (priceIff _ _ _).mp h i trivial
 exact a (laneOrder i j ⟨trivial,Nat.le_refl _,o⟩)

-- It suffices for the candidate class to contain the full and n single-deletion libraries.
theorem deletionLower {n m : Nat} (d : Nat) (q : Query (Fin n)) (acc : List Bool → Prop)
 (yes : acc (hist q (up (lanes n) d) d m))
 (no : ∀ i, ¬ acc (hist q (dropLane n i d) d m)) :
 ∃ f : Fin n → Fin m, ∀ i j, f i=f j → i=j := by
 classical
 let T := asked (lanes n) d q
 have sep (i : Fin n) : ∃ k : Fin m, passes (lanes n) (T k.val) 0 ∧
     ¬passes (dropLane n i d) (T k.val) d := by
   apply Classical.byContradiction
   intro e
   apply no i
   rw [repeatTrace (lanes n) d q (dropLane n i d) m]
   · exact yes
   intro k
   constructor
   · rintro ⟨j,_,_,l⟩
     exact ⟨j,trivial,Nat.zero_le _,l⟩
   · intro w
     exact Classical.byContradiction (fun b => e ⟨k,w,b⟩)
 refine ⟨fun i => (sep i).choose,?_⟩
 intro i j he
 have u := (sep i).choose_spec
 have v := (sep j).choose_spec
 change (sep i).choose=(sep j).choose at he
 rw [he] at u
 obtain ⟨l,_,_,w⟩ := u.1
 have aux (k : Fin n) (a : ¬ passes (dropLane n k d) (T (sep j).choose.val) d) : l=k :=
   Classical.byContradiction (fun r => a ⟨l,r,by change d ≤ _ + d; omega,w⟩)
 exact (aux i u.2).symm.trans (aux j v.2)
#print axioms loses
#print axioms deletionLower
end MovingSuite
