import Unroll
namespace BoundedPoll
open Poll Assurance HistoryLaw
variable {W I : Type}
variable (v : W → I → Bool)
def errors : {n : Nat} → Tree I n → W → Word n → Nat
 | _,.leaf,_,_ => 0
 | _,.ask i t,x,z =>
   (if v x i=z 0 then 0 else 1) + errors (t (z 0)) x (tail z)

theorem atLeastOne {n : Nat} (t : Tree I n) (x : W) (z : Word n) :
    errors v t x z < n ↔ accurate v t x z := by
  induction t with
  | leaf => simp [errors,accurate]
  | ask i t ih =>
    rw [errors,accurate,← ih]
    have upper {k : Nat} (d : Tree I k) (y : Word k) : errors v d x y≤k := by
      induction d with
      | leaf => exact Nat.zero_le _
      | ask j s h =>
        have a := h (y 0) (tail y)
        rw [errors];split <;> omega
    have := upper (t (z 0)) (tail z)
    by_cases e : v x i=z 0
    · rw [if_pos e];exact iff_of_true (by omega) (.inl e)
    rw [if_neg e,or_iff_right e];omega

-- A common returned transcript across different worlds is constructed on
-- the very same tree even when every next question depends on prior replies.
theorem blend {n : Nat} (t : Tree I n) (x y : W) (a b : Nat) (h : n≤a+b) :
    ∃ z,errors v t x z≤a ∧ errors v t y z≤b := by
  induction t generalizing a b with
  | leaf => exact ⟨fun _ => false,Nat.zero_le _,Nat.zero_le _⟩
  | @ask n i q ih =>
    have aux (d : Bool) (a b) (p : n≤a+b) :
        ∃ z : Word (n+1), z 0=d ∧
          errors v (q d) x (tail z)≤a ∧ errors v (q d) y (tail z)≤b := by
      obtain ⟨u,l,r⟩ := ih d a b p
      have e : tail (head d u)=u := by funext j;simp [tail,head]
      exact ⟨head d u,rfl,by rw [e];exact l,by rw [e];exact r⟩
    by_cases s : a=0
    · obtain ⟨z,m,l,r⟩ := aux (v x i) a (b-1) (by omega)
      refine ⟨z,?_,?_⟩
      · rw [errors,m,if_pos rfl];omega
      rw [errors,m];split <;> omega
    obtain ⟨z,m,l,r⟩ := aux (v y i) (a-1) b (by omega)
    refine ⟨z,?_,?_⟩
    · rw [errors,m];split <;> omega
    rw [errors,m,if_pos rfl];omega

theorem serial {n : Nat} (c : Fin n → I) (x : W) (z : Word n) :
    errors v (linear c) x z = dist (fun i => v x (c i)) z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [linear,errors,dist,ih];rfl

theorem exactCommand (n b : Nat) :
    (∃ t : Tree (Bool → Bool) n,deploy toy prefer
      (fun x z => errors (fun w i => i w) t x z≤b)) ↔ 2*b+1≤n := by
  constructor
  · rintro ⟨t,p,h⟩
    apply Classical.byContradiction;intro e
    obtain ⟨z,l,k⟩ := blend (fun w i => i w) t true false b b (by omega)
    have a := unique toy (p z) (h _ _ l) (h _ _ k)
    exact Bool.noConfusion (congrFun (congrFun a []) none)
  intro h
  obtain ⟨c,u⟩ := (identification n b).mpr h
  refine ⟨linear (fun i w => c w i),?_⟩
  simp only [serial]
  exact u

-- Two tasks, same fault budget, different required resources.
theorem contrast (b : Nat) (p : 0<b) :
    (¬∃ t : Tree (Bool → Bool) (b+1),deploy toy prefer
      (fun x z => errors (fun w i => i w) t x z≤b)) ∧
    (∃ t : Tree Nat (b+1),cover (risky b) (Adaptive.block b)
       (fun x z => errors (ThresholdMenu.cutoff b) t x z≤b)) ∧
    (∀ c : Fin (b+1) → Nat,¬cover (risky b) (Adaptive.block b)
       (fun x z => errors (ThresholdMenu.cutoff b) (linear c) x z≤b)) := by
  have same (t : Tree Nat (b+1)) :
      (fun x z => errors (ThresholdMenu.cutoff b) t x z≤b) =
       accurate (ThresholdMenu.cutoff b) t := by
    funext x z;exact propext (Nat.lt_succ_iff.symm.trans (atLeastOne _ t x z))
  rw [exactCommand]
  simp only [same]
  exact ⟨by omega,(ThresholdMenu.online ..).mpr (Nat.le_refl _),
    ThresholdMenu.fixedFails b _ (by omega)⟩
end BoundedPoll
