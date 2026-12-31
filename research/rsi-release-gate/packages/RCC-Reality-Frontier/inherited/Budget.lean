import WidthRate
namespace Assurance
variable {X : Type}
-- Counts and distances of physical returns; no independence distribution.
def dist : {n : Nat} → Word n → Word n → Nat
 | 0,_,_ => 0
 | _+1,x,y => (if x 0=y 0 then 0 else 1) + dist (fun i => x i.succ) (fun i => y i.succ)
def report {n : Nat} (b : Nat) (c : X → Word n) (w : X) (z : Word n) := dist (c w) z≤b
def inv {n : Nat} (x : Word n) := fun i => !(x i)
theorem distMax {n : Nat} (x y : Word n) : dist x y≤n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := ih (fun i => x i.succ) (fun i => y i.succ)
    rw [dist];split <;> omega
theorem distSelf {n : Nat} (x : Word n) : dist x x=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dist,ih];simp

theorem complement {n : Nat} (x y : Word n) : dist x y+dist x (inv y)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun i => x i.succ) (fun i => y i.succ)
    rw [dist,dist]
    unfold inv at *
    dsimp only at h
    cases x 0 <;> cases y 0 <;> simp <;> omega

theorem perfect {n : Nat} (x y : Word n) : dist x y=0 ↔ x=y := by
  induction n with
  | zero => exact ⟨fun _ => funext fun i => Fin.elim0 i,fun _ => rfl⟩
  | succ n ih =>
    refine ⟨?_,fun e => by rw [e,distSelf]⟩
    intro e
    rw [dist] at e
    have s : x 0=y 0 := by split at e <;> first | assumption | omega
    have t := (ih (fun i => x i.succ) (fun i => y i.succ)).mp (by omega)
    funext i;cases i using Fin.cases
    · exact s
    exact congrFun t _

theorem extreme {n : Nat} (c : X → Word n) :
    report n (fun x => (c x : Word n)) = fun _ _ => True := by
  funext x y;exact propext (iff_true_intro (distMax ..))
theorem lastHonest {n : Nat} (c : X → Word (n+1)) : report n c=one c := by
  funext x y;apply propext
  have u := complement (c x) y
  have s : ¬one c x y ↔ dist (c x) (inv y)=0 :=
    (missing c x y).trans (perfect _ _).symm
  unfold report
  constructor
  · intro t;apply Classical.byContradiction;intro q;have := s.mp q;omega
  intro t;have := mt s.mpr (fun e => e t);omega

-- Radius condition in addition form avoids truncated subtraction when b≥n.
theorem reduction {F : (X → Prop) → Prop} (h : closedDown F)
    (B : X → Prop) {n : Nat} (c : X → Word n) (b : Nat) :
    cover F B (report b c) ↔
    ∀ A : X → Prop,(∀ x,A x → B x) → ¬F A →
      ∀ y,∃ x,A x ∧ dist (c x) y + b < n := by
  rw [exclusion h]
  constructor
  · intro e A t z y
    obtain ⟨x,a,d⟩ := e A t z (inv y)
    have := complement (c x) y
    unfold report at d;exact ⟨x,a,by omega⟩
  intro e A t z y
  obtain ⟨x,a,d⟩ := e A t z (inv y)
  have := complement (c x) y
  refine ⟨x,a,?_⟩;unfold report;omega

theorem blind {F : (X → Prop) → Prop} {A : X → Prop} {n b : Nat} (c : X → Word n)
    (e : ¬F A) (h : cover F A (report b c)) : b<n := by
  have x : A=(fun x => A x ∧ report b c x (fun _ => false)) → False :=
    fun t => e (t.symm ▸ h (fun _ => false))
  apply Classical.byContradiction;intro bad
  apply x;funext y;apply propext
  exact ⟨fun a => ⟨a,Nat.le_trans (distMax ..) (by omega)⟩,And.left⟩

-- For EXACTLY TWO different obligations, no encoding works at n≤2b.
def patch : Nat → {n : Nat} → Word n → Word n → Word n
 | _,0,x,_ => x
 | b,_+1,x,y => Fin.cases (if b=0 then x 0 else y 0)
     (patch (b-1) (fun i => x i.succ) (fun i => y i.succ))

theorem midway {n : Nat} (x y : Word n) (b : Nat) :
    dist x (patch b x y) ≤ b ∧ dist y (patch b x y) ≤ n-b := by
  induction n generalizing b with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    have a := ih (fun i => x i.succ) (fun i => y i.succ) (b-1)
    rw [patch,dist,dist]
    simp only [Fin.cases_zero,Fin.cases_succ]
    generalize patch (b-1) (fun i : Fin n => x i.succ) (fun i => y i.succ) = tail at a ⊢
    change (if x 0=(if b=0 then x 0 else y 0) then 0 else 1)+dist (fun i => x i.succ) tail ≤ b ∧
      (if y 0=(if b=0 then x 0 else y 0) then 0 else 1)+dist (fun i => y i.succ) tail ≤ n+1-b
    by_cases e : b=0
    · simp only [if_pos e,if_pos rfl,ite_true]; split <;> omega
    simp only [if_neg e,if_pos rfl,ite_true]; split <;> omega

open HistoryLaw
theorem identification (n b : Nat) :
    (∃ c : Bool → Word n,deploy toy prefer (report b c)) ↔ 2*b+1≤n := by
  constructor
  · rintro ⟨c,p,h⟩
    have t := midway (c true) (c false) b
    apply Classical.byContradiction;intro e
    have q := unique toy _ (h true _ t.1) (h false _ (by unfold report;omega))
    exact Bool.noConfusion (congrFun (congrFun q []) none)
  intro e
  let c := fun (x : Bool) (_ : Fin n) => x
  refine ⟨c,(deployIff _ _ _ (fun w => ⟨c w,by unfold report;rw [distSelf];omega⟩)).mpr
    ⟨fun w => ⟨_,canFit w⟩,?_⟩⟩
  have t (v : Bool) (z : Word n) :
      dist (c v) z + dist (c (!v)) z=n := by
    have s (k : Nat) (x : Word k) :
        dist (fun _ => v) x + dist (fun _ => !v) x=k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have := ih (fun i => x i.succ)
        rw [dist,dist]
        cases v <;> cases x 0 <;> simp at * <;> omega
    exact s n z
  intro x y z a d
  unfold report at a d
  have u := t x z
  cases x <;> cases y <;> simp only [Bool.not_true,Bool.not_false] at u <;> first | rfl | omega

-- Exact minimum number of returns for fixed fault budget b when k≥b.
open Adaptive
theorem cheapest (k b : Nat) (h : b≤k) :
    (∃ c : Site → Word (b+1),cover (risky k) (block k) (report b c)) ∧
    ∀ n (c : Site → Word n),cover (risky k) (block k) (report b c) → b+1≤n := by
  refine ⟨?_,fun n c e => blind c (needs k) e⟩
  obtain ⟨c,w⟩ := (boundary k (b+1)).mpr (by omega)
  exact ⟨c,by rw [lastHonest];exact w⟩
end Assurance
