import Deployment
namespace Endo.Change
open Drift Deploy

/- The actual destination may depend on the entire hit/miss history.
   Each hit chooses an allowed edge; misses need not be harmless: the
   miss coordinate of the current plant and its budget both change. -/
structure Graph (V : Type) where
  root : V
  edge : V → V → Prop
  cap : V → Nat → Nat
  aging : ∀ v {m n}, m ≤ n → cap v m ≤ cap v n
  carries : ∀ {v w}, edge v w → ∀ m, cap v m ≤ cap w m

variable {V X A : Type} {d : Nat} (G : Graph V)
structure Plan where
  atLog : List Bool → V
  start : atLog []=G.root
  fail : ∀ h,atLog (false::h)=atLog h
  pass : ∀ h,G.edge (atLog h) (atLog (true::h))

variable (u : Plan G) (p : Policy d)
def limit (h : List Bool) := G.cap (u.atLog h) (h.count false)
def valid (x : World d) := ∀ t,switches x (t+1) ≤ limit G u (log p x t)
def plant (Z : V → Plant X A) (h : List Bool) := Z (u.atLog h)
def blocked (d : Nat) (v : V) (k : Nat) := G.cap v (d*(k+1)) ≤ k

theorem increasing (h : List Bool) (b : Bool) : limit G u h ≤ limit G u (b::h) := by
  cases b
  · simp [limit,u.fail]
    exact G.aging _ (Nat.le_succ _)
  · simp [limit]
    exact G.carries (u.pass h) _

theorem existsPath : ∃ x,valid G u p x := by
  let j := zeroMode d
  exact ⟨fun _ => j,fun t => Nat.le_trans (constant (fun _ => 0) j (t+1)) (Nat.zero_le _)⟩

-- One switch token can cover d consecutive misses, even for a learner
-- that knows the rule. The state records the *unused* part of the block.
structure Trap (d : Nat) where
  h : List Bool
  j : Nat
  fuel : Nat
  a : Mode d

def debt (q : Trap d) :=
  d*(q.j+1) ≤ q.h.count false + q.fuel ∧
  ∀ i,i<q.fuel → p (List.replicate i false ++ q.h)≠q.a
noncomputable def freshGuard (h : List Bool) (j : Nat) : Trap d :=
  ⟨h,j,d,avoid (fun i => p (List.replicate i false ++ h))⟩
theorem beginBlock (h : List Bool) (j : Nat) (w : d*j≤h.count false) :
    debt p (freshGuard p h j) := by
  refine ⟨?_,avoidSpec _⟩
  simp only [freshGuard,Nat.mul_succ];omega

def after (q : Trap d) : Trap d :=
  ⟨decide (p q.h=q.a)::q.h,q.j,q.fuel-1,q.a⟩
theorem tailDebt {q} (h : debt p q) : debt p (after p q) := by
  have m := h.1
  by_cases k : 0<q.fuel
  · have a : p q.h≠q.a := by simpa using h.2 0 k
    constructor
    · simp [after,a];omega
    intro i v
    change i<q.fuel-1 at v
    have w := h.2 (i+1) (by omega)
    simpa [after,a,List.replicate_succ',List.append_assoc] using w
  have z : q.fuel=0 := by omega
  constructor
  · simp [after,z,List.count_cons];split <;> omega
  simp [after,z]

noncomputable def next (q : Trap d) : Trap d :=
  let y := after p q
  if y.fuel=0 ∧ y.j<limit G u y.h then freshGuard p y.h (y.j+1) else y
noncomputable def state : Nat → Trap d
  | 0 => freshGuard p [] 0
  | i+1 => next G u p (state i)
noncomputable def hostile (i) := (state G u p i).a

theorem history (i : Nat) : log p (hostile G u p) i=(state G u p i).h := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [log,ih]
    simp only [hostile,state,next]
    split <;> rfl

theorem owes (i : Nat) : debt p (state G u p i) := by
  induction i with
  | zero => exact beginBlock p [] 0 (by simp)
  | succ i ih =>
    have n := tailDebt p ih
    unfold debt at n
    rw [state]
    unfold next
    dsimp only
    split
    next z =>
      apply beginBlock
      simpa only [z.1,Nat.add_zero] using n.1
    exact n

theorem ready (pos : 0<d) (i : Nat) :
    let q := state G u p i
    q.j≤limit G u q.h ∧ (q.fuel=0 → limit G u q.h≤q.j) := by
  induction i with
  | zero =>
    exact ⟨Nat.zero_le _,fun z => False.elim (Nat.ne_of_gt pos z)⟩
  | succ i ih =>
    have v : (after p (state G u p i)).j ≤ limit G u (after p (state G u p i)).h :=
      Nat.le_trans ih.1 (increasing G u _ _)
    rw [state]
    unfold next
    dsimp only
    split
    next k => exact ⟨k.2,fun z => False.elim (Nat.ne_of_gt pos z)⟩
    next k => exact ⟨v,fun z => Nat.le_of_not_lt (fun l => k ⟨z,l⟩)⟩

theorem counted (i : Nat) : switches (hostile G u p) (i+1)≤(state G u p i).j := by
  induction i with
  | zero => simp [switches]
  | succ i ih =>
    rw [switches,Nat.add_sub_cancel]
    generalize e : switches (hostile G u p) (i+1)=w at *
    unfold hostile
    rw [state]
    unfold next
    dsimp only
    split
    · simp only [freshGuard,after]; split <;> omega
    simp only [after,if_true,Nat.add_zero];exact ih

theorem admissible (pos : 0<d) : valid G u p (hostile G u p) := by
  intro t
  rw [history]
  exact Nat.le_trans (counted G u p t) (ready G u p pos t).1

-- Simultaneous hardness: one legal path certifies a full barrier before
-- EVERY hit, not a different adverse world for each requested score.
theorem paidBefore (pos : 0<d) (i : Nat)
    (hit : p (log p (hostile G u p) i)=hostile G u p i) :
    ∃ k, blocked G d (u.atLog (log p (hostile G u p) i)) k ∧
      d*(k+1)≤misses p (hostile G u p) i := by
  have z := owes G u p i
  have r := ready G u p pos i
  unfold misses
  rw [history] at hit ⊢
  have dry : (state G u p i).fuel=0 := by
    apply Nat.eq_zero_of_not_pos
    intro l
    have n := z.2 0 l
    exact n (by simpa [hostile] using hit)
  have q := z.1
  rw [dry,Nat.add_zero] at q
  exact ⟨_,Nat.le_trans (G.aging _ q) (r.2 dry),q⟩

theorem nextHit (x : World d) (n t : Nat) (h : wins p x n<wins p x t) :
    ∃ i, n≤i ∧ i<t ∧ wins p x i=wins p x n ∧
      u.atLog (log p x i)=u.atLog (log p x n) ∧ p (log p x i)=x i := by
  induction t generalizing n with
  | zero => have := up p x 0 n (Nat.zero_le _);omega
  | succ t ih =>
    by_cases k : wins p x n<wins p x t
    · obtain ⟨i,r,s,j⟩ := ih n k
      exact ⟨i,r,by omega,j⟩
    have a := outcome p x t
    have b : n≤t := by
      apply Nat.le_of_not_gt
      intro l;have := up p x (t+1) n l;omega
    have c : wins p x t=wins p x n := by omega
    have z : p (log p x t)=x t := by
      by_cases w : p (log p x t)=x t
      · exact w
      have no : wins p x (t+1)=wins p x t := by simp [wins,log,w]
      omega
    refine ⟨t,b,Nat.lt_succ_self _,c,?_,z⟩
    clear h a z k ih
    induction b with
    | refl => rfl
    | @step t l it =>
      change wins p x (t+1)=wins p x n at c
      have d₀ := up p x n t l
      have d₁ := up p x t (t+1) (Nat.le_succ _)
      have v : p (log p x t) ≠ x t := by
        intro m
        have y : wins p x (t+1)=wins p x t+1 := by simp [wins,log,m]
        omega
      rw [log,decide_eq_false v,u.fail]
      exact it (by omega)
end Endo.Change
