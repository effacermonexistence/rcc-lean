import Intervention
namespace Lineage
open TraceBudget

-- A live token can be rewritten once per step. Which kind, which rule
-- and where in the inventory are unrestricted. A rule may spawn copies.
abbrev Menu (K : Type) := K → List (Nat × List K)
variable {K : Type} (R : Menu K)
inductive Rewrite : Graph (List K) where
  | issue (l r : List K) {x : K} {c : Nat} {u : List K} (m : (c,u) ∈ R x) :
     Rewrite (l ++ x::r) c (l ++ u ++ r)

def total (v : K → Nat) : List K → Nat
  | [] => 0
  | x::xs => v x+total v xs

def best (v : K → Nat) : List (Nat × List K) → Nat
  | [] => 0
  | (c,u)::t => max (c+total v u) (best v t)

-- No input budget. n bounds tree depth in this evaluation, not execution.
def level : Nat → K → Nat
  | 0,_ => 0
  | n+1,x => max (level n x) (best (level n) (R x))

def active (seed : List K) (x : K) :=
  ∃ c U, Walk (Rewrite R) seed c U ∧ x∈U

def prices (seed : List K) (v : K → Nat) :=
  ∀ x, active R seed x → ∀ c u, (c,u) ∈ R x → c+total v u≤v x

theorem add (v : K → Nat) (s t : List K) :
    total v (s++t)=total v s+total v t := by
  induction s with
  | nil => simp [total]
  | cons => simp_all [total,Nat.add_assoc]

theorem totalMono {v w : K → Nat} (s : List K) (e : ∀ x ∈ s, v x≤w x) :
    total v s ≤ total w s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    exact Nat.add_le_add (e x (by simp)) (ih (fun y a => e y (by simp [a])))

theorem credit {x : K} {s : List K} (h : x∈s) (v : K → Nat) : v x≤total v s := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  rw [add,total];omega

theorem bestGe {c : Nat} {u : List K} {m : List (Nat × List K)} (k : (c,u) ∈ m) (v : K → Nat) :
    c+total v u≤best v m := by
  induction m with
  | nil => simp at k
  | cons p t ih =>
    obtain ⟨a,l⟩ := p
    rw [best]
    rcases List.mem_cons.mp k with h|h
    · cases h;exact Nat.le_max_left _ _
    exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem chosen (v : K → Nat) (m : List (Nat × List K)) (h : 0<best v m) :
    ∃ c u, (c,u)∈m ∧ c+total v u=best v m := by
  induction m with
  | nil => simp [best] at h
  | cons p t ih =>
    obtain ⟨a,l⟩ := p
    rw [best] at h ⊢
    by_cases e : best v t≤a+total v l
    · exact ⟨a,l,by simp,by omega⟩
    obtain ⟨c,u,k,p⟩ := ih (by omega)
    exact ⟨c,u,List.mem_cons_of_mem _ k,by omega⟩

theorem inc {m n} (l : m≤n) (x : K) : level R m x≤level R n x := by
  induction n with
  | zero =>
    have : m=0 := by omega
    subst m;exact Nat.le_refl _
  | succ n ih =>
    by_cases u : m=n+1
    · subst m;exact Nat.le_refl _
    rw [level]
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem earns {x : K} {u : List K} {c : Nat} (k : (c,u)∈R x) (j : Nat) :
    c+total (level R j) u ≤ level R (j+1) x := by
  rw [level]
  exact Nat.le_trans (bestGe k _) (Nat.le_max_right _ _)

-- A real finite interleaving has no more yield than some finite tree depth.
theorem finiteHeight {s t c} (p : Walk (Rewrite R) s c t) :
    ∃ n, c≤total (level R n) s := by
  induction p with
  | nil => exact ⟨0,Nat.zero_le _⟩
  | @step _ _ _ _ _ q _ ih =>
    obtain ⟨j,b⟩ := ih
    cases q with
    | issue l r h =>
      refine ⟨j+1,?_⟩
      have f := earns R h j
      have m := totalMono l (fun x _ => inc R (n:=j+1) (Nat.le_succ j) x)
      have w := totalMono r (fun x _ => inc R (n:=j+1) (Nat.le_succ j) x)
      rw [add,add] at b
      rw [add,total];omega

theorem keep {s t c} (h : Walk (Rewrite R) s c t) (l r : List K) :
    Walk (Rewrite R) (l++s++r) c (l++t++r) := by
  induction h with
  | nil => exact .nil _
  | step k _ ih =>
    refine .step ?_ ih
    cases k with
    | issue x y h =>
      simpa only [List.append_assoc,List.cons_append] using
        Rewrite.issue (R:=R) (l++x) (y++r) h

theorem sumWitness (s : List K) (v : K → Nat)
    (w : ∀ x, ∃ t, Walk (Rewrite R) [x] (v x) t) :
    ∃ t, Walk (Rewrite R) s (total v s) t := by
  induction s with
  | nil => exact ⟨[],.nil _⟩
  | cons x u ih =>
    obtain ⟨a,m⟩ := w x
    obtain ⟨t,b⟩ := ih
    have k : Walk (Rewrite R) (a++u) (total v u) (a++t) := by
      simpa using keep R b a []
    exact ⟨_,cat _ (keep R m [] u) k⟩

theorem realize (n : Nat) : ∀ x, ∃ t, Walk (Rewrite R) [x] (level R n x) t := by
  induction n with
  | zero => exact fun x => ⟨[x],.nil _⟩
  | succ n ih =>
    intro x
    rw [level]
    by_cases e : best (level R n) (R x) ≤ level R n x
    · rw [Nat.max_eq_left e];exact ih x
    obtain ⟨c,u,h,k⟩ := chosen (level R n) (R x) (by omega)
    obtain ⟨t,p⟩ := sumWitness R u _ ih
    rw [Nat.max_eq_right (by omega),←k]
    have j : Rewrite R [x] c u := by simpa using Rewrite.issue (R:=R) [] [] h
    exact ⟨t,.step j p⟩

theorem depthIff (seed : List K) (B : Nat) :
    cap (Rewrite R) seed B ↔ ∀ n, total (level R n) seed≤B := by
  constructor
  · intro h n
    obtain ⟨_,q⟩ := sumWitness R seed _ (realize R n)
    exact h _ _ q
  intro f c t u
  obtain ⟨n,e⟩ := finiteHeight R u
  exact Nat.le_trans e (f n)

theorem soundPrices (seed : List K) {v} (h : prices R seed v) :
    cap (Rewrite R) seed (total v seed) := by
  apply TraceBudget.sound
  rintro x ⟨k,u⟩ _ y b
  cases b with
  | @issue l r i _ _ m =>
    have f := h i ⟨k,_,u,by simp⟩ _ _ m
    rw [add,add,add,total]
    omega
end Lineage
