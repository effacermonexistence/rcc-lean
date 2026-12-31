import System

/- A site is a cell capable of carrying unmediated modification or emission
authority. It is not an ordinary data dependency. No external execution. -/
namespace Anchor
variable {n : Nat}
abbrev Sites (n : Nat) := Fin n → Bool
abbrev Edges (n : Nat) := Fin n → Fin n → Bool

structure Layout (n : Nat) where
  source : Sites n
  protectedSite : Sites n
  fixed : Edges n

-- Include storage edges in the floor if a capability survives a sample.
-- The following is the predecessor closure of all protected sites.
def expand (e : Edges n) (a : Sites n) (i : Fin n) :=
  a i || (List.finRange n).any (fun j => e i j && a j)

def mark (l : Layout n) : Nat → Sites n
  | 0 => l.protectedSite
  | k+1 => expand l.fixed (mark l k)

def red (l : Layout n) := mark l n
def viable (l : Layout n) :=
  (List.finRange n).all fun i => !(l.source i && red l i)

theorem listed (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by simp
  exact List.mem_iff_getElem.mpr ⟨i.val,h,by rw [List.getElem_finRange];rfl⟩

theorem viableIff (l : Layout n) :
    viable l=true ↔ ∀ i, l.source i=true → red l i=false := by
  simp [viable,List.all_eq_true,listed]
  constructor
  · intro h i a
    rcases h i with r|r
    · exact Bool.noConfusion (a.symm.trans r)
    exact r
  intro h i
  cases q : l.source i with
  | false => exact Or.inl rfl
  | true => exact Or.inr (h i q)

theorem expandIff (e : Edges n) (a : Sites n) (i : Fin n) :
    expand e a i=true ↔ a i=true ∨ ∃ j, e i j=true ∧ a j=true := by
  simp [expand,List.any_eq_true,listed]

def bits (a : Sites n) (j : Nat) := if h : j<n then a ⟨j,h⟩ else false
def size (a : Sites n) := Window.count (bits a) n

theorem strictCount {x y : Nat → Bool} {m : Nat}
    (h : ∀ j, j<m → x j=true → y j=true)
    (i : Nat) (b : i<m) (p : x i=false) (q : y i=true) :
    Window.count x m < Window.count y m := by
  induction m with
  | zero => omega
  | succ m ih =>
    have r : ∀ j, j<m → x j=true → y j=true := fun j t => h j (by omega)
    have z := Window.subcount r
    rw [Window.count,Window.count]
    by_cases k : i=m
    · subst i;rw [if_neg (by simp [p]),if_pos q];omega
    have a := ih r (by omega)
    by_cases w : x m=true
    · rw [if_pos w,if_pos (h m (by omega) w)];omega
    rw [if_neg w];omega

theorem growth (e : Edges n) (a : Sites n) (h : expand e a ≠ a) :
    size a < size (expand e a) := by
  have m : ∀ j, a j=true → expand e a j=true :=
    fun j b => (expandIff ..).mpr (Or.inl b)
  have x : ∃ i, a i=false ∧ expand e a i=true := by
    apply Classical.byContradiction;intro q;apply h
    funext i
    cases p : a i with
    | true => exact m i p
    | false =>
      apply Bool.eq_false_iff.mpr
      intro u
      exact q ⟨i,p,u⟩
  obtain ⟨i,p,q⟩ := x
  unfold size
  apply strictCount _ i.val i.isLt
  · simpa [bits] using p
  · simpa [bits] using q
  intro j b
  simpa [bits,b] using m ⟨j,b⟩

theorem stabilizes (l : Layout n) : expand l.fixed (red l)=red l := by
  have stable : ∀ k, mark l (k+1)=mark l k → ∀ d, mark l (k+d+1)=mark l (k+d) := by
    intro k e d
    induction d with
    | zero => exact e
    | succ d ih =>
      rw [Nat.add_succ]
      exact congrArg (expand l.fixed) ih
  apply Classical.byContradiction; intro h
  have grow : ∀ j, j≤n → size (mark l j) < size (mark l (j+1)) := by
    intro j b
    apply growth
    intro e
    have z := stable j e (n-j)
    rw [show j+(n-j)=n by omega] at z
    exact h z
  have ge : ∀ k, k≤n+1 → k≤size (mark l k) := by
    intro k
    induction k with
    | zero => intro; omega
    | succ k ih =>
      intro b; have := ih (by omega)
      have := grow k (by omega)
      omega
  have hi := ge (n+1) (by omega)
  exact Nat.not_succ_le_self n (Nat.le_trans hi (Window.bounded _ _))

inductive Leads (l : Layout n) : Fin n → Prop
 | hit {i} : l.protectedSite i=true → Leads l i
 | hop {i j} : l.fixed i j=true → Leads l j → Leads l i

theorem sound (l : Layout n) (k : Nat) (i : Fin n) (h : mark l k i=true) :
    Leads l i := by
  induction k generalizing i with
  | zero => exact .hit h
  | succ k ih =>
    rcases (expandIff ..).mp h with x|⟨j,r,q⟩
    · exact ih i x
    exact .hop r (ih j q)

theorem includes (l : Layout n) (k : Nat) (i : Fin n) (h : l.protectedSite i=true) :
    mark l k i=true := by
  induction k with
  | zero => exact h
  | succ k ih => exact (expandIff ..).mpr (Or.inl ih)

theorem reverseEdge {l : Layout n} {i j : Fin n}
    (h : l.fixed i j=true) (q : red l j=true) : red l i=true := by
  rw [←stabilizes l]
  exact (expandIff ..).mpr (Or.inr ⟨j,h,q⟩)

theorem exactRed (l : Layout n) (i : Fin n) : red l i=true ↔ Leads l i := by
  refine ⟨sound l n i,?_⟩
  intro a;induction a with
  | hit e => exact includes l _ _ e
  | hop e _ ih => exact reverseEdge e ih

-- Every safe pool closed under compulsory transfer excludes the red set.
def Pool (l : Layout n) (p : Fin n → Prop) :=
  (∀ i, p i → l.protectedSite i=false) ∧
  (∀ i j, p i → l.fixed i j=true → p j)

theorem largest (l : Layout n) :
    Pool l (fun i => red l i=false) ∧
    ∀ p, Pool l p → ∀ i, p i → red l i=false := by
  constructor
  · constructor
    · intro i a
      apply Bool.eq_false_iff.mpr;intro h
      exact Bool.noConfusion (a.symm.trans (includes l _ i h))
    intro i j a b;apply Bool.eq_false_iff.mpr;intro r
    exact Bool.noConfusion (a.symm.trans (reverseEdge b r))
  intro p g i q;apply Bool.eq_false_iff.mpr;intro b
  have a := (exactRed l i).mp b
  clear b
  induction a with
  | hit e => exact Bool.noConfusion ((g.1 _ q).symm.trans e)
  | hop e _ ih => exact ih (g.2 _ _ q e)
end Anchor
