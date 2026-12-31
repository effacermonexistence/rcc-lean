import EnvelopeGame

/- A concrete unbounded improvement witness, not a frontier-intelligence claim.
A program is a bounded prefix of a total table. Its callable interface abstains
outside the prefix. Inside the sandbox the table can be replaced arbitrarily.
Certification checks the entire larger prefix by a finite algorithm. -/
namespace Builder

structure Program where
  size : Nat
  cell : Nat → Nat

def query (p : Program) (k : Nat) : Option Nat :=
  if k < p.size then some (p.cell k) else none

def Correct (p : Program) := ∀ k, k<p.size → p.cell k = k*k

def accepts (p q : Program) :=
  decide (p.size < q.size) &&
    (List.range q.size).all (fun k => decide (q.cell k=k*k))

def install (p q : Program) := if accepts p q then q else p

theorem criterion (p q : Program) : accepts p q=true ↔ p.size<q.size ∧ Correct q := by
  simp [accepts,List.all_eq_true,List.mem_range,Correct]

theorem keeps {p : Program} (h : Correct p) (q : Program) : Correct (install p q) := by
  unfold install
  split
  · rename_i ok;exact ((criterion p q).mp ok).2
  exact h

theorem increasing (p q : Program) : p.size≤(install p q).size := by
  unfold install
  split
  · rename_i ok;exact Nat.le_of_lt ((criterion p q).mp ok).1
  exact Nat.le_refl _

theorem noRegression {p : Program} (h : Correct p) (q : Program) {k : Nat} (old : k<p.size) :
    query (install p q) k = query p k := by
  have l := Nat.lt_of_lt_of_le old (increasing p q)
  simp only [query,if_pos l,if_pos old,keeps h q k l,h k old]

theorem strictlyMore {p q : Program} (h : accepts p q=true) :
    query p p.size=none ∧ query (install p q) p.size=some (p.size*p.size) := by
  obtain ⟨l,c⟩ := (criterion p q).mp h
  simp [query,install,h,l,c _ l]

def initial : Program := ⟨1,fun _ => 0⟩

theorem firstCorrect : Correct initial := by
  intro k e
  change k<1 at e
  have h : k=0 := by omega
  subst k;rfl

-- Use only the preceding program's last answer and addition. No external
-- example stream is supplied; multiplication is used by the checker.
def extend (p : Program) : Program :=
  ⟨p.size+1, fun k => if k=p.size then
    p.cell (p.size-1)+(p.size-1)+(p.size-1)+1 else p.cell k⟩

theorem stepValid {p : Program} (hp : Correct p) (pos : 0<p.size) :
    accepts p (extend p)=true := by
  apply (criterion ..).mpr
  refine ⟨Nat.lt_succ_self _,?_⟩
  intro k e
  change k<p.size+1 at e
  by_cases h : k=p.size
  · subst k
    simp only [extend,if_pos rfl,hp (p.size-1) (by omega)]
    have a : p.size-1+1=p.size := by omega
    calc
      _ = (p.size-1+1)*(p.size-1+1) := by simp [Nat.mul_add,Nat.add_mul];omega
      _ = _ := congrArg (fun v : Nat => v*v) a
  simp only [extend,if_neg h,hp k (by omega)]

def series : Nat → Program
  | 0 => initial
  | t+1 => install (series t) (extend (series t))

theorem growth (t : Nat) : Correct (series t) ∧ (series t).size=t+1 := by
  induction t with
  | zero => exact ⟨firstCorrect,rfl⟩
  | succ t ih =>
    have v := stepValid ih.1 (by omega)
    rw [series]
    exact ⟨keeps ih.1 _,by rw [install,if_pos v];simp [extend,ih.2]⟩

theorem productive (t : Nat) :
    query (series t) (t+1)=none ∧
    query (series (t+1)) (t+1)=some ((t+1)*(t+1)) ∧
    ∀ j, j≤t → query (series (t+1)) j=query (series t) j := by
  obtain ⟨_,l⟩ := growth t
  obtain ⟨c,u⟩ := growth (t+1)
  refine ⟨by simp [query,l],?_,?_⟩
  · have e : t+1<(series (t+1)).size := by omega
    simp only [query,if_pos e,c _ e]
  intro j h
  exact noRegression (growth t).1 _ (by omega)

-- Checking every new prefix has a cost. Count the positions on the accepted
-- path only; no wall-clock, memory, throughput or total work bound follows.
def checks : Nat → Nat
  | 0 => 0
  | t+1 => checks t + (series (t+1)).size

theorem exactChecks (t : Nat) : 2*checks t=t*(t+3) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [checks,(growth (t+1)).2]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

def wrong : Program := ⟨2,fun _ => 0⟩
theorem wrongBlocked : accepts initial wrong=false ∧ (install initial wrong).size=1 := by decide
end Builder
