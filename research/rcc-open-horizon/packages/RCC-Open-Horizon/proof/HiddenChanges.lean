import Counterviews
namespace HiddenChanges
open Mobile Turnover WindowBudget
-- The observer has canonical rows and a maximum number of contiguous
-- fault regimes, but is not told the change points. Empty blocks can
-- be deleted; they simplify enumeration and do not improve coverage.
def explain (b f k : Nat) (x : Log) :=
  ∃ v : View, v.length≤k ∧ v.flatten=x ∧ plausible b f v

def check (b f : Nat) : Nat → Log → Bool
  | 0,x => x.isEmpty
  | k+1,x =>
    (List.range (x.length+1)).any (fun i =>
       rejectable b f (x.take i) && check b f k (x.drop i))

theorem evaluator (b f k : Nat) (x : Log) :
    check b f k x=true ↔ explain b f k x := by
  induction k generalizing x with
  | zero =>
    constructor
    · intro h
      have e : x=[] := by simpa [check] using h
      exact ⟨[],by simp,by simp [e],by simp [plausible]⟩
    rintro ⟨v,a,t,_⟩
    have e : v=[] := by simpa using a
    subst v;subst x;rfl
  | succ k ih =>
    rw [check,List.any_eq_true]
    constructor
    · rintro ⟨i,_,g⟩
      obtain ⟨one,more⟩ := (Bool.and_eq_true ..).mp g
      obtain ⟨z,n,h,r⟩ := (ih _).mp more
      refine ⟨x.take i::z,by rw [List.length_cons];omega,?_,?_⟩
      · rw [List.flatten_cons,h,List.take_append_drop]
      intro u e;rcases List.mem_cons.mp e with eq|p
      · rw [eq];exact (executable ..).mp one
      exact r u p
    rintro ⟨v,a,t,h⟩
    cases v with
    | nil =>
      subst x
      exact ⟨0,by simp,(Bool.and_eq_true ..).mpr ⟨(executable ..).mpr
        ⟨[],by simp,by simp [fits]⟩,(ih _).mpr ⟨[],by simp,rfl,by simp [plausible]⟩⟩⟩
    | cons u z =>
      rw [List.flatten_cons] at t
      subst x
      rw [List.length_cons] at a
      refine ⟨u.length,List.mem_range.mpr (by rw [List.length_append];omega),?_⟩
      rw [List.take_left,List.drop_left]
      exact (Bool.and_eq_true ..).mpr ⟨(executable ..).mpr (h u (by simp)),
        (ih _).mpr ⟨z,by omega,rfl,fun w p => h w (by simp [p])⟩⟩

def permit (b f k : Nat) (x : Log) := !(check b f k x)

theorem exact (b f k : Nat) (x : Log) :
    permit b f k x=true ↔ ¬explain b f k x := by rw [←evaluator];simp [permit]

theorem canonical (b f k : Nat) (policy : Log → Prop) :
    (∀ x, explain b f k x → ¬policy x) ↔
    ∀ x, policy x → permit b f k x=true := by
  constructor
  · exact fun h x v => (exact ..).mpr (fun p => h x p v)
  exact fun h x v p => (exact ..).mp (h x p) v

theorem nesting (b f k j : Nat) (x : Log) (le : k≤j)
    (yes : permit b f j x=true) : permit b f k x=true := by
  apply (exact ..).mpr
  rintro ⟨v,n,g,h⟩
  exact (exact ..).mp yes ⟨v,Nat.le_trans n le,g,h⟩

theorem ceiling (b f k : Nat) (x : Log) (e : explain b f k x) :
    size x.flatten ≤ k*b+x.length*f := by
  obtain ⟨v,n,rfl,h⟩ := e
  have a := upper b f v h
  unfold allNames budget slots at a
  rw [List.length_map,←List.length_flatten] at a
  exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right b n) _)

theorem shape (k w : Nat) (p : 0<k) (l : k≤w) :
    ∃ a : List Nat, a.length=k ∧ a.sum=w ∧ ∀ i, i∈a → 0<i := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    by_cases z : k=0
    · exact ⟨[w],by simp [z],by simp,by simp;omega⟩
    obtain ⟨r,x,y,h⟩ := ih (w-1) (by omega) (by omega)
    refine ⟨1::r,by simp [x],by rw [List.sum_cons,y];omega,?_⟩
    intro i e;rcases List.mem_cons.mp e with rfl|e
    · decide
    exact h i e

def service (n r b f k w : Nat) (use : Log → Prop) :=
  ∀ x, valid n w x →
    (explain b f k x → ¬use x) ∧ (n-r≤size x.flatten → use x)

-- No assumption about the verifier's algorithm. This frontier
-- concerns all policies on this transcript with the stated service set.
theorem frontier (n r b f k w : Nat) (pos : 0<k) (limit : k≤w) :
    (∃ use, service n r b f k w use) ↔ k*b+w*f<n-r := by
  constructor
  · rintro ⟨use,p⟩
    apply Nat.lt_of_not_ge;intro low
    obtain ⟨a,t,s,j⟩ := shape k w pos limit
    have fit : (List.range (n-r)).length ≤ budget b f a := by
      rw [List.length_range,budget,t,s];exact low
    obtain ⟨v,h,e,y⟩ := Turnover.fill _ _ _ _ j fit
    have count : v.length=k := by rw [←t,←h,slots,List.length_map]
    have w1 : v.flatten.length=w := by rw [List.length_flatten,←s,←h];rfl
    unfold allNames at e
    have validV : valid n w v.flatten := by
      refine ⟨w1,?_⟩
      rw [e];intro i m
      exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp m) (Nat.sub_le _ _))
    obtain ⟨ban,need⟩ := p _ validV
    exact ban ⟨v,Nat.le_of_eq count,rfl,y⟩ (need (by rw [e,standard];omega))
  intro z;refine ⟨fun x => permit b f k x=true,?_⟩
  intro x v
  refine ⟨fun a t => (exact ..).mp t a,?_⟩
  intro t;apply (exact ..).mpr;intro bad
  have u := ceiling _ _ _ _ bad
  rw [v.1] at u;omega

-- If every epoch can change, the blanket policy reduces to a burst
-- rule even though the receiver retained the complete log.
theorem each (b f k : Nat) (x : Log) (h : x.length≤k) :
    permit b f k x=true ↔ ∃ r, r∈x ∧ b+f<size r := by
  rw [exact,←hiddenReset]
  constructor
  · intro no
    apply (hiddenReset ..).mpr
    apply Classical.byContradiction;intro fail
    apply no
    let v := x.map (fun r => [r])
    have flat : ∀ l : Log, (l.map (fun r => [r])).flatten=l := by
      intro l;induction l with
      | nil => rfl
      | cons r t ih => simp [ih]
    refine ⟨v,by simpa [v] using h,flat x,?_⟩
    intro y m
    obtain ⟨r,t,rfl⟩ := List.mem_map.mp m
    exact (singleton ..).mpr (Nat.le_of_not_lt (fun u => fail ⟨r,t,u⟩))
  rintro safe ⟨v,_,e,bad⟩
  exact (Turnover.exact ..).mp (safe v e) bad

theorem strict :
    permit 1 1 2 [[0,1],[2,3],[0,1]]=true ∧
    permit 1 1 3 [[0,1],[2,3],[0,1]]=false ∧
    permit 1 1 2 [[0,1],[0,1],[2,3]]=false := by decide +kernel
end HiddenChanges
