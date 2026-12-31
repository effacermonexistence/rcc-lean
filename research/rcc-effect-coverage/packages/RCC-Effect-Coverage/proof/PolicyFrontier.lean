import CarryScope
namespace PolicyFrontier
open Anchor Ingredients CarryScope
variable {n : Nat}

-- Cached executable form. Memoization is only a representation change.
def cache (x : Sites n) : Sites n :=
  let v := Vector.ofFn x
  fun i => v[i.val]
theorem cached (x : Sites n) : cache x=x := by
  funext i;simp [cache]
def iterate (rs : Book n) (s : Sites n) : Nat → Sites n
  | 0 => cache s
  | i+1 => cache (spread rs (iterate rs s i))
theorem memo (rs : Book n) (s : Sites n) (k : Nat) :
    iterate rs s k=roundAt rs s k := by
  induction k with
  | zero => exact cached _
  | succ k h => rw [iterate,cached,h];rfl

def decideLayer (s : Sites n) (l : Layer n) :=
  let x := iterate l.rules (arrive s l) n
  ((List.finRange n).all fun i => !(l.target i && x i),x)
theorem evaluator (s : Sites n) (l : Layer n) :
    decideLayer s l=(accepts s l,advance s l) := by
  simp [decideLayer,memo,accepts,clear,close,advance]

theorem smaller {a b : Sites n} (le : Sub a b) (l : Layer n)
    (accept : accepts b l=true) : accepts a l=true := by
  apply (safeIff ..).mpr
  intro i t h
  have y := up le l i ((Ingredients.exact ..).mpr h)
  exact (safeIff ..).mp accept i t ((Ingredients.exact ..).mp y)

theorem future {a b : Sites n} (le : Sub a b) (ls : List (Layer n))
    (ok : scan b ls=true) : scan a ls=true := by
  induction ls generalizing a b with
  | nil => rfl
  | cons l ls h =>
    rw [scan,Bool.and_eq_true] at ok ⊢
    exact ⟨smaller le l ok.1,h (up le l) ok.2⟩

-- A one-epoch test can require a whole set at once. This is only a
-- completeness argument for unrestricted future rule books.
def test (s : Sites n) (t : Fin n) : Layer n :=
  ⟨fun _ => false,[⟨(List.finRange n).filter s,t⟩],fun i => decide (i=t),
    fun i j => decide (i=j ∧ j≠t)⟩

def live (i : Fin n) : Layer n :=
  ⟨fun _ => false,[],fun j => decide (j=i),fun j k => decide (j=k)⟩

theorem singleton (i : Fin n) (a : Sites n) :
    accepts a (live i)=true ↔ a i=false := by
  apply Iff.trans (safeIff ..)
  constructor
  · intro ok
    apply Bool.eq_false_iff.mpr;intro v
    apply ok i (by simp [live])
    exact .input ((arriveIff ..).mpr (Or.inr ⟨i,v,by simp [live]⟩))
  intro no j t p
  have k : j=i := by simpa [live] using t
  subst j
  cases p with
  | input h =>
    rcases (arriveIff ..).mp h with d|⟨z,y,e⟩
    · contradiction
    have v : z=i := by simpa [live] using e
    subst z;rw [no] at y;contradiction
  | join m _ => simp [live] at m

theorem orderExact (a b : Sites n) :
    Sub a b ↔ ∀ ls : List (Layer n), scan b ls=true → scan a ls=true := by
  constructor
  · exact future
  intro h i ai
  cases v : b i
  · have y : accepts a (live i)=true := by
      have w := h [live i] (by simp [scan,(singleton ..).mpr v])
      simpa [scan] using w
    rw [(singleton ..).mp y] at ai;contradiction
  · rfl

-- Two single history summaries cannot be conflated if *every* future
-- single-site query is permitted. This is not about model token budgets.
theorem lossless {Z : Type} (encode : Sites n → Z)
    (answer : Z → List (Layer n) → Bool)
    (exactAnswers : ∀ x ls, answer (encode x) ls=scan x ls)
    (a b : Sites n) (e : encode a=encode b) : a=b := by
  have u : ∀ ls, scan a ls=scan b ls := by
    intro ls;rw [←exactAnswers,←exactAnswers,e]
  have ab := (orderExact ..).mpr (fun ls h => (u ls).trans h)
  have ba := (orderExact ..).mpr (fun ls h => (u ls).symm.trans h)
  funext i
  cases x : a i with
  | true => exact (ab i x).symm
  | false =>
    cases y : b i with
    | false => rfl
    | true => have := ba i y;rw [x] at this;contradiction

def across (family : Sites n → Prop) (ls : List (Layer n)) :=
  ∀ x, family x → scan x ls=true

theorem prune (all kept : Sites n → Prop)
    (subset : ∀ x, kept x → all x)
    (dom : ∀ x, all x → ∃ y, kept y ∧ Sub x y)
    (ls : List (Layer n)) : across all ls ↔ across kept ls := by
  constructor
  · exact fun h x k => h x (subset x k)
  intro h x b
  obtain ⟨y,k,le⟩ := dom x b
  exact future le _ (h y k)
-- The reserved output t is not itself one of the prerequisites.
-- A single conjunction can distinguish an omitted undominated world.
theorem jointTest (s x : Sites n) (t : Fin n) (fresh : s t=false) :
    accepts x (test s t)=true ↔ ¬Sub s x := by
  rw [accepts,safeIff]
  have available : ∀ j, s j=true → x j=true → arrive x (test s t) j=true := by
    intro j a b
    have ne : j≠t := by intro e;subst j;rw [fresh] at a;contradiction
    exact (arriveIff ..).mpr (Or.inr ⟨j,b,by simp [test,ne]⟩)
  constructor
  · intro ok sub
    apply ok t (by simp [test])
    apply Derives.join (r:=⟨(List.finRange n).filter s,t⟩) (by simp [test])
    intro j h
    have p := (List.mem_filter.mp h).2
    exact .input (available _ p (sub _ p))
  intro no i m tree
  have unpack : ∀ j, Derives (test s t).rules (arrive x (test s t)) j →
      arrive x (test s t) j=true ∨
      (j=t ∧ ∀ z, s z=true → Derives (test s t).rules (arrive x (test s t)) z) := by
    intro j h
    cases h with
    | input v => exact Or.inl v
    | @join r u rest =>
      simp [test] at u
      subst r
      exact Or.inr ⟨rfl,fun z k => rest z (by simp [listed,k])⟩
  have eq : i=t := by simpa [test] using m
  subst i
  rcases unpack _ tree with h|⟨_,rest⟩
  · simp [arriveIff,test] at h
  apply no
  intro j sj
  have ne : j≠t := by intro h;subst j;rw [fresh] at sj;contradiction
  rcases unpack j (rest j sj) with v|⟨bad,_⟩
  · rcases (arriveIff ..).mp v with b|⟨z,w,k⟩
    · contradiction
    have hz : z=j := by simpa [test,ne] using k
    exact hz ▸ w
  exact (ne bad).elim

theorem completeFrontier (all kept : Sites n → Prop)
    (t : Fin n) (fresh : ∀ x, all x → x t=false)
    (subset : ∀ x, kept x → all x) :
    (∀ ls, across all ls ↔ across kept ls) ↔
    ∀ x, all x → ∃ y, kept y ∧ Sub x y := by
  constructor
  · intro h x hx
    apply Classical.byContradiction;intro miss
    have good : across kept [test x t] := by
      intro y k
      have u := (jointTest x y t (fresh x hx)).mpr (fun s => miss ⟨y,k,s⟩)
      simp [scan,u]
    have a := (h _).mpr good x hx
    have b : accepts x (test x t)=true := by simpa [scan] using a
    exact (jointTest x x t (fresh x hx)).mp b (fun _ k => k)
  exact fun dom => prune all kept subset dom
end PolicyFrontier
