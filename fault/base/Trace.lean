import Std
namespace Boundary
structure LTS (S E : Type) where
  init : S → Prop
  step : S → E → S → Prop
namespace LTS
variable {S T E : Type} (c : LTS S E) (m : LTS T E)
def post (U : S → Prop) (e : E) (t : S) := ∃ s,U s ∧ c.step s e t
def front : List E → S → Prop
| [] => c.init
| e::w => c.post (front w) e
-- Lists in front are stored most recent event first.
def FiniteCover := ∀ w, (∃ s,c.front w s) → ∃ t,m.front w t
def runs (a : Nat → E) (f : Nat → S) :=
  c.init (f 0) ∧ ∀ i,c.step (f i) (a i) (f (i+1))
def InfiniteCover := ∀ a, (∃ f,c.runs a f) → ∃ g,m.runs a g
def Cover := c.FiniteCover m ∧ c.InfiniteCover m
structure Cert (R : S → (T → Prop) → Prop) : Prop where
  start : ∀ s,c.init s → R s m.init
  closed : ∀ s U e t,R s U → c.step s e t → R t (m.post U e)
  valid : ∀ s U,R s U → ∃ x,U x

theorem prefixLaw : c.FiniteCover m ↔ ∃ R,c.Cert m R := by
  constructor
  · intro h
    refine ⟨fun s U => ∃ w,c.front w s ∧ U=m.front w,?_,?_,?_⟩
    · exact fun s i => ⟨[],i,rfl⟩
    · rintro s _ e t ⟨w,u,rfl⟩ z
      exact ⟨e::w,⟨s,u,z⟩,rfl⟩
    · rintro s _ ⟨w,u,rfl⟩; exact h w ⟨s,u⟩
  · rintro ⟨R,h⟩ w ⟨s,u⟩
    apply h.valid s
    induction w generalizing s with
    | nil => exact h.start _ u
    | cons e w ih =>
      obtain ⟨x,b,z⟩ := u
      exact h.closed _ _ _ _ (ih _ b) z

def productive (a : Nat → E) :=
  ∃ V : Nat → S → Prop, (∃ s,c.init s ∧ V 0 s) ∧
    ∀ i s,V i s → ∃ t,c.step s (a i) t ∧ V (i+1) t

theorem streamLaw (a : Nat → E) : (∃ f,c.runs a f) ↔ c.productive a := by
  constructor
  · rintro ⟨f,i,e⟩
    refine ⟨fun n s => s=f n,⟨_,i,rfl⟩,?_⟩
    rintro j _ rfl; exact ⟨_,e j,rfl⟩
  · rintro ⟨V,⟨s,z,u⟩,h⟩
    let B := fun i => {s // V i s}
    have nex (i) (x : B i) : ∃ y : B (i+1), c.step x.val (a i) y.val := by
      obtain ⟨y,b,d⟩ := h i x.val x.property
      exact ⟨⟨y,d⟩,b⟩
    let f : ∀ n,B n := Nat.rec (motive:=B) ⟨s,u⟩ (fun i x => (nex i x).choose)
    refine ⟨fun i => (f i).val,?_,?_⟩
    · simp only [f,Nat.rec];exact z
    · intro i;simpa only [f,Nat.rec] using (nex i (f i)).choose_spec

theorem allPaths : c.Cover m ↔ (∃ R,c.Cert m R) ∧
    ∀ a,c.productive a → m.productive a := by
  unfold Cover InfiniteCover
  simp only [prefixLaw,streamLaw]

def revSeg (a : Nat → E) (i : Nat) : Nat → List E
| 0 => []
| n+1 => a (i+n) :: revSeg a i n
def span (a : Nat → E) (i : Nat) (s : S) : Nat → Prop
| 0 => True
| n+1 => ∃ t,c.step s (a i) t ∧ span a (i+1) t n
theorem shorter (a i s n) (h : c.span a i s (n+1)) : c.span a i s n := by
  induction n generalizing i s with
  | zero => trivial
  | succ n ih =>
    obtain ⟨t,z,u⟩ := h;exact ⟨t,z,ih _ _ u⟩

theorem attach (a i s n t) (e : c.step s (a (i+n)) t)
    (U : S → Prop) (h : ({c with init:=U} : LTS S E).front (revSeg a i n) s) :
    ∃ x,U x ∧ c.span a i x (n+1) := by
  -- proved via the stronger endpoint continuation lemma below
  have aux (j k : Nat) (P : S → Prop) (y : S)
      (u : ({c with init:=P} : LTS S E).front (revSeg a i j) y)
      (v : c.span a (i+j) y k) : ∃ x,P x ∧ c.span a i x (j+k) := by
    induction j generalizing y k with
    | zero => exact ⟨y,u,by simpa using v⟩
    | succ j ih =>
      obtain ⟨z,r,w⟩ := u
      rw [show j+1+k=j+(k+1) by omega]
      exact ih (k+1) z r ⟨y,w,v⟩
  exact aux n 1 U s h ⟨t,e,trivial⟩

def compactBranch :=
  (∃ L : List S, ∀ s,c.init s → s ∈ L) ∧
  ∀ s e,∃ L : List S,∀ t,c.step s e t → t ∈ L

theorem selectFinite (L : List S) (P : S → Nat → Prop)
    (down : ∀ x n,P x (n+1) → P x n)
    (h : ∀ n,∃ x ∈ L,P x n) : ∃ x ∈ L,∀ n,P x n := by
  classical
  induction L with
  | nil => obtain ⟨_,u,_⟩ := h 0;cases u
  | cons x L ih =>
    by_cases a : ∀ n,P x n
    · exact ⟨x,by simp,a⟩
    obtain ⟨k,b⟩ := Classical.not_forall.mp a
    have fold (y n j) (w : P y (n+j)) : P y n := by
      induction j with
      | zero => exact w
      | succ j r => exact r (down y _ w)
    have tail (n) : ∃ y ∈ L,P y n := by
      obtain ⟨y,l,w⟩ := h (k+n)
      rcases List.mem_cons.mp l with rfl|l
      · exact False.elim (b (fold y k n w))
      · exact ⟨y,l,fold y n k (by rwa [Nat.add_comm])⟩
    obtain ⟨y,l,w⟩ := ih tail
    exact ⟨y,List.mem_cons_of_mem _ l,w⟩

theorem compact (b : m.compactBranch) (h : c.FiniteCover m) : c.InfiniteCover m := by
  rintro a ⟨f,v,w⟩
  have along (n) : c.front (revSeg a 0 n) (f n) := by
    induction n with
    | zero => exact v
    | succ n ih => exact ⟨_,ih,by simpa using w n⟩
  have avail (n) : ∃ s,m.init s ∧ m.span a 0 s n := by
    cases n with
    | zero => obtain ⟨s,u⟩ := h [] ⟨_,v⟩;exact ⟨s,u,trivial⟩
    | succ n =>
      obtain ⟨t,s,u,z⟩ := h _ ⟨_,along (n+1)⟩
      exact m.attach a 0 s n t z m.init u
  apply (m.streamLaw a).mpr
  refine ⟨fun i s => ∀ n,m.span a i s n,?_,?_⟩
  · obtain ⟨L,r⟩ := b.1
    obtain ⟨s,_,t⟩ := selectFinite L (fun s n => m.init s ∧ m.span a 0 s n)
      (fun s n u => ⟨u.1,m.shorter _ _ _ _ u.2⟩)
      (fun n => by obtain ⟨x,l,p⟩ := avail n;exact ⟨x,r x l,l,p⟩)
    exact ⟨s,(t 0).1,fun n => (t n).2⟩
  · intro i s q
    obtain ⟨L,r⟩ := b.2 s (a i)
    obtain ⟨t,_,p⟩ := selectFinite L (fun t n => m.step s (a i) t ∧ m.span a (i+1) t n)
      (fun t n u => ⟨u.1,m.shorter _ _ _ _ u.2⟩)
      (fun n => by obtain ⟨x,l,v⟩ := q (n+1);exact ⟨x,r x l,l,v⟩)
    exact ⟨t,(p 0).1,fun n => (p n).2⟩

theorem finiteBranchLaw (b : m.compactBranch) : c.Cover m ↔ ∃ R,c.Cert m R :=
  ⟨fun h => (c.prefixLaw m).mp h.1,fun r =>
    let v := (c.prefixLaw m).mpr r
    ⟨v,c.compact m b v⟩⟩
end LTS
end Boundary
