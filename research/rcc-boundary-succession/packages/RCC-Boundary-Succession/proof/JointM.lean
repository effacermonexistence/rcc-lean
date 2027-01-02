import EnvelopeM
namespace Mutable
open Blueprint
variable {S W I R A J : Type} (D : Plant S W I R A J)

-- Inverse resource calculus. Read-once applies to observation actions;
-- final hardware may use a resource that was also queried.
def combine (B : Bel W) (i : I) (f : R → Pool I) : Pool I :=
  fun j => j=i ∨ ∃ r, possible D B i r ∧ f r j

def leafNeed (X : S → Prop) (B : Bel W) (N : Pool I) :=
  ∃ a, terminal D X B a ∧ N=D.needs a

def demand (X : S → Prop) : Nat → Bel W → Pool I → Pool I → Prop
  | 0,B,_,N => leafNeed D X B N
  | m+1,B,U,N => leafNeed D X B N ∨
    ∃ i f, U i ∧ (∀ r, possible D B i r → demand X m (post D B i r) (minus U i) (f r))
      ∧ N=combine D B i f

-- During a read, available ports are U intersect installed P.
-- Actuation, in contrast, may use any installed resource.
def both (U P : Pool I) : Pool I := fun i => U i ∧ P i

theorem matchNeed (P : Pool I) (X : S → Prop) (m : Nat) (B : Bel W) (U : Pool I) :
    win (game D X P) m B (both U P) ↔
    ∃ N, demand D X m B U N ∧ sub N P := by
  classical
  induction m generalizing B U with
  | zero =>
    constructor
    · rintro ⟨a,h,v⟩;exact ⟨_,⟨a,v,rfl⟩,h⟩
    rintro ⟨_,⟨a,v,rfl⟩,h⟩
    exact ⟨a,h,v⟩
  | succ m ih =>
    have swap (i : I) : minus (both U P) i = both (minus U i) P := by
      funext j
      apply propext
      constructor
      · rintro ⟨⟨u,p⟩,k⟩;exact ⟨⟨u,k⟩,p⟩
      rintro ⟨⟨u,k⟩,p⟩;exact ⟨⟨u,p⟩,k⟩
    rw [win]
    constructor
    · rintro (⟨a,h,v⟩|⟨i,l,t⟩)
      · exact ⟨_,.inl ⟨a,v,rfl⟩,h⟩
      have sel (r) : ∃ N, possible D B i r →
          demand D X m (post D B i r) (minus U i) N ∧ sub N P := by
        by_cases e : possible D B i r
        · have c := t r e
          rw [swap] at c
          obtain ⟨N,q⟩ := (ih ..).mp c
          exact ⟨N,fun _ => q⟩
        exact ⟨U,fun v => False.elim (e v)⟩
      let f := fun r => Classical.choose (sel r)
      refine ⟨combine D B i f,.inr ⟨i,f,l.1,fun r a => (Classical.choose_spec (sel r) a).1,rfl⟩,?_⟩
      rintro j (rfl|⟨r,e,k⟩)
      · exact l.2
      exact (Classical.choose_spec (sel r) e).2 _ k
    rintro ⟨N,q,v⟩
    rw [demand] at q
    rcases q with ⟨a,h,rfl⟩|⟨i,f,e,r,rfl⟩
    · exact .inl ⟨a,v,h⟩
    right
    refine ⟨i,⟨e,v _ (.inl rfl)⟩,?_⟩
    intro a h
    rw [swap]
    exact (ih ..).mpr ⟨_,r a h,fun j z => v _ (.inr ⟨a,h,z⟩)⟩

def needAt (X : S → Prop) (x : S) (N : Pool I) :=
  demand D X (D.budget x) (root D x) (fun _ => True) N

theorem preDemand [Inhabited A] (P : Pool I) (X : S → Prop) (x : S) :
    pre D P X x ↔ ∃ N, needAt D X x N ∧ sub N P := by
  have a : both (fun _ => True) P=P := by funext i;simp [both]
  have h := matchNeed D P X (D.budget x) (root D x) (fun _ => True)
  rw [a] at h
  exact (semantics ..).trans h

def totalUse (X : S → Prop) (f : S → Pool I) : Pool I :=
  fun i => ∃ x, X x ∧ f x i

-- Any installation constraint, including shared capacity and incompatibilities.
theorem reverseDesign [Inhabited A] (s : S) (price : Pool I → Prop) :
    (∃ P q, price P ∧ works D P s q) ↔
    ∃ X f, X s ∧ (∀ x, X x → needAt D X x (f x)) ∧
      ∃ P, price P ∧ sub (totalUse X f) P := by
  classical
  constructor
  · rintro ⟨P,q,c,h⟩
    obtain ⟨X,i,k⟩ := (structureIff ..).mp ⟨q,h⟩
    have sel (x) : ∃ N, X x → needAt D X x N ∧ sub N P := by
      by_cases e : X x
      · obtain ⟨N,h'⟩ := (preDemand ..).mp (k x e)
        exact ⟨N,fun _ => h'⟩
      exact ⟨P,fun z => False.elim (e z)⟩
    refine ⟨X,fun x => Classical.choose (sel x),i,
      fun x e => (Classical.choose_spec (sel x) e).1,P,c,?_⟩
    rintro j ⟨x,e,r⟩
    exact (Classical.choose_spec (sel x) e).2 j r
  rintro ⟨X,f,i,g,P,c,h⟩
  have k : kernel D P s := by
    refine ⟨X,i,?_⟩
    intro x e
    exact (preDemand ..).mpr ⟨_,g x e,fun j v => h _ ⟨x,e,v⟩⟩
  obtain ⟨q,u⟩ := (structureIff ..).mpr k
  exact ⟨P,q,c,u⟩

theorem exactCost [Inhabited A] (s : S) (cost : Pool I → Nat)
    (mono : ∀ U V, sub U V → cost U ≤ cost V) (n : Nat) :
    (∃ P q, cost P ≤ n ∧ works D P s q) ↔
    ∃ X f, X s ∧ (∀ x, X x → needAt D X x (f x)) ∧ cost (totalUse X f) ≤ n := by
  rw [reverseDesign D s (fun P => cost P ≤ n)]
  constructor
  · rintro ⟨X,f,h,g,P,c,e⟩; exact ⟨X,f,h,g,Nat.le_trans (mono _ _ e) c⟩
  rintro ⟨X,f,h,g,c⟩
  exact ⟨X,f,h,g,_,c,fun _ e => e⟩
end Mutable
