import OneFault
namespace Blueprint
variable {I R A Z : Type}

-- Z is the public sufficient state, e.g. the list of still possible
-- worlds and mismatch counts. It is NOT the unknown true world.
structure Game (I R A Z : Type) where
  allowed : Z → I → R → Prop
  update : Z → I → R → Z
  goal : Z → A → Prop

inductive Tree (I R A : Type) where
  | leaf (a : A)
  | ask (i : I) (next : R → Tree I R A)

abbrev Pool (I : Type) := I → Prop
def minus (U : Pool I) (i : I) : Pool I := fun j => U j ∧ j≠i
def sub (S U : Pool I) := ∀ j, S j → U j

variable (G : Game I R A Z)
-- Run semantics refer to all reachable leaves of the same tree.
inductive Lands : Tree I R A → Z → Z → A → Prop where
  | stop (a : A) (z : Z) : Lands (.leaf a) z z a
  | step {i : I} {t : R → Tree I R A} {z w : Z} {a : A} (r : R)
      (ok : G.allowed z i r) (rest : Lands (t r) (G.update z i r) w a) :
      Lands (.ask i t) z w a

def fits : Tree I R A → Z → Nat → Pool I → Prop
  | .leaf _,_,_,_ => True
  | .ask _ _,_,0,_ => False
  | .ask i k,z,m+1,S => S i ∧
      ∀ r, G.allowed z i r → fits (k r) (G.update z i r) m (minus S i)

def realizes (z : Z) (m : Nat) (S : Pool I) :=
  ∃ T : Tree I R A, fits G T z m S ∧ ∀ w a, Lands G T z w a → G.goal w a

-- Forward modal decision recursion on an installed set.
def win : Nat → Z → Pool I → Prop
  | 0,z,_ => ∃ a, G.goal z a
  | m+1,z,S => (∃ a, G.goal z a) ∨
      ∃ i, S i ∧ ∀ r, G.allowed z i r → win m (G.update z i r) (minus S i)

theorem semantics [Inhabited A] (m : Nat) (z : Z) (S : Pool I) :
    realizes G z m S ↔ win G m z S := by
  classical
  induction m generalizing z S with
  | zero =>
    constructor
    · rintro ⟨_ | ⟨i,k⟩,v,w⟩
      · exact ⟨_,w _ _ (.stop ..)⟩
      exact False.elim v
    rintro ⟨a,p⟩
    exact ⟨.leaf a,trivial,fun _ _ u => by cases u;exact p⟩
  | succ m ih =>
    rw [win]
    constructor
    · rintro ⟨T,v,w⟩
      cases T with
      | leaf a => exact .inl ⟨a,w _ _ (.stop ..)⟩
      | ask i k =>
        rw [fits] at v
        exact .inr ⟨i,v.1,fun r a => (ih ..).mp ⟨k r,v.2 r a,
          fun _ _ u => w _ _ (.step r a u)⟩⟩
    rintro (⟨a,p⟩ | ⟨i,h,k⟩)
    · exact ⟨.leaf a,trivial,fun _ _ u => by cases u;exact p⟩
    have item (r : R) : ∃ T, G.allowed z i r →
        fits G T (G.update z i r) m (minus S i) ∧
        ∀ w a, Lands G T (G.update z i r) w a → G.goal w a := by
      by_cases q : G.allowed z i r
      · obtain ⟨T,a,b⟩ := (ih ..).mpr (k r q)
        exact ⟨T,fun _ => ⟨a,b⟩⟩
      exact ⟨.leaf default,fun r => False.elim (q r)⟩
    refine ⟨.ask i (fun r => Classical.choose (item r)),?_,?_⟩
    · rw [fits]
      exact ⟨h,fun r e => (Classical.choose_spec (item r) e).1⟩
    intro w a u
    cases u with
    | step r ok rest => exact (Classical.choose_spec (item r) ok).2 w a rest

-- Installation is paid ONCE across all branches, before any observation.
def unionAt (z : Z) (i : I) (D : R → Pool I) : Pool I :=
  fun j => j=i ∨ ∃ r, G.allowed z i r ∧ D r j

-- Inverse recursion: return demands (no installed set is an input).
-- U is the menu of physically available, unused candidates.
def req : Nat → Z → Pool I → Pool I → Prop
  | 0,z,_,P => (∃ a, G.goal z a) ∧ P=(fun _ => False)
  | m+1,z,U,P => ((∃ a, G.goal z a) ∧ P=(fun _ => False)) ∨
    ∃ i D, U i ∧ (∀ r, G.allowed z i r → req m (G.update z i r) (minus U i) (D r)) ∧
      P=unionAt G z i D

theorem exactDemand (m : Nat) (z : Z) (S U : Pool I) (h : sub S U) :
    win G m z S ↔ ∃ P, req G m z U P ∧ sub P S := by
  classical
  induction m generalizing z S U with
  | zero =>
    constructor
    · exact fun a => ⟨_,⟨a,rfl⟩,fun _ e => False.elim e⟩
    rintro ⟨P,⟨a,rfl⟩,_⟩;exact a
  | succ m ih =>
    rw [win]
    have dec (i : I) : sub (minus S i) (minus U i) := fun j e => ⟨h j e.1,e.2⟩
    constructor
    · rintro (stop | ⟨i,v,k⟩)
      · exact ⟨_,Or.inl ⟨stop,rfl⟩,fun _ e => False.elim e⟩
      have ds (r : R) : ∃ D, G.allowed z i r →
          req G m (G.update z i r) (minus U i) D ∧ sub D (minus S i) := by
        by_cases q : G.allowed z i r
        · obtain ⟨D,a,b⟩ := (ih _ _ _ (dec i)).mp (k r q)
          exact ⟨D,fun _ => ⟨a,b⟩⟩
        exact ⟨fun _ => False,fun e => False.elim (q e)⟩
      let D := fun r => Classical.choose (ds r)
      refine ⟨unionAt G z i D,Or.inr ⟨i,D,h i v,fun r a => (Classical.choose_spec (ds r) a).1,rfl⟩,?_⟩
      rintro j (rfl|⟨r,a,b⟩)
      · exact v
      exact ((Classical.choose_spec (ds r) a).2 j b).1
    rintro ⟨P,p,k⟩
    rw [req] at p
    rcases p with ⟨stop,_⟩|⟨i,D,v,a,rfl⟩
    · exact .inl stop
    refine .inr ⟨i,k _ (.inl rfl),?_⟩
    intro r good
    apply (ih _ _ _ (dec i)).mpr
    refine ⟨D r,a r good,?_⟩
    intro j b
    refine ⟨k j (.inr ⟨r,good,b⟩),?_⟩
    have contained : ∀ n z U P, req G n z U P → sub P U := by
      intro n
      induction n with
      | zero =>
        rintro z U P ⟨_,rfl⟩; exact fun _ e => False.elim e
      | succ n hn =>
        intro z U P e
        rw [req] at e
        rcases e with ⟨_,rfl⟩|⟨i,D,u,v,rfl⟩
        · exact fun _ q => False.elim q
        rintro j (rfl|⟨r,a,b⟩)
        · exact u
        exact (hn _ _ _ (v r a) j b).1
    exact (contained _ _ _ _ (a r good) j b).2

theorem inverse [Inhabited A] (m : Nat) (z : Z) (U : Pool I) (permitted : Pool I → Prop) :
    (∃ S, sub S U ∧ permitted S ∧ realizes G z m S) ↔
      ∃ P, req G m z U P ∧ ∃ S, sub P S ∧ sub S U ∧ permitted S := by
  constructor
  · rintro ⟨S,h,g,q⟩
    obtain ⟨P,a,b⟩ := (exactDemand G m z S U h).mp ((semantics ..).mp q)
    exact ⟨P,a,S,b,h,g⟩
  rintro ⟨P,a,S,b,h,g⟩
  exact ⟨S,h,g,(semantics ..).mpr ((exactDemand G m z S U h).mpr ⟨P,a,b⟩)⟩
end Blueprint
