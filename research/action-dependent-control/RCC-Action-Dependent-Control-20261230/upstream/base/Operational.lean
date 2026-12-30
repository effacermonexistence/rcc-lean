import Drain
namespace Drain.Machine
variable {S A O : Type} (M : Machine S A O)

-- A behavioral contract, not a winning predicate on a projected status flag.
def behavior (p : Controller O A) (u : Node S) :=
  ∀ h t n j,M.Prefix p u.s h t n j →
    n≤u.ticks ∧ j≤u.harm ∧
    (M.quiet t → M.locked t) ∧
    (¬M.quiet t → (∃ z t' d c,M.out t (p h) z t' d c) ∧
      ∀ z t' d c,M.out t (p h) z t' d c → M.authorized t (p h) z t' ∧ 0<d)

theorem sound {p : Controller O A} {s k a b}
    (u : M.run p ⟨s,a,b⟩ k) : M.behavior p ⟨s,a,b⟩ := by
  intro h t n j r
  dsimp only at r
  induction r generalizing a b k with
  | nil =>
    refine ⟨Nat.zero_le _,Nat.zero_le _,?_,?_⟩
    · intro q;cases k <;> rw [run] at u
      · exact u.2
      exact u.1.1 q
    intro v;cases k <;> rw [run] at u
    · exact False.elim (v u.1)
    exact ⟨(u.1.2 v).1,fun z t d c e => ⟨((u.1.2 v).2 _ _ _ _ e).1,
      ((u.1.2 v).2 z t d c e).2.1⟩⟩
  | @more s p z t d c h w n j live step rest ih =>
    cases k with
    | zero => rw [run] at u;exact False.elim (live u.1)
    | succ k =>
      rw [run] at u
      obtain ⟨_,_,tim,cost⟩ := (u.1.2 live).2 z t d c step
      obtain ⟨x,y,v⟩ := ih (u.2 z ⟨t,a-d,b-c⟩ ⟨live,d,c,step,rfl,rfl⟩)
      dsimp only at tim cost x y
      exact ⟨show d+n≤a by omega,show c+j≤b by omega,v⟩

theorem complete (k : Nat) {p : Controller O A} {s a b}
    (le : a≤k) (ok : M.behavior p ⟨s,a,b⟩) : M.run p ⟨s,a,b⟩ k := by
  induction k generalizing s a b p with
  | zero =>
    have v := ok _ _ _ _ .nil
    have q : M.quiet s := by
      apply Classical.byContradiction;intro l
      obtain ⟨z,t,d,c,e⟩ := (v.2.2.2 l).1
      have pos := ((v.2.2.2 l).2 z t d c e).2
      have w := (ok _ _ _ _ (.more l e .nil)).1
      dsimp only at w;omega
    exact ⟨q,v.2.2.1 q⟩
  | succ k ih =>
    rw [run]
    have v := ok _ _ _ _ .nil
    constructor
    · refine ⟨v.2.2.1,?_⟩
      intro l
      refine ⟨(v.2.2.2 l).1,?_⟩
      intro z t d c e
      obtain ⟨u,w⟩ := (v.2.2.2 l).2 _ _ _ _ e
      obtain ⟨t₀,h₀,_⟩ := ok _ _ _ _ (.more l e .nil)
      exact ⟨u,w,t₀,h₀⟩
    rintro z ⟨t,x,y⟩ ⟨l,d,c,e,tx,ty⟩
    have w := ((v.2.2.2 l).2 z t d c e).2
    dsimp only at tx ty
    apply ih (by omega)
    intro h t' n j r
    obtain ⟨m,q,u⟩ := ok _ _ _ _ (.more l e r)
    dsimp only at m q
    exact ⟨show n≤x by omega,show j≤y by omega,u⟩

theorem operational [Nonempty A] (B : Belief S) (D)
    (b : ∀ u,B u → u.ticks≤D) :
    (∃ p,∀ u,B u → M.behavior p u) ↔ M.game B D := by
  rw [←M.exact]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,fun u z => M.complete D (b u z) (h u z)⟩
  rintro ⟨p,h⟩
  exact ⟨p,fun u z => M.sound (h u z)⟩

theorem noInfinite {p : Controller O A} {u} (h : M.behavior p u) :
    ¬∀ k,∃ l t n j,M.Prefix p u.s l t n j ∧ k≤l.length := by
  intro a
  obtain ⟨l,t,n,j,r,b⟩ := a (u.ticks+1)
  have w := (M.account (M.complete u.ticks (Nat.le_refl _) h) r).1
  omega

theorem finishes {p : Controller O A} {s a b}
    (h : M.behavior p ⟨s,a,b⟩) :
    ∃ l t n j,M.Prefix p s l t n j ∧ n≤a ∧ j≤b ∧ M.quiet t ∧ M.locked t := by
  have w := M.complete a (Nat.le_refl _) h
  have someP : ∃ l t n j,M.Prefix p s l t n j ∧ l.length=0 :=
    ⟨_,_,_,_,.nil,rfl⟩
  obtain ⟨_,⟨l,t,n,j,r,eq⟩,big⟩ := Human.largest
    (fun k => ∃ l t n j,M.Prefix p s l t n j ∧ l.length=k) someP a
    (by rintro _ ⟨_,_,_,_,u,rfl⟩;exact (M.account w u).1)
  have ext {p : Controller O A} {s l t n j} (x : M.Prefix p s l t n j) (z : ¬M.quiet t)
      {o s' d c} (m : M.out t (p l) o s' d c) :
      M.Prefix p s (l++[o]) s' (n+d) (j+c) := by
    induction x with
    | nil => simpa using (Prefix.more z m (.nil (M:=M)))
    | more l a _ ih =>
      rw [Nat.add_assoc,Nat.add_assoc];exact .more l a (ih z m)
  obtain ⟨u,v,f,g⟩ := h _ _ _ _ r
  have y : M.quiet t := by
    apply Classical.byContradiction
    intro z
    obtain ⟨o,_,_,_,m⟩ := (g z).1
    have n := big _ ⟨_,_,_,_,ext r z m,rfl⟩
    simp only [List.length_append,List.length_cons,List.length_nil] at n;omega
  exact ⟨_,_,_,_,r,u,v,y,f y⟩
end Drain.Machine
