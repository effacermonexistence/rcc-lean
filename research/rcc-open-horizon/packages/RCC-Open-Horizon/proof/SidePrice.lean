import Tagged
namespace SidePrice
open FaultCuts Channels Turnover Mobile Tagged

-- A tag is about the loss history alone, not the answer, and has
-- to be available for every admissible history. All n singleton
-- locations occur. Extra off-roster identities may also occur.
def edge (a b : Nat) : Config := ⟨List.range (a+b+2),a,b,Carousel.risk 1⟩
def alphabet (c : Config) (m : Nat) (tag : Side Nat) :=
  distinct c tag ∧ ∀ h, admissible c.risk h → ∃ z, z<m ∧ tag h z

theorem pairConflict (a b i j : Nat) (x : i<a+b+2) (y : j<a+b+2) (ne : i≠j) :
    size (surviving (edge a b).base [[[i]]] [[[j]]]) ≤ a+b := by
  let l := List.range (a+b+2)
  have m : i∈l := List.mem_range.mpr x
  have u : j∈l.erase i := (List.mem_erase_of_ne (Ne.symm ne)).mpr (List.mem_range.mpr y)
  have k : surviving (edge a b).base [[[i]]] [[[j]]] ⊆ (l.erase i).erase j := by
    intro r z
    obtain ⟨v,p,q⟩ := (stays ..).mp z
    have no : r≠i := by simpa [allNames] using p
    have never : r≠j := by simpa [allNames] using q
    exact (List.mem_erase_of_ne never).mpr ((List.mem_erase_of_ne no).mpr v)
  have t := sizeBound _ _ k
  rw [List.length_erase_of_mem u,List.length_erase_of_mem m] at t
  unfold l at t;rw [List.length_range] at t;omega

theorem lower (a b m : Nat) (tag : Side Nat) (ok : alphabet (edge a b) m tag) :
    a+b+2 ≤ m := by
  have legit (i : Nat) : admissible (edge a b).risk [[[i]]] :=
    Carousel.pattern [i] 1 (Nat.le_refl _)
  have choice (i : Nat) := ok.2 _ (legit i)
  let f := fun i => Classical.choose (choice i)
  have sound (i : Nat) : f i<m ∧ tag [[[i]]] (f i) := Classical.choose_spec (choice i)
  let l := List.range (a+b+2)
  have no : (l.map f).Nodup := by
    unfold List.Nodup;rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (show l.Nodup from List.nodup_range)
    intro i j x y ne eq
    have weird : tag [[[j]]] (f i) := by rw [eq];exact (sound j).2
    have hit := ok.1 _ _ _ (legit i) (legit j) (sound i).2 weird
    exact Nat.not_le_of_gt hit (pairConflict a b i j (List.mem_range.mp x) (List.mem_range.mp y) ne)
  have subset : l.map f ⊆ List.range m := by
    intro u e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact List.mem_range.mpr (sound i).1
  have cap := shorter no subset
  simpa [l] using cap

-- A truthful one-location warning may be conservative when the
-- actual lost set is empty. No additional "empty" symbol is needed.
def warn (n : Nat) : Side Nat := fun h d =>
  d<n ∧ ∀ i, i<n → i∈allNames h → i=d

theorem available (a b : Nat) (h : View) (ok : admissible (edge a b).risk h) :
    ∃ d, d<a+b+2 ∧ warn (a+b+2) h d := by
  have hi : size (allNames h)≤1 := by
    have k := limit _ _ ok
    change size (allNames h) ≤ loss (Carousel.risk 1) at k
    rw [Carousel.price] at k;exact k
  by_cases any : ∃ i, i<a+b+2 ∧ i∈allNames h
  · obtain ⟨i,t,z⟩ := any
    refine ⟨i,t,t,?_⟩
    intro j _ p
    apply Classical.byContradiction;intro neq
    have incl : [j,i] ⊆ ids (allNames h) := by
      intro k y
      rcases List.mem_cons.mp y with rfl|y
      · exact (member ..).mpr p
      have q : k=i := by simpa using y
      subst k;exact (member ..).mpr z
    have impossible := shorter (by simp [neq]) incl
    change 2≤size (allNames h) at impossible
    omega
  exact ⟨0,by omega,by omega,fun i l v => (any ⟨i,l,v⟩).elim⟩

theorem separates (a b : Nat) :
    distinct (edge a b) (warn (a+b+2)) := by
  intro h g d _ _ s t
  let l := List.range (a+b+2)
  have mem : d∈l := List.mem_range.mpr s.1
  have inc : l.erase d ⊆ ids (surviving (edge a b).base h g) := by
    intro i m
    obtain ⟨ne,y⟩ := (List.Nodup.mem_erase_iff (show l.Nodup from List.nodup_range)).mp m
    have low := List.mem_range.mp y
    exact (member ..).mpr ((stays ..).mpr ⟨y,fun q => ne (s.2 i low q),fun q => ne (t.2 i low q)⟩)
  have k := shorter (List.Nodup.erase d List.nodup_range) inc
  rw [List.length_erase_of_mem mem] at k
  change (List.range (a+b+2)).length-1≤size (surviving (edge a b).base h g) at k
  rw [List.length_range] at k
  change a+b<_
  omega

theorem minimum (a b m : Nat) :
    (∃ tag, alphabet (edge a b) m tag) ↔ a+b+2 ≤ m := by
  constructor
  · rintro ⟨tag,k⟩;exact lower _ _ _ tag k
  intro cap
  refine ⟨warn _,separates a b,?_⟩
  intro h w
  obtain ⟨d,l,f⟩ := available a b h w
  exact ⟨d,Nat.lt_of_lt_of_le l cap,f⟩

theorem four : (∃ tag, alphabet (edge 1 1) 4 tag) ∧ ¬ ∃ tag, alphabet (edge 1 1) 3 tag :=
  ⟨(minimum ..).mpr (by decide),fun h => Nat.not_le_of_gt (by decide : 3<1+1+2) ((minimum ..).mp h)⟩
end SidePrice
