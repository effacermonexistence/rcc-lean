import SegmentRule
namespace ScopeCut
open SegmentRule VersionRead

-- s is a schedule state, not a version name. Memory used to constrain
-- future versions must be included. All infinite walks are admitted.
structure Graph where
  count : Nat
  starts : Nat → Prop
  edge : Nat → Nat → Prop
  mode : Nat → Mode
  width : Nat

abbrev Walk := Nat → Nat
def valid (g : Graph) (p : Walk) :=
  g.starts (p 0) ∧ ∀ k, p k < g.count ∧ g.edge (p k) (p (k+1))
def test (g : Graph) (p q : Walk) (k : Nat) :=
  distinguishes (g.mode (p k)) (g.mode (q k)) g.width
def separatesBy (g : Graph) (n : Nat) :=
  ∀ p q, valid g p → valid g q → ∃ k, k<n ∧ test g p q k
def eventual (g : Graph) :=
  ∀ p q, valid g p → valid g q → ∃ k, test g p q k
def bound (g : Graph) := g.count*g.count+1

theorem repeatValue (n : Nat) (f : Nat → Nat) (inside : ∀ k, f k<n) :
    ∃ a b, a<b ∧ b≤n ∧ f a=f b := by
  apply Classical.byContradiction;intro no
  have fresh : ((List.range (n+1)).map f).Nodup := by
    unfold List.Nodup;rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (show (List.range (n+1)).Nodup from List.nodup_range)
    intro i j a b ne eq
    rw [List.mem_range] at a b
    cases Nat.lt_or_gt_of_ne ne with
    | inl l => exact no ⟨i,j,l,by omega,eq⟩
    | inr r => exact no ⟨j,i,r,by omega,eq.symm⟩
  have sub : (List.range (n+1)).map f ⊆ List.range n := by
    intro x h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (inside k)
  have k := Mobile.shorter fresh sub
  simp at k;omega

theorem repeatedPair (g : Graph) (p q : Walk) (u : valid g p) (v : valid g q) :
    ∃ a b, a<b ∧ b<bound g ∧ p a=p b ∧ q a=q b := by
  let f := fun k => p k*g.count+q k
  have step (i j : Nat) (h : p i<j) : f i < j*g.count := by
    have c := Nat.mul_le_mul_right g.count (show p i+1≤j from h)
    rw [Nat.succ_mul] at c
    unfold f
    have b := (v.2 i).1
    omega
  obtain ⟨a,b,l,z,e⟩ := repeatValue _ f (fun i => step i _ (u.2 i).1)
  have same : p a=p b := by
    have i : p a*g.count ≤ f a := Nat.le_add_right ..
    have j : p b*g.count ≤ f b := Nat.le_add_right ..
    cases Nat.lt_trichotomy (p a) (p b) with
    | inl x => have t := step a _ x;omega
    | inr x =>
      rcases x with y|y
      · exact y
      have t := step b _ y;omega
  unfold f at e
  rw [same] at e
  exact ⟨a,b,l,Nat.lt_succ_of_le z,same,Nat.add_left_cancel e⟩

-- A common index function replays a segment of the two walks together.
def wrap (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => let k := wrap a b n+1; if k=b then a else k

theorem before (a b : Nat) (lt : a<b) (n : Nat) : wrap a b n < b := by
  induction n with
  | zero => rw [wrap];omega
  | succ n ih => simp only [wrap];split <;> omega

theorem replay (g : Graph) (p : Walk) (h : valid g p) (a b : Nat) (eq : p a=p b) :
    valid g (fun k => p (wrap a b k)) := by
  refine ⟨h.1,?_⟩
  intro k
  have m := h.2 (wrap a b k)
  refine ⟨m.1,?_⟩
  simp only [wrap]
  split
  · next t =>
    have alt : p a = p (wrap a b k+1) := eq.trans (congrArg p t.symm)
    rw [alt];exact m.2
  exact m.2

theorem cutoff (g : Graph) : eventual g ↔ separatesBy g (bound g) := by
  constructor
  · intro h p q u v
    obtain ⟨a,b,l,z,e,d⟩ := repeatedPair g p q u v
    obtain ⟨k,t⟩ := h _ _ (replay g p u a b e) (replay g q v a b d)
    exact ⟨wrap a b k,Nat.lt_trans (before a b l k) z,t⟩
  intro h p q u v
  obtain ⟨k,_,t⟩ := h p q u v
  exact ⟨k,t⟩

def full (g : Graph) (p : Path Nat) := ∃ w, valid g w ∧ p=fun k => g.mode (w k)
def initial (g : Graph) (n : Nat) (p : Path (Fin n)) :=
  ∃ w, valid g w ∧ p=fun k => g.mode (w k.val)

theorem atN (g : Graph) (n : Nat) :
    works (fun _ => g.width) (initial g n) ↔ separatesBy g n := by
  rw [law]
  constructor
  · intro h p q u v
    obtain ⟨k,a⟩ := h _ _ ⟨p,u,rfl⟩ ⟨q,v,rfl⟩
    exact ⟨k.val,k.isLt,a⟩
  rintro h _ _ ⟨p,u,rfl⟩ ⟨q,v,rfl⟩
  obtain ⟨k,e,a⟩ := h p q u v
  exact ⟨⟨k,e⟩,a⟩

theorem exact (g : Graph) :
    works (fun _ => g.width) (full g) ↔
    works (fun _ => g.width) (initial g (bound g)) := by
  rw [atN,←cutoff,law]
  constructor
  · intro h p q u v
    exact h _ _ ⟨p,u,rfl⟩ ⟨q,v,rfl⟩
  rintro h _ _ ⟨p,u,rfl⟩ ⟨q,v,rfl⟩
  exact h p q u v
end ScopeCut
