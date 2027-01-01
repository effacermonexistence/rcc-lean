import VersionChain
namespace SegmentRule
open VersionRead VersionTwins Meter BlindFleet

-- Fixed target, public block boundaries and a fresh reported reference
-- in each block. A hidden path can change profile between blocks.
-- Given a path and target bit, all valid block combinations are possible.
abbrev Path (A : Type) := A → Mode
abbrev Log (A : Type) := A → Nat × Raw
variable {A : Type}
def consistent (lens : A → Nat) (p : Path A) (v : Bool) (z : Log A) :=
  ∀ k, (z k).2.length=lens k ∧ data (p k) v (z k).1 (z k).2
def works (lens : A → Nat) (allowedPaths : Path A → Prop) :=
  ∃ f : Log A → Bool, ∀ p, allowedPaths p → ∀ v z, consistent lens p v z → f z=(!v)
def distinguishes (i j : Mode) (n : Nat) := gap i j ∧ depth i j ≤ n

theorem conflict (lens : A → Nat) (p q : Path A) :
    (∃ z, consistent lens p true z ∧ consistent lens q false z) ↔
      ∀ k, ¬distinguishes (p k) (q k) (lens k) := by
  constructor
  · rintro ⟨z,a,b⟩ k ⟨g,h⟩
    have bad := (exactOverlap (p k) (q k) (lens k)).mp
      ⟨_,_,(a k).1,(a k).2,(b k).2⟩
    exact (Nat.not_lt_of_ge h) (bad.resolve_left (fun u => u g))
  intro h
  have get (k : A) : ∃ e : Nat × Raw, e.2.length=lens k ∧
      data (p k) true e.1 e.2 ∧ data (q k) false e.1 e.2 := by
    have u := h k
    have f : ¬gap (p k) (q k) ∨ lens k < depth (p k) (q k) := by
      by_cases j : gap (p k) (q k)
      · exact .inr (Nat.lt_of_not_ge (fun a => u ⟨j,a⟩))
      exact .inl j
    obtain ⟨r,s,l,a,b⟩ := (exactOverlap ..).mpr f
    exact ⟨(r,s),l,a,b⟩
  let z := fun k => Classical.choose (get k)
  have g (k : A) := Classical.choose_spec (get k)
  exact ⟨z,fun k => ⟨(g k).1,(g k).2.1⟩,fun k => ⟨(g k).1,(g k).2.2⟩⟩

-- This is a final-log existence theorem. For infinite A no finite
-- stopping time follows. Executable single-window policy is separate.
theorem law (lens : A → Nat) (allowedPaths : Path A → Prop) :
    works lens allowedPaths ↔ ∀ p q, allowedPaths p → allowedPaths q →
      ∃ k, distinguishes (p k) (q k) (lens k) := by
  classical
  constructor
  · rintro ⟨f,h⟩ p q u v
    apply Classical.byContradiction;intro bad
    obtain ⟨z,a,b⟩ := (conflict lens p q).mpr (fun k g => bad ⟨k,g⟩)
    exact Bool.false_ne_true ((h _ u _ _ a).symm.trans (h _ v _ _ b))
  intro sep
  let lost := fun z => ∃ q, allowedPaths q ∧ consistent lens q false z
  refine ⟨fun z => decide (lost z),?_⟩
  intro p u v z a
  cases v with
  | false => exact decide_eq_true ⟨p,u,a⟩
  | true =>
    apply decide_eq_false
    rintro ⟨q,g,b⟩
    obtain ⟨k,f⟩ := sep p q u g
    exact (conflict lens p q).mp ⟨z,a,b⟩ k f

-- With independent choices the quantifiers interchange. Correlated
-- choices need not permit this strengthening.
theorem free (lens : A → Nat) (pool : A → Mode → Prop) :
    works lens (fun p => ∀ k, pool k (p k)) ↔
      ∃ k, ∀ i j, pool k i → pool k j → distinguishes i j (lens k) := by
  rw [law]
  constructor
  · intro h
    apply Classical.byContradiction;intro bad
    have pick (k : A) : ∃ z : Mode × Mode, pool k z.1 ∧ pool k z.2 ∧
        ¬distinguishes z.1 z.2 (lens k) := by
      apply Classical.byContradiction;intro none
      apply bad
      refine ⟨k,?_⟩
      intro i j a b
      exact Classical.byContradiction (fun n => none ⟨(i,j),a,b,n⟩)
    let pair := fun k => Classical.choose (pick k)
    have g (k : A) := Classical.choose_spec (pick k)
    obtain ⟨k,y⟩ := h (fun k => (pair k).1) (fun k => (pair k).2)
      (fun k => (g k).1) (fun k => (g k).2.1)
    exact (g k).2.2 y
  rintro ⟨k,f⟩ p q a b
  exact ⟨k,f _ _ (a k) (b k)⟩

def alt (flip k : Bool) : Mode := if k=flip then narrow else broad
def correlated (p : Path Bool) := ∃ v, p=alt v
def eitherMode (_ : Bool) (i : Mode) := i=narrow ∨ i=broad

theorem linked : works (fun _ => 1) correlated := by
  rw [law]
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  refine ⟨y,?_⟩
  cases x <;> cases y <;> unfold distinguishes gap <;> decide

theorem projections (k : Bool) (i : Mode) :
    eitherMode k i ↔ ∃ p, correlated p ∧ p k=i := by
  constructor
  · rintro (rfl|rfl)
    · exact ⟨alt k,⟨k,rfl⟩,by simp [alt]⟩
    exact ⟨alt (!k),⟨!k,rfl⟩,by cases k <;> rfl⟩
  rintro ⟨_,⟨v,rfl⟩,rfl⟩
  unfold eitherMode alt
  split <;> simp

theorem unlinked :
    ¬works (fun _ => 1) (fun p => ∀ k, eitherMode k (p k)) := by
  rw [free]
  rintro ⟨k,t⟩
  have no : ¬gap narrow broad := by unfold gap;decide
  exact no (t _ _ (.inl rfl) (.inr rfl)).1

-- Resetting one false-negative allowance per block admits a permanent
-- zero transcript, even though two contiguous samples suffice.
def refresh : Mode := ⟨⟨0,0,1,0,0⟩,1,0,0,0⟩
theorem reset (A : Type) :
    UniformWindow.Works [refresh] 2 ∧
    ¬works (fun _ : A => 1) (fun p => ∀ k, p k=refresh) := by
  refine ⟨(UniformWindow.universal ..).mpr (by decide),?_⟩
  rw [free (fun _ : A => 1) (fun _ i => i=refresh)]
  rintro ⟨k,g⟩
  have bad : ¬depth refresh refresh≤1 := by decide
  exact bad (g refresh refresh rfl rfl).2
end SegmentRule
