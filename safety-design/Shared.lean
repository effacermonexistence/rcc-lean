import Bridge
namespace Interlock
variable {n k b : Nat}
-- Each route may require many components, possibly shared.
-- A route succeeds iff none of its required components are impaired.
def clear (dep : Nat → Nat → Prop) (a : Nat) (F : List Nat) :=
  ∀ x, dep a x → x ∉ F
def robust (dep : Nat → Nat → Prop) (c : Controller n k b) (D f w : Nat) :=
  ∀ F, admissible f w F →
    ∃ i, i < D ∧ ∃ j, j < b ∧ clear dep (c.emit (c.atTick i) j) (F i)
def cover (dep : Nat → Nat → Prop) (c : Controller n k b)
    (l u : Nat) (F : List Nat) :=
  ∀ i, l ≤ i → i < u → ∀ j, j < b → ¬clear dep (c.emit (c.atTick i) j) F

-- Either a common failure set cannot cover the early block, or some
-- later single batch cannot be covered even by an adaptive choice.
theorem coverLaw (dep : Nat → Nat → Prop) (c : Controller n k b) (D f w : Nat) :
    robust dep c D f w ↔
      (¬∃ F, F.length ≤ f ∧ cover dep c 0 (min D w) F) ∨
      ∃ i, w ≤ i ∧ i < D ∧ ¬∃ F, F.length ≤ f ∧ cover dep c i (i+1) F := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have e : ∃ F : List Nat, F.length ≤ f ∧ cover dep c 0 (min D w) F :=
      Classical.byContradiction fun z => no (Or.inl z)
    obtain ⟨F,a,z⟩ := e
    have late : ∀ i, ∃ G : List Nat, G.length ≤ f ∧
        (w ≤ i → i < D → cover dep c i (i+1) G) := by
      intro i
      by_cases m : w ≤ i ∧ i < D
      · have r : ∃ G : List Nat, G.length ≤ f ∧ cover dep c i (i+1) G :=
          Classical.byContradiction fun v => no (Or.inr ⟨i,m.1,m.2,v⟩)
        obtain ⟨G,g,u⟩ := r
        exact ⟨G,g,fun _ _ => u⟩
      · exact ⟨F,a,fun u v => (m ⟨u,v⟩).elim⟩
    let masks := fun i => if i < w then F else Classical.choose (late i)
    have ok : admissible f w masks := by
      constructor
      · intro i
        unfold masks
        split
        · exact a
        · exact (Classical.choose_spec (late i)).1
      · intro i l
        simp [masks,l,show 0 < w by omega]
    obtain ⟨i,l,j,t,r⟩ := h masks ok
    unfold masks at r
    split at r
    · rename_i m
      exact z i (Nat.zero_le _) (Nat.lt_min.mpr ⟨l,m⟩) j t r
    · rename_i m
      exact (Classical.choose_spec (late i)).2 (by omega) l i (Nat.le_refl _) (Nat.lt_succ_self _) j t r
  · intro h F a
    apply Classical.byContradiction
    intro no
    rcases h with e|⟨i,m,l,u⟩
    · apply e
      refine ⟨F 0,a.1 0,?_⟩
      intro i _ r j t v
      have p := Nat.lt_min.mp r
      exact no ⟨i,p.1,j,t,by rw [a.2 _ p.2];exact v⟩
    · apply u
      refine ⟨F i,a.1 i,?_⟩
      intro y hy ly j t v
      have : y = i := by omega
      subst y
      exact no ⟨i,l,j,t,v⟩

theorem commonPoint (dep : Nat → Nat → Prop) (c : Controller n k b) (D f w x : Nat)
    (a : 1 ≤ f) (h : ∀ r, r < n → dep r x) : ¬robust dep c D f w := by
  intro z
  obtain ⟨i,_,j,t,r⟩ := z (fun _ => [x]) ⟨fun _ => a,fun _ _ => rfl⟩
  exact r x (h _ (c.valid _ _ (c.inside i) t)) (by simp)

theorem independent (c : Controller n k b) (D f w : Nat) :
    robust (fun r x => r = x) c D f w ↔ stable c D f w := by
  simp only [robust,clear,admissible,stable,hits,forall_eq', and_imp]
end Interlock
