import Observation

/- The same fixed failing identities work for all samples in the prefix.
We do not infer a history collision from unrelated per-time collisions. -/
namespace Window
def emptyPlant : Plant := ⟨fun _ => true,fun _ => false,fun _ => true⟩
def hidden (D : Nat) : Plant :=
  ⟨fun t => decide (t<D),fun t => decide (t<D),fun _ => true⟩

theorem hiddenLegal (D : Nat) : Envelope D (hidden D) := by
  constructor
  · intro t d; simp [hidden,show ¬t<D by omega]
  · intro t d; simp [hidden,show ¬t<D by omega]

theorem neverClear (D t : Nat) : ¬Terminal (hidden D) t := by
  intro h
  obtain ⟨a,b⟩ := h t (by omega)
  exact Bool.noConfusion (a.symm.trans b)

theorem emptyLegal (D : Nat) : Envelope D emptyPlant :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem alwaysClear : Terminal emptyPlant 0 := fun _ _ => ⟨rfl,rfl⟩

def heard (D : Nat) (L : Delays) : Feed :=
  fun t i => decide (t<D+L i)

theorem delayed (D t a : Nat) :
    sample (hidden D) t a = decide (t<D+a) := by
  unfold sample
  by_cases h : t<a
  · simp [h,hidden,show t<D+a by omega]
  · simp [h,hidden,show (t-a<D) ↔ t<D+a by omega]

def common (D f W : Nat) (L : Delays) : Feed := fun t i =>
  heard D L t i || first (timely D W L) f i

def good (D f W : Nat) (L : Delays) : World :=
  ⟨emptyPlant,fun _ => L,fun t i => if t≤W then common D f W L t i else true⟩

def bad (D f W : Nat) (L : Delays) : World :=
  ⟨hidden D,fun _ => L,fun t i => if t≤W then common D f W L t i else heard D L t i⟩

theorem goodActual (D f W : Nat) (L : Delays) (t i : Nat) :
    actual (good D f W L) t i=true := by simp [actual,good,sample,emptyPlant]

theorem badActual (D f W : Nat) (L : Delays) (t i : Nat) :
    actual (bad D f W L) t i=heard D L t i := delayed D t (L i)

theorem agree (n D f W : Nat) (L : Delays) :
    Same n W (good D f W L).feed (bad D f W L).feed := by
  intro t tw i _
  simp only [good,bad,if_pos tw]

theorem goodAllowed {n D f g W : Nat} {L : Delays} (small : K n D W L ≤ f+g) :
    Allowed n D f g L (good D f W L) := by
  refine ⟨emptyLegal D,fun _ _ _ => Nat.le_refl _,?_,?_⟩
  · intro t
    have h : count (positive (good D f W L) t) n = 0 := by
      apply countZero
      intro i _
      simp [positive,no,goodActual]
    omega
  intro t
  have h : count (negative (good D f W L) t) n ≤
      count (no (timely D W L) (first (timely D W L) f)) n := by
    apply subcount
    intro i _ e
    have a : (good D f W L).feed t i=false := by
      simpa [negative,no,goodActual] using e
    by_cases ht : t≤W
    · have b : (D+L i≤t) ∧ first (timely D W L) f i=false := by
        simpa [good,ht,common,heard] using a
      simp [no,b.2,timely,show D+L i≤W by omega]
    · simp [good,ht] at a
  rw [skipCount] at h
  unfold K at small
  omega

theorem badAllowed (n D f g W : Nat) (L : Delays) :
    Allowed n D f g L (bad D f W L) := by
  refine ⟨hiddenLegal D,fun _ _ _ => Nat.le_refl _,?_,?_⟩
  · intro t
    have h : count (positive (bad D f W L) t) n ≤
        count (yes (timely D W L) (first (timely D W L) f)) n := by
      apply subcount
      intro i _ e
      have a : (bad D f W L).feed t i=true ∧ heard D L t i=false := by
        simpa only [positive,no,badActual,Bool.and_eq_true,Bool.not_eq_true'] using e
      have d : D+L i≤t := by simpa [heard] using a.2
      by_cases ht : t≤W
      · have b : first (timely D W L) f i=true := by
          simpa only [bad,if_pos ht,common,a.2,Bool.false_or] using a.1
        exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (show D+L i≤W by omega),b⟩
      · have b : heard D L t i=true := by simpa only [bad,if_neg ht] using a.1
        exact absurd b (by simp [a.2])
    rw [takeCount] at h
    omega
  intro t
  have h : count (negative (bad D f W L) t) n = 0 := by
    apply countZero
    intro i _
    cases q : heard D L t i <;> by_cases ht : t≤W <;>
      simp only [negative,no,badActual] <;> simp [bad,ht,common,q]
  omega

theorem impossible {n D f g W : Nat} {L : Delays} (small : K n D W L ≤ f+g) :
    ¬ Solves n D f g L W := by
  rintro ⟨p,causal,safe,quick⟩
  obtain ⟨t,ht,a⟩ := quick _ (goodAllowed small) alwaysClear
  have b : p t (bad D f W L).feed=true := by
    rw [← causal t (good D f W L).feed (bad D f W L).feed
      (fun u hu => agree n D f W L u (by omega))]
    exact a
  exact neverClear D t (safe _ (badAllowed n D f g W L) t b)

theorem exactWindow (n D f g W : Nat) (L : Delays) :
    Solves n D f g L W ↔ f+g+1 ≤ K n D W L := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro u
    exact impossible (by omega : K n D W L ≤ f+g) h
  · exact sufficient

end Window
