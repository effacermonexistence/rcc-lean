import Collision
namespace Window

-- Names are zero based, so the (f+g+1)-st delay is L (f+g).
def Sorted (n : Nat) (L : Delays) : Prop :=
  ∀ i j, i≤j → j<n → L i ≤ L j

theorem orderStat {n : Nat} {L : Delays} (sorted : Sorted n L) (D W k : Nat) :
    k+1≤K n D W L ↔ k<n ∧ D+L k≤W := by
  unfold K
  constructor
  · intro h
    have b := bounded (timely D W L) n
    refine ⟨by omega,?_⟩
    apply Classical.byContradiction
    intro late
    have ub : count (timely D W L) n ≤ count (fun i => decide (i<k)) n := by
      apply subcount
      intro i hi e
      have p : D+L i ≤ W := of_decide_eq_true e
      apply decide_eq_true
      apply Nat.lt_of_not_ge
      intro ki
      have := sorted k i ki hi
      omega
    rw [cutSize] at ub
    omega
  · rintro ⟨kn,ok⟩
    have lb : count (fun i => decide (i<k+1)) n ≤ count (timely D W L) n := by
      apply subcount
      intro i _ e
      have z : i<k+1 := of_decide_eq_true e
      have := sorted i k (by omega) kn
      exact decide_eq_true (show D+L i≤W by omega)
    rw [cutSize] at lb
    omega

theorem deadline {n : Nat} {L : Delays} (sorted : Sorted n L) (D f g W : Nat) :
    Solves n D f g L W ↔ f+g+1≤n ∧ D+L (f+g)≤W := by
  rw [exactWindow,orderStat sorted]
  omega

theorem leastDeadline {n D f g : Nat} {L : Delays}
    (sorted : Sorted n L) (enough : f+g+1≤n) :
    Solves n D f g L (D+L (f+g)) ∧
    ∀ W, Solves n D f g L W → D+L (f+g) ≤ W :=
  ⟨(deadline sorted D f g _).mpr ⟨enough,Nat.le_refl _⟩,
   fun W ok => ((deadline sorted D f g W).mp ok).2⟩

theorem tooFew {n f g : Nat} (D : Nat) (L : Delays) (h : n≤f+g) :
    ¬∃ W, Solves n D f g L W := by
  rintro ⟨W,r⟩
  have b := bounded (timely D W L) n
  exact impossible (Nat.le_trans b h) r

def mixed : Delays := fun i => if i<2 then 0 else 1

theorem three : Solves 3 4 1 1 mixed 5 ∧ ¬Solves 3 4 1 1 mixed 4 := by
  rw [exactWindow,exactWindow]
  decide

theorem pair : ¬∃ W, Solves 2 4 1 1 (fun _ => 0) W :=
  tooFew _ _ (by decide)

-- Even the requirement of *eventual*, not deadline-bounded, acknowledgement
-- of the all-quiet transcript is incompatible with soundness for all D.
def genuine (x : Plant) : World := ⟨x,fun _ _ => 0,fun t _ => x.quiet t⟩

theorem genuineAllowed {x : Plant} {D : Nat} (h : Envelope D x)
    (n f g : Nat) (L : Delays) : Allowed n D f g L (genuine x) := by
  refine ⟨h,fun _ _ _ => Nat.zero_le _,?_,?_⟩
  · intro t
    have a : count (positive (genuine x) t) n = 0 := by
      apply countZero; intro i _
      cases k : x.quiet t <;> simp [positive,no,actual,sample,genuine,k]
    omega
  intro t
  have a : count (negative (genuine x) t) n = 0 := by
    apply countZero; intro i _
    cases k : x.quiet t <;> simp [negative,no,actual,sample,genuine,k]
  omega

theorem unboundedDelay {n f g : Nat} {L : Delays} {p : Policy}
    (cp : Causal n p) (safe : ∀ D, 1≤D → Sound n D f g L p) :
    ¬∃ t, p t (genuine emptyPlant).feed=true := by
  rintro ⟨t,h⟩
  have e : Same n t (genuine emptyPlant).feed (genuine (hidden (t+1))).feed := by
    intro u hu i _
    simp [genuine,emptyPlant,hidden,show u<t+1 by omega]
  have z := (cp t _ _ e).symm.trans h
  exact neverClear (t+1) t (safe (t+1) (by omega) _
    (genuineAllowed (hiddenLegal _) n f g L) t z)
end Window
