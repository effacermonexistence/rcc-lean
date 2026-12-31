import Count
/- Observer uses only the histories of n named channels. True = quiet.
A sensor's delay can change at each tick. Neither delay nor fault identity is
a side channel. Negative-time data have separate shared prehistory semantics. -/
namespace Window

abbrev Delays := Nat → Nat
abbrev Feed := Nat → Bits
abbrev Policy := Nat → Feed → Bool

structure Plant where
  quiet : Bits
  latent : Bits
  prior : Bits

def Terminal (x : Plant) (t : Nat) : Prop :=
  ∀ u, t≤u → x.quiet u=true ∧ x.latent u=false

structure Envelope (D : Nat) (x : Plant) : Prop where
  clears : ∀ t, D≤t → x.latent t=false
  persists : ∀ t, D≤t → x.quiet t=true → x.quiet (t+1)=true

theorem closes {D : Nat} {x : Plant} (h : Envelope D x)
    {t : Nat} (d : D≤t) (q : x.quiet t=true) : Terminal x t := by
  intro u e
  refine ⟨?_, h.clears u (by omega)⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  clear e
  induction k with
  | zero => exact q
  | succ k ih => exact h.persists (t+k) (by omega) ih

theorem later {x : Plant} {t u : Nat} (c : Terminal x t) (h : t≤u) :
    Terminal x u := fun s k => c s (Nat.le_trans h k)

def sample (x : Plant) (t a : Nat) : Bool :=
  if t<a then x.prior (a-t) else x.quiet (t-a)

structure World where
  plant : Plant
  age : Nat → Delays
  feed : Feed

def actual (w : World) (t : Nat) : Bits := fun i => sample w.plant t (w.age t i)
def positive (w : World) (t : Nat) : Bits := no (w.feed t) (actual w t)
def negative (w : World) (t : Nat) : Bits := no (actual w t) (w.feed t)

structure Allowed (n D f g : Nat) (L : Delays) (w : World) : Prop where
  env : Envelope D w.plant
  clock : ∀ t i, i<n → w.age t i ≤ L i
  pos : ∀ t, count (positive w t) n ≤ f
  neg : ∀ t, count (negative w t) n ≤ g

def Same (n t : Nat) (a b : Feed) : Prop :=
  ∀ u, u≤t → ∀ i, i<n → a u i=b u i

def Causal (n : Nat) (p : Policy) : Prop :=
  ∀ t a b, Same n t a b → p t a=p t b

def Sound (n D f g : Nat) (L : Delays) (p : Policy) : Prop :=
  ∀ w, Allowed n D f g L w → ∀ t, p t w.feed=true → Terminal w.plant t

def Responsive (n D f g : Nat) (L : Delays) (W : Nat) (p : Policy) : Prop :=
  ∀ w, Allowed n D f g L w → Terminal w.plant 0 → ∃ t, t≤W ∧ p t w.feed=true

def Solves (n D f g : Nat) (L : Delays) (W : Nat) : Prop :=
  ∃ p, Causal n p ∧ Sound n D f g L p ∧ Responsive n D f g L W p

def timely (D W : Nat) (L : Delays) : Bits := fun i => decide (D + L i ≤ W)
def K (n D W : Nat) (L : Delays) := count (timely D W L) n
def rule (n D f : Nat) (L : Delays) (W : Nat) : Policy :=
  fun t z => decide (W≤t ∧ f<count (yes (timely D W L) (z t)) n)

theorem ruleCausal (n D f : Nat) (L : Delays) (W : Nat) :
    Causal n (rule n D f L W) := by
  intro t a b e
  have r : count (yes (timely D W L) (a t)) n =
      count (yes (timely D W L) (b t)) n := by
    apply countEq
    intro i hi
    simp only [yes, e t (Nat.le_refl t) i hi]
  simp only [rule,r]

theorem ruleSound (n D f g : Nat) (L : Delays) (W : Nat) :
    Sound n D f g L (rule n D f L W) := by
  intro w h t a
  obtain ⟨wt,many⟩ := of_decide_eq_true a
  apply Classical.byContradiction
  intro non
  apply Nat.not_lt_of_ge (Nat.le_trans _ (h.pos t)) many
  apply subcount
  intro i hi y
  obtain ⟨time,q⟩ := Bool.and_eq_true _ _ |>.mp y
  have d : D+L i ≤ W := of_decide_eq_true time
  have z := h.clock t i hi
  have busy : actual w t i=false := by
    apply Bool.eq_false_iff.mpr
    intro od
    have oq : w.plant.quiet (t-w.age t i)=true := by
      simpa only [actual,sample,if_neg (show ¬t<w.age t i by omega)] using od
    exact non (later (closes h.env (by omega : D≤t-w.age t i) oq) (by omega))
  simp [positive,no,q,busy]

theorem ruleProgress {n D f g W : Nat} {L : Delays} {w : World}
    (cap : f+g+1≤K n D W L) (h : Allowed n D f g L w)
    {u t : Nat} (empty : Terminal w.plant u) (time : u+W≤t) :
    rule n D f L W t w.feed=true := by
  have r : count (no (timely D W L) (w.feed t)) n ≤ g := by
    refine Nat.le_trans (subcount ?_) (h.neg t)
    intro i hi hy
    obtain ⟨ht,hb⟩ := Bool.and_eq_true _ _ |>.mp hy
    have d : D+L i ≤ W := of_decide_eq_true ht
    have z := h.clock t i hi
    have q := (empty (t-w.age t i) (by omega)).1
    have ok : actual w t i=true := by
      simp only [actual,sample,if_neg (show ¬t<w.age t i by omega),q]
    exact Bool.and_eq_true _ _ |>.mpr ⟨ok,hb⟩
  have c := census (timely D W L) (w.feed t) n
  unfold K at cap
  unfold rule
  apply decide_eq_true
  omega

theorem sufficient {n D f g W : Nat} {L : Delays}
    (cap : f+g+1≤K n D W L) : Solves n D f g L W := by
  refine ⟨rule n D f L W,ruleCausal n D f L W,ruleSound n D f g L W,?_⟩
  intro w h c
  exact ⟨W,Nat.le_refl W,ruleProgress cap h c (by omega)⟩
end Window
