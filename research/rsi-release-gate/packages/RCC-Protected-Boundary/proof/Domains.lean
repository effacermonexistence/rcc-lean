import Interlock

/- Correlated failures: specify allowed false-quiet and false-busy supports.
Supports can be overlapping, unequal, and can change every sample. No
independence assumption. Worst-case masks may persist for the whole history. -/
namespace Domains
open Window
abbrev Family := Bits → Prop

structure CaseOK (n D : Nat) (L : Delays) (F B : Family) (w : World) : Prop where
  env : Envelope D w.plant
  clock : ∀ t i, i<n → w.age t i ≤ L i
  pos : ∀ t, ∃ f, F f ∧ ∀ i, i<n → positive w t i=true → f i=true
  neg : ∀ t, ∃ b, B b ∧ ∀ i, i<n → negative w t i=true → b i=true

def Can (n D W : Nat) (L : Delays) (F B : Family) :=
  ∃ p, Causal n p ∧ ∀ w, CaseOK n D L F B w → Separation.Meets p W w

def Gap (n D W : Nat) (L : Delays) (F B : Family) : Prop :=
  ∀ f b, F f → B b → ∃ i, i<n ∧ D+L i≤W ∧ f i=false ∧ b i=false

-- Acknowledge only if no admissible false-quiet mask can explain every
-- timely quiet report. For arbitrary families this predicate is semantic.
def Pass (n D W : Nat) (L : Delays) (F : Family) (z : Bits) :=
  ∀ f, F f → ∃ i, i<n ∧ D+L i≤W ∧ f i=false ∧ z i=true

noncomputable def policy (n D W : Nat) (L : Delays) (F : Family) : Policy := by
  classical
  exact fun t z => decide (W≤t ∧ Pass n D W L F (z t))

theorem character (n D W : Nat) (L : Delays) (F : Family) (z : Feed) (t : Nat) :
    policy n D W L F t z=true ↔ W≤t ∧ Pass n D W L F (z t) := by
  classical
  simp [policy]

theorem causal (n D W : Nat) (L : Delays) (F : Family) :
    Causal n (policy n D W L F) := by
  intro t x y h
  apply Bool.eq_iff_iff.mpr
  rw [character,character]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro a f b
    obtain ⟨i,s,d,r,v⟩ := a f b
    exact ⟨i,s,d,r,(h _ (by omega) i s).symm.trans v⟩
  · intro a f b
    obtain ⟨i,s,d,r,v⟩ := a f b
    exact ⟨i,s,d,r,(h _ (by omega) i s).trans v⟩

theorem sound {n D W : Nat} {L : Delays} {F B : Family} {w : World}
    (h : CaseOK n D L F B w) {t : Nat} (a : policy n D W L F t w.feed=true) :
    Terminal w.plant t := by
  obtain ⟨wt,r⟩ := (character ..).mp a
  obtain ⟨f,u,s⟩ := h.pos t
  obtain ⟨i,b,d,c,q⟩ := r f u
  have rel : actual w t i=true := by
    cases v : actual w t i with
    | true => rfl
    | false =>
      have z := s i b (by simp [positive,no,v,q])
      simp [c] at z
  have l := h.clock t i b
  have ok : w.plant.quiet (t-w.age t i)=true := by
    simpa only [actual,sample,if_neg (show ¬t<w.age t i by omega)] using rel
  exact later (closes h.env (by omega : D≤t-w.age t i) ok) (by omega)

theorem available {n D W : Nat} {L : Delays} {F B : Family} {w : World}
    (gap : Gap n D W L F B) (h : CaseOK n D L F B w) {t : Nat} (wt : W≤t)
    (clean : Terminal w.plant 0) : policy n D W L F t w.feed=true := by
  apply (character ..).mpr
  refine ⟨wt,?_⟩
  intro f u
  obtain ⟨b,m,r⟩ := h.neg t
  obtain ⟨i,s,d,c,v⟩ := gap f b u m
  refine ⟨i,s,d,c,?_⟩
  have k := h.clock t i s
  have q : actual w t i=true := by
    simp only [actual,sample,if_neg (show ¬t<w.age t i by omega),(clean _ (Nat.zero_le _)).1]
  cases e : w.feed t i with
  | true => rfl
  | false =>
    have z := r i s (by simp [negative,no,e,q])
    simp [v] at z

def forged (D W : Nat) (L : Delays) (f : Bits) : Feed :=
  fun t i => if t≤W then heard D L t i || f i else heard D L t i
def blank (D W : Nat) (L : Delays) (f : Bits) : World :=
  ⟨emptyPlant,fun _ => L,fun t i => if t≤W then forged D W L f t i else true⟩
def debt (D W : Nat) (L : Delays) (f : Bits) : World :=
  ⟨hidden D,fun _ => L,forged D W L f⟩

theorem clash {n D W : Nat} {L : Delays} {F B : Family} {f b : Bits}
    (u : F f) (v : B b)
    (cover : ¬∃ i, i<n ∧ D+L i≤W ∧ f i=false ∧ b i=false) :
    ¬Can n D W L F B := by
  have g : CaseOK n D L F B (blank D W L f) := by
    refine ⟨emptyLegal _,fun _ _ _ => Nat.le_refl _,?_,?_⟩
    · intro t
      refine ⟨f,u,?_⟩
      intro i _ p
      simp [positive,no,actual,sample,blank,emptyPlant] at p
    intro t
    refine ⟨b,v,?_⟩
    intro i hi p
    have neg : (blank D W L f).feed t i=false := by
      simpa [negative,no,actual,sample,blank,emptyPlant] using p
    by_cases d : t≤W
    · have a : D+L i≤t ∧ f i=false := by simpa [blank,forged,d,heard] using neg
      cases e : b i with
      | true => rfl
      | false => exact False.elim (cover ⟨i,hi,by omega,a.2,e⟩)
    · simp [blank,d] at neg
  have k : CaseOK n D L F B (debt D W L f) := by
    have a : ∀ t i, actual (debt D W L f) t i=heard D L t i :=
      fun t i => delayed D t (L i)
    refine ⟨hiddenLegal _,fun _ _ _ => Nat.le_refl _,?_,?_⟩
    · intro t
      refine ⟨f,u,?_⟩
      intro i _ p
      simp only [positive,no,a] at p
      by_cases d : t≤W <;> cases y : heard D L t i <;> simp [debt,forged,d,y] at p
      exact p
    intro t
    refine ⟨b,v,?_⟩
    intro i _ p
    simp only [negative,no,a] at p
    by_cases d : t≤W <;> cases y : heard D L t i <;> simp [debt,forged,d,y] at p
  rintro ⟨p,c,r⟩
  obtain ⟨t,l,o⟩ := (r _ g).2 alwaysClear
  have eq : Same n t (blank D W L f).feed (debt D W L f).feed := by
    intro j hj i _
    simp [blank,debt,show j≤W by omega]
  exact neverClear D t ((r _ k).1 t ((c t _ _ eq).symm.trans o))

theorem criterion {n D W : Nat} {L : Delays} {F B : Family} :
    Can n D W L F B ↔ Gap n D W L F B := by
  constructor
  · intro a f b u v
    apply Classical.byContradiction;intro h
    exact clash u v h a
  intro h
  exact ⟨policy n D W L F,causal n D W L F,fun _ k =>
    ⟨fun _ a => sound k a,fun clean => ⟨W,by omega,available h k (by omega) clean⟩⟩⟩

-- A single common mode can defeat any replica count if every copy shares it.
theorem commonLoss {n D W : Nat} {L : Delays} {F B : Family}
    (h : F (fun _ => true)) (b : Bits) (v : B b) : ¬ Can n D W L F B := by
  intro a
  obtain ⟨_,_,_,p,_⟩ := criterion.mp a _ b h v
  contradiction

-- One faulty group may change both of its wires. Three named groups of two
-- suffice against one bad group of each polarity; two such groups do not.
def pairMask (k : Nat) : Bits := fun i => decide (i/2=k)
def groups (z : Bits) := ∃ k, k<3 ∧ z=pairMask k
theorem six : Can 6 4 4 (fun _ => 0) groups groups := by
  apply criterion.mpr
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  have rem : ∃ k, k<3 ∧ k≠a ∧ k≠b := by
    by_cases x : 0≠a ∧ 0≠b
    · exact ⟨0,by decide,x⟩
    by_cases y : 1≠a ∧ 1≠b
    · exact ⟨1,by decide,y⟩
    exact ⟨2,by decide,by omega,by omega⟩
  obtain ⟨k,h,v,u⟩ := rem
  exact ⟨2*k,by omega,by simp,by simp [pairMask,v],by simp [pairMask,u]⟩

theorem four (W : Nat) : ¬Can 4 4 W (fun _ => 0) groups groups := by
  apply clash (f:=pairMask 0) (b:=pairMask 1) ⟨0,by decide,rfl⟩ ⟨1,by decide,rfl⟩
  rintro ⟨i,hi,_,a,b⟩
  simp [pairMask] at a b
  omega

theorem multi : Solves 5 4 2 2 (fun _ => 0) 4 ∧
    ¬∃ W, Solves 4 4 2 2 (fun _ => 0) W :=
  ⟨sufficient (by decide),tooFew _ _ (by decide)⟩
end Domains
