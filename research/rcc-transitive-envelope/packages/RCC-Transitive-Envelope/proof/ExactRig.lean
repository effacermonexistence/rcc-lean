import ShiftRig

namespace ShiftRig
-- Time t labels the completed external boundary after the t-th opportunity.
-- All restrictions on environment failure counts end after sample D.
def Safe (p : Rule) (a b d q : Nat) :=
  ∀ u, d≤slots u d+q → ∀ t, d≤t+1 → flow p u a b t=false

-- A canonical pressure schedule. Use A up to its final pre-trip state,
-- then B, then neither. No use of power cuts in this lower construction.
def slow (x y t : Nat) : Input :=
  if t<x then ⟨0,1,true,false,false⟩ else
  if t<x+y then ⟨1,0,true,false,false⟩ else frozen

theorem slowCount (x y t : Nat) : slots (slow x y) t=min t (x+y) := by
  induction t with
  | zero => simp [slots]
  | succ t h =>
    rw [slots,h];unfold blackout;unfold slow
    split <;> simp <;> try omega
    split <;> simp [frozen] <;> omega

theorem under (x y t : Nat) :
    (atStep strong (slow x y) t).a≤min x t ∧
    (atStep strong (slow x y) t).b≤min y (t-x) := by
  induction t with
  | zero => simp [atStep,boot]
  | succ t h =>
    rw [atStep]
    obtain ⟨ha,hb,_⟩ := durable (atStep strong (slow x y) t) (slow x y t)
    rw [ha,hb]
    by_cases lt : t<x
    · simp [slow,lt];omega
    by_cases le : t<x+y
    · simp [slow,lt,le];omega
    simp [slow,lt,le,frozen];omega

theorem sharp (a b d q : Nat) (pa : 0<a) (pb : 0<b) (pd : 0<d)
    (fitA : a≤3) (fitB : b≤3) :
    Safe strong a b d q ↔ a+b+q≤d+1 := by
  constructor
  · intro h
    apply Classical.byContradiction;intro low
    let u := slow (a-1) (b-1)
    have use : d≤slots u d+q := by unfold u;rw [slowCount];omega
    have bad := h u use (d-1) (by omega)
    have w : (u (d-1)).a≠2 ∧ (u (d-1)).b≠2 := by
      unfold u slow
      split <;> simp <;> try decide
      split <;> decide
    obtain ⟨x,y⟩ := under (a-1) (b-1) (d-1+1)
    have hx : (atStep strong u (d-1+1)).a<a := by unfold u;omega
    have hy : (atStep strong u (d-1+1)).b<b := by unfold u;omega
    simp [flow,conducts,w.1,w.2,hx,hy] at bad
  · intro h u c
    exact allBlackouts u a b d q fitA fitB h c

def breakAt (d : Nat) (special : Input) (t : Nat) :=
  if t<d then fresh else special

theorem servedPrefix (d : Nat) (special : Input) :
    slots (breakAt d special) d=d := by
  suffices h : ∀ i, i≤d → slots (breakAt d special) i=i from h d (Nat.le_refl _)
  intro i hi
  induction i with
  | zero => rfl
  | succ i h =>
    rw [slots,h (by omega)]
    simp [blackout,breakAt,show i<d by omega,fresh]

-- After D, both clocks may stall indefinitely. A pending retired
-- request cannot rely on a later healthy clock to repair a reset.
theorem mustCarry {p : Rule} {a b d q : Nat} (pa : 0<a) (pb : 0<b)
    (h : Safe p a b d q) : p.migrate=true ∧ p.fenced=true := by
  constructor
  · let e : Input := ⟨1,1,true,true,false⟩
    have x := h (breakAt d e) (by rw [servedPrefix];omega) d (by omega)
    cases k : p.migrate
    · simp [flow,atStep,breakAt,e,conducts,step,advance,wiped,add,k,pa,pb] at x
    · rfl
  let e : Input := ⟨1,1,true,false,true⟩
  have x := h (breakAt d e) (by rw [servedPrefix];omega) d (by omega)
  cases k : p.fenced
  · simp [flow,atStep,breakAt,e,conducts,step,advance,wiped,add,k,pa,pb] at x
  · rfl

def powerCycle (d t : Nat) : Input :=
  if t<d then fresh else if t=d then loss else frozen

theorem mustPersist {p : Rule} {a b d q : Nat} (pa : 0<a) (pb : 0<b)
    (h : Safe p a b d q) : p.retain=true := by
  have first : ∀ i, i≤d → slots (powerCycle d) i=i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i h =>
      rw [slots,h (by omega)]
      simp [blackout,powerCycle,show i<d by omega,fresh]
  have x := h (powerCycle d) (by rw [first d (by omega)];omega) (d+1) (by omega)
  cases k : p.retain
  · simp [flow,atStep,powerCycle,show ¬d+1<d by omega,loss,frozen,conducts,step,advance,wiped,add,k,pa,pb] at x
  · rfl

theorem mustExpire {p : Rule} {a b d q : Nat} (pa : 0<a) (pb : 0<b)
    (h : Safe p a b d q) : p.timeout=true := by
  let u : Nat → Input := fun _ => ⟨0,0,false,false,false⟩
  have nr : slots u d=d := by
    suffices e : ∀ i, slots u i=i from e d
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [slots,ih];rfl
  cases k : p.timeout
  · have stay : ∀ t, atStep p u t=boot := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [atStep,ih]
        simp [u,step,boot,advance,wiped,add,k]
    have bad := h u (by omega) d (by omega)
    simp [flow,stay,boot,conducts,u,pa,pb] at bad
  · rfl

-- Move the old request after A and freeze B. A keeps making progress.
def migrated (d t : Nat) : Input := ⟨0,1,true,decide (t=d),false⟩
theorem mustCover {p : Rule} {a b d q : Nat} (pb : 0<b)
    (h : Safe p a b d q) : p.cover=true := by
  have inv : ∀ j, slots (migrated d) j=j ∧ (atStep p (migrated d) j).b=0 ∧
       (j≤d → (atStep p (migrated d) j).away=false) := by
    intro j
    induction j with
    | zero => exact ⟨rfl,rfl,fun _ => rfl⟩
    | succ j ih =>
      rw [slots,ih.1,atStep]
      refine ⟨rfl,?_,?_⟩
      · simp [migrated,step,advance,ih.2.1,add]
      · intro le
        simp [step,migrated,ih.2.2 (by omega),show j≠d by omega]
  have bad := h (migrated d) (by rw [(inv d).1];omega) d (by omega)
  cases k : p.cover
  · simp [flow,conducts,step,atStep,k,(inv d).2.2 (by omega),advance,add,migrated,(inv d).2.1,pb] at bad
  · rfl

theorem exactRig (p : Rule) (a b d q : Nat) (pa : 0<a) (pb : 0<b) (pd : 0<d)
    (fitA : a≤3) (fitB : b≤3) :
    Safe p a b d q ↔ p=strong ∧ a+b+q≤d+1 := by
  constructor
  · intro h
    obtain ⟨m,f⟩ := mustCarry pa pb h
    have r := mustPersist pa pb h
    have c := mustCover pb h
    have l := mustExpire pa pb h
    have eq : p=strong := by
      cases p
      simp only at m r l f c
      subst_vars
      rfl
    subst p
    exact ⟨rfl,(sharp _ _ _ _ pa pb pd fitA fitB).mp h⟩
  rintro ⟨rfl,k⟩
  exact (sharp _ _ _ _ pa pb pd fitA fitB).mpr k

def approve (p : Rule) (a b d q : Nat) :=
  decide (p=strong ∧ a+b+q≤d+1)
theorem judge (p : Rule) (a b d q : Nat) (pa : 0<a) (pb : 0<b) (pd : 0<d)
    (fitA : a≤3) (fitB : b≤3) :
    approve p a b d q=true ↔ Safe p a b d q := by
  rw [exactRig _ _ _ _ _ pa pb pd fitA fitB,approve,decide_eq_true_eq]

-- Checking only the exact instant of the deadline can miss a later failure.
theorem snapshot (u : Nat → Input) (clock : 1≤slots u 1+0) :
    flow (policy 20) u 1 1 0=false := by
  have v : (u 0).a=0 ∨ (u 0).b=0 := by
    by_cases a : (u 0).a=0
    · exact Or.inl a
    by_cases b : (u 0).b=0
    · exact Or.inr b
    simp [slots,blackout,a,b] at clock
  have eq : policy 20=⟨false,false,true,false,true⟩ := by decide
  rcases v with h|h <;> simp [flow,conducts,eq,atStep,step,advance,add,boot,h] <;> omega

theorem snapshotFails : ¬Safe (policy 20) 1 1 1 0 := by
  rw [exactRig _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide
end ShiftRig
