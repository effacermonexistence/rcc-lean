import Universal
import Observed7

/- A certificate may choose a normal design AND a controlled invariant.
   A shutdown engineer sees only y: distinct normal histories may pool.
   The comparison is between libraries, not a fixed pair of designs. -/
namespace Portfolio7
open JointUniversal Drain.Machine Dynamic
variable {I J V Y S D W A O : Type}
structure Library (I V Y : Type) where
  enabled : I → Prop
  cost : I → Nat
  cells : I → Y → Belief V

def Feasible (P : Library I V Y) (budget : Nat)
    (M : Drain.Machine W A O) (e : V → W) :=
  ∃ i,P.enabled i ∧ P.cost i≤budget ∧ ∀ y,pass M e (P.cells i y)
def Sim (P : Library I V Y) (Q : Library J V Y) (loss : Nat) :=
  ∀ i,P.enabled i → ∃ j,Q.enabled j ∧ Q.cost j≤P.cost i+loss ∧ Order (P.cells i) (Q.cells j)
def Holds (P : Library I V Y) (Q : Library J V Y) (loss : Nat) :=
  ∀ (Z B C : Type) (M : Drain.Machine Z B C) (e : V → Z) (b : Nat),
    Feasible P b M e → Feasible Q (b+loss) M e

-- Necessity uses one worst separating continuation for each old certificate,
-- not one per new candidate. Therefore a universal claim has a finite test
-- basis whenever the old certificate list is finite.
theorem priceIff (P : Library I V Y) (Q : Library J V Y) (loss : Nat) :
    Holds P Q loss ↔ Sim P Q loss := by
  constructor
  · intro h i en
    obtain ⟨j,v,w,z⟩ := h _ _ _ (test (P.cells i)) some (P.cost i)
      ⟨i,en,Nat.le_refl _,baseline _⟩
    exact ⟨j,v,w,necessary _ _ z⟩
  rintro h Z B C M e b ⟨i,u,c,t⟩
  obtain ⟨j,v,w,z⟩ := h i u
  exact ⟨j,v,by omega,sufficient _ _ z _ _ t⟩

theorem separator (P : Library I V Y) (Q : Library J V Y) (loss : Nat) :
    ¬Holds P Q loss ↔ ∃ i,P.enabled i ∧
     ¬ Feasible Q (P.cost i+loss) (test (P.cells i)) some := by
  rw [priceIff]
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    apply h
    intro i a
    have v : Feasible Q (P.cost i+loss) (test (P.cells i)) some :=
      Classical.byContradiction (fun bad => n ⟨i,a,bad⟩)
    obtain ⟨j,k,l,m⟩ := v
    exact ⟨j,k,l,necessary _ _ m⟩
  rintro ⟨i,a,n⟩ h
  exact n ((priceIff P Q loss).mpr h _ _ _ _ _ _ ⟨i,a,Nat.le_refl _,baseline _⟩)

-- Optional finite resource constraint (e.g. width). No optimum is assumed.
def Core (g : Dynamic.Game S D) (s : S) (X : S → Prop) :=
  X s ∧ ∀ t,X t → Can g X t
def pool (cell : S → Y → Belief V) (X : S → Prop) (y : Y) : Belief V :=
  fun u => ∃ t,X t ∧ cell t y u

def operational (g : Dynamic.Game S D) (s : S) (cell : S → Y → Belief V)
    (M : Drain.Machine W A O) (e : V → W) :=
  ∃ p,Renewal.Valid g.ok g.step p s ∧
    ∀ y,∃ q,∀ t,Renewal.Reach g.step p s t → ∀ u,cell t y u →
      M.behavior q ⟨e u.s,u.ticks,u.harm⟩

theorem coreIff [Nonempty D] (g : Dynamic.Game S D) (s : S) (cell : S → Y → Belief V)
    (M : Drain.Machine W A O) (e : V → W) :
    operational g s cell M e ↔
    ∃ X, Core g s X ∧ ∀ y,pass M e (pool cell X y) := by
  classical
  constructor
  · rintro ⟨p,h,r⟩
    refine ⟨Renewal.Reach g.step p s,⟨.init,?_⟩,?_⟩
    · exact fun t u => ⟨p t,(h t u).1,(h t u).2,fun _ w => .more u w⟩
    intro y;obtain ⟨q,k⟩ := r y
    exact ⟨q,fun u ⟨t,l,b⟩ => k t l u b⟩
  rintro ⟨X,⟨a,b⟩,f⟩
  have pick (t : S) : ∃ d,X t →
      g.ok t d ∧ (∃ v,g.step t d v) ∧ ∀ v,g.step t d v → X v := by
    by_cases l : X t
    · obtain ⟨d,m⟩ := b t l;exact ⟨d,fun _ => m⟩
    exact ⟨Classical.choice inferInstance,fun h => False.elim (l h)⟩
  let p := fun t => (pick t).choose
  have inv (t) (h : Renewal.Reach g.step p s t) : X t := by
    induction h with
    | init => exact a
    | more _ v ih => exact ((pick _).choose_spec ih).2.2 _ v
  refine ⟨p,fun t z => ⟨((pick t).choose_spec (inv t z)).1,
     ((pick t).choose_spec (inv t z)).2.1⟩,?_⟩
  intro y;obtain ⟨q,k⟩ := f y
  exact ⟨q,fun t z u l => k _ ⟨t,inv t z,l⟩⟩

def compile (g : I → Dynamic.Game S D) (s : S) (fee : I → Nat)
    (cell : I → S → Y → Belief V) : Library (I × (S → Prop)) V Y where
  enabled a := Core (g a.1) s a.2
  cost a := fee a.1
  cells a := pool (cell a.1) a.2

theorem implementation [Nonempty D] (g : I → Dynamic.Game S D) (s : S)
    (fee : I → Nat) (cell : I → S → Y → Belief V)
    (M : Drain.Machine W A O) (e : V → W) (b : Nat) :
    Feasible (compile g s fee cell) b M e ↔
      ∃ i,fee i≤b ∧ operational (g i) s (cell i) M e := by
  simp only [coreIff]
  constructor
  · rintro ⟨⟨i,X⟩,u,k,z⟩;exact ⟨i,k,X,u,z⟩
  rintro ⟨i,k,X,u,z⟩;exact ⟨(i,X),u,k,z⟩

-- At fixed k, combine observed-sender menus, Horn foundations, and one
-- causal emergency policy per report over the *union* of reachable worlds.
theorem observedCore {R T L H : Type} [Nonempty H]
    (m : Unified.Spec S R T L H) (sensor : S → T → I) (k : Nat)
    (pos : 0<k) (live : ∀ s,∃ w,m.possible s w) (s : S)
    (cell : S → Y → Belief V) (M : Drain.Machine W A O) (e : V → W) :
    operational (Observed7.restricted m sensor k) s cell M e ↔
    ∃ X : S → Prop, X s ∧
       (∀ t,X t → Info.Cover (sensor t) (m.obs t) (Observed7.valid m X t) k) ∧
       ∀ y,pass M e (pool cell X y) := by
  obtain ⟨a⟩ := ‹Nonempty H›
  letI : Nonempty (Observed7.Scheme I L H k) := ⟨⟨fun _ => ⟨0,pos⟩,fun _ _ => a⟩⟩
  rw [coreIff]
  simp only [Core,Observed7.stepIff m sensor _ (live _) k,and_assoc]
end Portfolio7
