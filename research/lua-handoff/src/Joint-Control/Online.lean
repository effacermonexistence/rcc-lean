import Joint
namespace Guard
open Human Team RCC17
variable {S I V A O B W X Z : Type}
variable (d : Plant S I V A O B)

def Good (p : I → V → A) (q : O → B) :=
  d.normal.Growing d.score p ∧
  (∀ s t, d.region p s → d.normal.edge (d.normal.play p) s t → d.allowed s t) ∧
  d.ready (d.region p) q

theorem fromLease {p q x r rho U} (c : Design.Contract d p q x r rho U)
    (g : d.normal.Growing d.score p) : Good d p q := by
  refine ⟨g,?_,Design.ready c⟩
  intro s t a e
  have h := Design.preserved c s a
  exact (c.update s t h.1 h.2 e).1

theorem permanent {p q} (h : Good d p q) (f : Nat → S) (a : d.region p (f 0))
    (e : ∀ i, d.react q (f i) (f (i+1))) :
    ∃ i, i ≤ d.deadline (f 0) ∧ ∀ j, i ≤ j → d.halted (f j) :=
  d.stops h.2.2 f a e

-- Commands are indexed by decision stage. A command can select a local policy.
structure System (Z W X S I V A O B : Type) where
  cost : Z → Nat
  plant : Z → W → Plant S I V A O B
  report : Z → W → X → Prop
  total : ∀ z w, ∃ x, report z w x
  stage : I → V → Nat
  act : ∀ i v, Fin (RCC14.Deadline.oddFan (stage i v)) → A
namespace System
variable (sys : System Z W X S I V A O B)
def policy (a : Path) (i : I) (v : V) := sys.act i v (a (sys.stage i v))
def Valid (z : Z) (a : W → Path) (q : O → B) :=
  ∀ w, Good (sys.plant z w) (sys.policy (a w)) q
def Feasible (g : Nat → Nat) (b t k : Nat) :=
  ∃ z a q, sys.cost z ≤ t ∧ sys.Valid z a q ∧ Joint.Protocol (sys.report z) a g (2^b) k

theorem frontier [Nonempty W] (g : Nat → Nat) (b t k : Nat) :
    sys.Feasible g b t k ↔ ∃ z a q, sys.cost z ≤ t ∧ sys.Valid z a q ∧
      Joint.Color (sys.report z) a (2^b) ∧ Joint.Wire a g k := by
  simp only [Feasible,Joint.splitCost _ (sys.total _)]

theorem fullFrontier [Nonempty W] (g : Nat → Nat) (b t k : Nat)
    (rich : ∀ z a q, sys.Valid z a q → Full a) :
    sys.Feasible g b t k ↔ (∀ h, RCC18.Raw.messages g h ≤ k) ∧
      ∃ z a q, sys.cost z ≤ t ∧ sys.Valid z a q ∧ Joint.Color (sys.report z) a (2^b) := by
  rw [frontier]
  constructor
  · rintro ⟨z,a,q,c,v,u,w⟩
    exact ⟨(Joint.wireFull a (rich z a q v) g k).mp w,z,a,q,c,v,u⟩
  · rintro ⟨w,z,a,q,c,v,u⟩
    exact ⟨z,a,q,c,v,u,(Joint.wireFull a (rich z a q v) g k).mpr w⟩

theorem actual [Nonempty W] {g b t k} (f : sys.Feasible g b t k) :
    ∃ (z : Z) (a : W → Path) (q : O → B), sys.cost z ≤ t ∧ ∀ w, (sys.plant z w).normal.Growing
      (sys.plant z w).score (sys.policy (a w)) ∧
      ∀ u : Nat → S, (sys.plant z w).region (sys.policy (a w)) (u 0) →
        (∀ i, (sys.plant z w).react q (u i) (u (i+1))) →
        ∃ i, i ≤ (sys.plant z w).deadline (u 0) ∧ ∀ j, i ≤ j → (sys.plant z w).halted (u j) := by
  obtain ⟨z,a,q,c,v,_⟩ := f
  exact ⟨z,a,q,c,fun w => ⟨(v w).1,permanent _ (v w)⟩⟩
end System

-- Online feedback: one current message per step, no future observations.
-- The plant represents a menu by a set of actions at each state.
abbrev PlantOn (S A O B : Type) := Plant S Unit S (A → Prop) O B
variable (D : PlantOn S A O B)
def Menu (M : S → A → Prop) (_ : Unit) (s : S) := M s
def Refines (M N : S → A → Prop) := ∀ s a, N s a → M s a
def Edge (M : S → A → Prop) := D.normal.edge (D.normal.play (Menu M))
structure Interface : Prop where
  shrink : ∀ M N s t, (∀ a, N s a → M s a) → Edge D N s t → Edge D M s t
  progress : ∀ N s a, N s a → ∃ t, Edge D N s t

theorem prune (api : Interface D) (M N : S → A → Prop) (q : O → B)
    (h : Good D (Menu M) q) (sub : ∀ s, D.region (Menu M) s → ∀ a, N s a → M s a)
    (enabled : ∀ s, D.region (Menu M) s → ∃ a, N s a) :
    Good D (Menu N) q := by
  have e := api.shrink M N
  have reach : ∀ s, D.region (Menu N) s → D.region (Menu M) s := by
    intro s p
    induction p with
    | start a => exact .start a
    | more _ a ih => exact .more ih (e _ _ (sub _ ih) a)
  refine ⟨⟨?_,?_⟩,fun s t a b => h.2.1 s t (reach s a) (e s t (sub s (reach s a)) b),
    D.shrink h.2.2 reach⟩
  · intro s a
    obtain ⟨x,j⟩ := enabled s (reach s a)
    have g := h.1.1 s (reach s a)
    exact ⟨g.1,api.progress N s x j,fun t y => g.2.2 t (e s t (sub s (reach s a)) y)⟩
  · intro f r
    exact h.1.2 f ⟨r.1,fun i => e _ _ (sub _ (reach _ (D.normal.along r i))) (r.2 i)⟩

variable {E : Type} (sensor : S → E) (R : S → X → Prop)
def imageM {m : Nat} (code : E → Fin m) (read : X → Fin m → A) (s : S) (a : A) :=
  ∃ x, R s x ∧ read x (code (sensor s)) = a
def Online (m : Nat) :=
  ∃ (code : E → Fin m) (read : X → Fin m → A) (q : O → B),
    Good D (Menu (imageM sensor R code read)) q

theorem intersection [Nonempty A] (api : Interface D) (total : ∀ s, ∃ x, R s x) (m : Nat) :
    Online D sensor R m ↔
     ∃ (M : S → A → Prop) (q : O → B) (code : E → Fin m), Good D (Menu M) q ∧
       ∀ x j, ∃ a, ∀ s, D.region (Menu M) s → R s x → code (sensor s) = j → M s a := by
  classical
  constructor
  · rintro ⟨c,r,q,h⟩
    refine ⟨_,q,c,h,fun x j => ⟨r x j,?_⟩⟩
    exact fun s _ p e => ⟨x,p,by rw [e]⟩
  · rintro ⟨M,q,c,h,k⟩
    let r := fun x j => (k x j).choose
    let N := imageM sensor R c r
    refine ⟨c,r,q,prune D api M N q h ?_ ?_⟩
    · rintro s v a ⟨x,b,e⟩
      subst a
      exact (k x _).choose_spec s v b rfl
    · intro s _
      obtain ⟨x,b⟩ := total s
      exact ⟨_,x,b,rfl⟩
end Guard

namespace Guard.System
open RCC17 (Path)
open RCC18.Time (inc)
variable {S I V A O B W X Z : Type}
-- Single common response policy, one fixed selector, all compatible reports.
theorem composed [Nonempty W] (sys : System Z W X S I V A O B)
    (d : Nat → Nat) (md : RCC16.Mono d) (z0 : d 0 = 0) (b t k : Nat)
    (rich : ∀ z a q, sys.Valid z a q → RCC17.Full a)
    (h : sys.Feasible (inc d) b t k) :
    ∃ (z : Z) (q : O → B) (hint : W → Fin (2^b)) (read : X → Fin (2^b) → Path),
      sys.cost z ≤ t ∧ ∀ w x, sys.report z w x →
      let path := read x (hint w)
      let tag := Challenge.Selector.incoming d k 0 path
      let result := Challenge.Decode.decode d k tag (Challenge.Selector.wire d k path)
      tag < k ∧ result = path ∧ Good (sys.plant z w) (sys.policy result) q := by
  letI : Nonempty Path := ⟨RCC17.blank⟩
  obtain ⟨cap,z,a,q,price,v,c⟩ := (fullFrontier sys _ _ _ _ rich).mp h
  obtain ⟨hint,read,ok⟩ := (Joint.recover _ _ _).mp c
  refine ⟨z,q,hint,read,price,?_⟩
  intro w x r
  dsimp only
  rw [ok w x r]
  obtain ⟨p,e⟩ := Joint.executablePath d md z0 k cap (a w)
  exact ⟨p,e,by rw [e];exact v w⟩
end Guard.System
