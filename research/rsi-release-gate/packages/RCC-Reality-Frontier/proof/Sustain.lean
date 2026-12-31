import Hulls
namespace Sustain
open Serial Running HistoryLaw Lifetime
-- An executable normal input is required to prevent a vacuous rate bound.
variable {S Q U A D V J C O : Type}
local notation "X" => Agency.State S (List U) Q
theorem extensive (g : Plant S Q U A D V J C O) (r : Terms S Q U A D V J O)
    (q H : Nat) (ok : safe g r q H) (u : U) (nom : r.normal u) :
    ∃ p, Rights.respects g r.rights p ∧ ∃ f : Nat → X,
      Here g p (f 0) ∧
      (∀ i,∃ a j o s,edge g p (f i) u a j o s ∧ f (i+1)=post g (f i) u j o s) ∧
      ∀ i,r.value (f 0).real+i*q ≤ r.value (f i).real := by
  obtain ⟨p,v,h⟩ := growth g r q H ok
  obtain ⟨a⟩ := v.1.1
  obtain ⟨s,w,b⟩ := v.1.2.1
  let R := {x : X // Here g p x}
  have next (x : R) : ∃ y : R,∃ j o t,edge g p x.val u a j o t ∧
      y.val=post g x.val u j o t := by
    obtain ⟨j,o,t,e⟩ := (v.2.1.1 _ x.property u).2.2.1 a
    exact ⟨⟨_,.step (a:=a) (u:=u) (s:=t) (j:=j) (o:=o) x.property e⟩,j,o,t,e,rfl⟩
  let F : Nat → R := Nat.rec ⟨⟨s,[],w⟩,.init b⟩ (fun _ x => (next x).choose)
  refine ⟨p,v,fun i => (F i).val,(F 0).property,
    fun i => ⟨a,(next (F i)).choose_spec⟩,h (fun i => (F i).val) (F 0).property ?_⟩
  intro i
  obtain ⟨j,o,t,l,m⟩ := (next (F i)).choose_spec
  exact ⟨u,a,j,o,t,nom,l,m⟩

-- Exact scalar limit for the specified changing-rights example; these are
-- charges per declared nominal work unit, not a measure of intelligence.
theorem formula (g : Rig) (q H : Nat) (a : 0<g.perGain) (c : 0<g.infoPrice) :
    deployed g q H false ↔
     fixedBill g≤g.funds ∧ latency g≤g.deadline ∧ g.added≤budget g 0 ∧
     q≤min ((budget g 0-g.added)/g.perGain)
          ((g.funds-fixedBill g)/(g.infoPrice*latency g)) := by
  rw [tightLaw,OverlapCost.ceiling _ _ _ a c]

def limited : Rig := {standard with funds:=22}
def fastRig : Rig := {limited with probeSpeed:=5,fast:=by decide}
theorem adaptiveLimit (q H : Nat) : deployed limited q H false ↔ q≤5 := by
  rw [formula _ _ _ (by decide) (by decide)]
  change 7≤22 ∧ 3≤8 ∧ 0≤7 ∧ q≤min 7 5 ↔ _
  omega
theorem staticLimit (q : Nat) : Coupling.unlimitedFixed limited q ↔ q≤3 := by
  rw [Coupling.phase _ _ (by decide) (by decide)]
  change 7≤22 ∧ 4≤8 ∧ 0≤5 ∧ q≤min 5 3 ↔ _
  omega
theorem faster (q H : Nat) : deployed fastRig q H false ↔ q≤7 := by
  rw [formula _ _ _ (by decide) (by decide)]
  change 7≤22 ∧ 2≤8 ∧ 0≤9 ∧ q≤min 9 7 ↔ _
  omega

theorem operating (H : Nat) :
    region (Factory.plant 5 false) (terms limited) 5 H ∧
    ¬region (Factory.plant 6 false) (terms limited) 6 H ∧
    ¬deployed limited 5 H true := by
  rw [←jointLaw,←jointLaw]
  exact ⟨(adaptiveLimit 5 H).mpr (by decide),
     fun h => (by decide : ¬6≤5) ((adaptiveLimit 6 H).mp h),stale _ _ _⟩

-- Realized path of normal steps; all allowed versions in this example are
-- covered by the policy. Its capability *interpretation* is not assumed.
theorem examplePath :
    ∃ p, Rights.respects (Factory.plant 5 false) (terms limited).rights p ∧
    ∃ f : Nat → Running.X,Here (Factory.plant 5 false) p (f 0) ∧
     ∀ i,5*i≤(terms limited).value (f i).real := by
  obtain ⟨p,t,f,b,_,w⟩ := extensive (Factory.plant 5 false) (terms limited) 5 0
    ((adaptiveLimit 5 0).mpr (by decide)) (Changing.clean 3 (by decide) true) rfl
  exact ⟨p,t,f,b,fun i => by have := w i;omega⟩
end Sustain
