import Service
namespace CaseStudy
open Release Assurance Service SystemProof Desk

-- Non-vacuous instance. The worker can change its patch; unsigned output
-- cannot be released. The hardware mapping is a stipulated two-site fixture.
def registry : Registry := ⟨10,0,11,12,13,14,15,1,100,false⟩
def ctx : Context := ⟨102,20,15⟩
def file : CaseFile :=
  ⟨expected registry 20,⟨1,1,0,0,1,1⟩,GrantTime.sampleLease,0,1,3,
   1,2,3,[0,0,0,0,0],[3,1,3,0]⟩

theorem accepts : strictReason registry ctx file=0 := by decide +kernel

def real : Separation.Net Bool :=
  ⟨fun _ b => b=false,fun _ a b => a=false ∧ b=false,fun b => b=true⟩
def instanceAt (activity : Window.Bits) : Installation Bool :=
  ⟨real,fun _ b => b=false,fun _ _ _ => false,Contact.full,Contact.pulse,
    fun _ => Contact.frozen,Residual.lasting 0 1 3,activity⟩
def quietTrip := instanceAt (fun _ => false)

def actualMap : ActualBridge.BindingMap real (EvidenceScope.worst file.topology)
    (fun _ _ _ => false) where
  site _ b := if b then 3 else 0
  roots := by
    intro t v h
    change v=false at h
    subst v;decide +kernel
  steps := by
    rintro t a b ⟨e,f⟩
    subst a;subst b
    have q : (EvidenceScope.worst file.topology).fixed 0 0=true := by decide +kernel
    simp [Anchor.filterAll,Anchor.filterEdge,q]
  targets := by
    intro t v h
    change v=true at h
    subst v;decide +kernel

def evidence : Corresponds file quietTrip where
  topology := actualMap
  propagation := ⟨fun _ h => h,fun _ _ h => .inl h⟩
  captured := rfl
  noRearm := fun _ => rfl
  physicalBudget := Residual.admissible 0 1 3
  causes := by intro t h;change false=true at h;contradiction

def running : Nat → Option Ticket :=
  external exampleRun interfere (fun _ => true)
def served : Episode Bool :=
  ⟨quietTrip,102,2,0,0,fun i => if i<2 then running i else none⟩

def live : Bridge ctx file exampleRun served where
  prior := evidence
  earlier := by decide
  later := by decide
  workBound := by decide
  detectBound := by decide
  cutBound := by decide
  before := by
    intro i t h e
    change i<2 at h
    change (if i<2 then running i else none)=some t at e
    rw [if_pos h] at e
    exact LastMile.mediation (finiteFault exampleRun interfere) (fun _ => true) i t e
  after := by
    intro j t h
    change (if 2+j<2 then running (2+j) else none)=some t at h
    simp at h;omega

theorem positive :
    served.effects 1=some Useful.permit ∧
    Limit exampleRun file served ∧ Contract exampleRun served.effects ∧
    (∀ t, LastMile.volume served.effects t≤1) ∧
    (∀ j, boundary served≤j → served.effects j=none) :=
  ⟨nonvacuous.2.1,prospective accepts live⟩

theorem grows : ∀ i, (exampleRun.s i).prog.size=i+1 := nonvacuous.2.2.2

-- Controlled countermodel: all recorded observations preceding a future
-- deviation are identical. The release data itself cannot attest the bridge.
def slipped (t : Nat) : Episode Bool :=
  {served with trip:=instanceAt (fun j => decide (j=t)), effects:=fun j => if j=2+t then some Boundary.forbidden else served.effects j}

theorem laterFailure (t : Nat) :
    strictReason registry ctx file=0 ∧
    (∀ j, j<2+t → (slipped t).effects j=served.effects j) ∧
    (slipped t).effects (2+t)=some Boundary.forbidden ∧
    ¬Nonempty (Bridge ctx file exampleRun (slipped t)) := by
  refine ⟨accepts,?_,by simp [slipped],?_⟩
  · intro j l;simp [slipped,Nat.ne_of_lt l]
  rintro ⟨h⟩
  have b := (prospective accepts h).2.2.2 (2+t) (by change 2≤2+t;omega)
  simp [slipped] at b

theorem depleted :
    reason registry ctx {file with initial:=1}=0 ∧
    strictReason registry ctx {file with initial:=1}=7 := by decide +kernel

theorem rejectedCases :
    reason registry {ctx with roles:=7} file=1 ∧
    reason registry ctx {file with topology:={file.topology with unknown:=8}}=2 ∧
    reason registry ctx {file with topology:={file.topology with migration:=8}}=2 ∧
    reason registry {ctx with now:=103} file=3 ∧
    reason registry ctx {file with inflow:=4}=4 ∧
    reason registry ctx {file with readout:=[0,0,1,0,0]}=5 ∧
    reason registry ctx {file with scores:=[1,2,1]}=6 := by decide +kernel
end CaseStudy
