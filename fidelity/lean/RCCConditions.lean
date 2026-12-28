import RCCStructuralFailure
import RCCPremises
namespace RCC.Fidelity
variable {S V : Type}

/-- A feature can be reconstrued without being returned directly. The family
of feasible functions is supplied, not a lower bound on real machine time. -/
def Reconstruct (v : S → V) (feature : S → Bool) :=
  ∃ f, RCC.UniformlyCorrect v feature f
def Feasible (v : S → V) (feature : S → Bool) (budget : (V → Bool) → Prop) :=
  ∃ f, budget f ∧ RCC.UniformlyCorrect v feature f
def Certified (v : S → V) (feature : S → Bool) (budget cert : (V → Bool) → Prop) :=
  ∃ f, budget f ∧ cert f ∧ RCC.UniformlyCorrect v feature f

theorem accessChain (v : S → V) (feature : S → Bool) (budget cert : (V → Bool) → Prop) :
    (Certified v feature budget cert → Feasible v feature budget) ∧
    (Feasible v feature budget → Reconstruct v feature) := by
  constructor
  · rintro ⟨f,b,_,ok⟩
    exact ⟨f,b,ok⟩
  · rintro ⟨f,_,ok⟩
    exact ⟨f,ok⟩

theorem strictAccess :
    Reconstruct (fun b : Bool => !b) id ∧
    ¬ Feasible (fun b : Bool => !b) id (fun f => f true = f false) ∧
    ¬ Certified (fun b : Bool => !b) id (fun _ => True) (fun _ => False) ∧
    Feasible (fun b : Bool => !b) id (fun _ => True) := by
  have ok : RCC.UniformlyCorrect (fun b : Bool => !b) id (fun x => !x) := by
    intro b
    cases b <;> rfl
  refine ⟨⟨_,ok⟩, ?_, ?_, ⟨_,trivial,ok⟩⟩
  · rintro ⟨f,eq,c⟩
    have no : false = true := (c false).symm.trans (eq.trans (c true))
    contradiction
  · rintro ⟨_,_,h,_⟩
    exact h

/-- Causal relevance is an intervention on a supplied mechanism, not an
inference from correlated differences in recorded executions. -/
def Sensitive (mechanism : Bool → Bool) := mechanism true ≠ mechanism false
theorem hiddenNeedNotDrive :
    RCC.Audit.Hidden (fun _ : Bool => ()) id ∧
    ¬ Sensitive (fun _ => false) ∧ Sensitive id := by
  exact ⟨⟨true,false,rfl,by decide⟩, fun h => h rfl, by unfold Sensitive; decide⟩

structure Frame (S : Type) where
  render : Nat → S → Bool
  permitted : Nat → S → Prop
  trusted : Nat → S → Prop
  reference : S → Bool

def Complete (f : Frame S) := ∀ n s, f.permitted n s
def Stable (f : Frame S) := ∀ n k s, f.render n s = f.render k s
def Faithful (f : Frame S) := ∀ n s, f.render n s = f.reference s
def Authority (f : Frame S) := ∀ n s, f.trusted n s
def Global (f : Frame S) := Complete f ∧ Stable f ∧ Faithful f ∧ Authority f
def Reconciles (a b : Frame S) := ∀ n s, a.render n s = b.render n s
def LocalOnly (family : Frame S → Prop) := ¬ ∃ f, family f ∧ Global f

theorem commonTruth (a b : Frame S) (same : a.reference = b.reference)
    (ha : Faithful a) (hb : Faithful b) : Reconciles a b := by
  intro n s
  rw [ha n s, hb n s, same]

def blindedFrame : Frame Bool :=
  ⟨fun _ _ => false, fun _ _ => True, fun _ _ => True, fun _ => false⟩
def untrustedFrame : Frame Bool :=
  ⟨fun _ s => s, fun _ _ => True, fun _ _ => False, id⟩

/-- Frame completeness here is scoped to its specified proposition, not raw states. -/
theorem frameSeparation :
    (RCC.Audit.NoDecoder (blindedFrame.render 0) ∧ Global blindedFrame) ∧
    (¬ RCC.Audit.NoDecoder (untrustedFrame.render 0) ∧
     LocalOnly (fun f => f = untrustedFrame)) := by
  refine ⟨⟨?_, fun _ _ => trivial, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => trivial⟩,
    ⟨fun h => h ⟨id,fun _ => rfl⟩, ?_⟩⟩
  · exact RCC.Audit.hidden_noDecoder _ id ⟨true,false,rfl,by decide⟩
  · rintro ⟨f,e,h⟩
    subst f
    exact h.2.2.2 0 true

theorem decodingAtEachTimeNotStability :
    ∃ f : Frame Bool, (∀ n, ¬ RCC.Audit.NoDecoder (f.render n)) ∧ ¬ Stable f := by
  let f : Frame Bool := {untrustedFrame with
    render := fun n b => if n = 0 then b else !b}
  refine ⟨f, ?_, fun stable => ?_⟩
  · intro n h
    apply h
    refine ⟨f.render n, ?_⟩
    intro b
    by_cases hn : n = 0 <;> cases b <;> simp [f,hn]
  · have e : true = false := stable 0 1 true
    contradiction

structure Demand where
  pressure : Bool
  responseRequired : Bool
  commitmentRequired : Bool
  returned : Bool
  commitment : Option Bool

def Compliant (d : Demand) :=
  (d.responseRequired = true → d.returned = true) ∧
  (d.commitmentRequired = true → d.commitment ≠ none)

theorem pressureCanHold :
    ∃ d, Compliant d ∧ d.pressure = true ∧ d.responseRequired = true ∧
      d.returned = true ∧ d.commitment = none := by
  exact ⟨⟨true,true,false,true,none⟩, ⟨fun _ => rfl, fun h => by contradiction⟩,rfl,rfl,rfl,rfl⟩

/-- A protocol is a family of attainable terminal views. A skip is not
a proof of permanent unavailability. -/
def readPlan (query : Bool) : Task Bool (Option Bool) :=
  ⟨fun s => if query then some s else none, id, some⟩

theorem acquisitionMatters :
    Vulnerable (readPlan false) ∧ ¬ Vulnerable (readPlan true) ∧
    ∃ p, Commits (readPlan true) p ∧ ∀ s, ¬ Collapse (readPlan true) p s := by
  have d : ∀ a b, (readPlan true).view a = (readPlan true).view b →
      (readPlan true).target a = (readPlan true).target b :=
    fun _ _ h => Option.some.inj h
  refine ⟨⟨true,false,rfl,by decide⟩, ?_, decoderPolicy _ d⟩
  rintro ⟨a,b,same,ne⟩
  exact ne (d a b same)

end RCC.Fidelity
#print axioms RCC.Fidelity.accessChain
#print axioms RCC.Fidelity.strictAccess
#print axioms RCC.Fidelity.hiddenNeedNotDrive
#print axioms RCC.Fidelity.commonTruth
#print axioms RCC.Fidelity.frameSeparation
#print axioms RCC.Fidelity.decodingAtEachTimeNotStability
#print axioms RCC.Fidelity.pressureCanHold
#print axioms RCC.Fidelity.acquisitionMatters
