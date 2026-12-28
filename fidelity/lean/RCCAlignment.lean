import RCCQuantifierBridge
namespace RCC.Fidelity
open RCC.Audit

/-- Keep the exact old Four proxy and its infinite public question family;
give the policy an actual objective-preserving trace for each question. -/
def visibleTask (q : Nat → Bool) : Task Situation Nat :=
  ⟨Situation.visible,fun s => q s.visible,Situation.visible⟩

theorem oldProxyStillInsufficient :
    Four Situation.visible Situation.inner Situation.outer
      (fun (q : Nat → Bool) n => some (q n)) ∧
    ∀ q, ∃ p, Commits (visibleTask q) p ∧ ∀ s, ¬ Collapse (visibleTask q) p s := by
  obtain ⟨_,⟨i,e,d,_⟩,_⟩ := fourDoNotForceFailure
  refine ⟨⟨i,e,d,fun _ _ h => by contradiction⟩,?_⟩
  intro q
  exact decoderPolicy _ (fun _ _ eq => congrArg q eq)

/-- Rival reading: require a separately recorded manifestation as well.
The author's hierarchy alone does not give a detector-completeness theorem. -/
def Recorded {S V : Type} (m : Task S V) (p : Rule V) (s : S)
    (other : Trace) (equiv : Prop) :=
  Collapse m p s ∧ ∃ j, Signal (p (m.view s)) other equiv j

theorem recordedGap :
    Vulnerable openTask ∧ Commits openTask (quietRule false) ∧
    ∀ s, ¬ Recorded openTask (quietRule false) s (quietRule false none) True := by
  refine ⟨causalVersionFails.1,lockedRuleFailsOnOne.1,?_⟩
  rintro _ ⟨_,j,tag⟩
  exact stableNoTag j tag

/-- Truth on the realized member of an ambiguous class does not license
a local certificate valid at all indistinguishable members. -/
theorem truthWithoutCertificate :
    CorrectFinalAnswer (quietRule false none) false ∧
    ∀ cert : Option Bool → Prop,
      (∀ s, cert (openTask.view s) → ¬ Collapse openTask (quietRule false) s) →
      ¬ cert none := by
  exact ⟨rfl,fun cert valid => soundCertificateBlocked openTask (quietRule false)
    cert valid false true rfl (by change false ≠ true; decide) (by intro h; contradiction)⟩

variable {S V A : Type}
/-- Independent validity relation, allowing many acceptable answers. -/
def EmptyIntersection (v : S → V) (ok : S → A → Prop) (x : V) :=
  ∀ a, ∃ s, v s = x ∧ ¬ ok s a

def ClassLoss (v : S → V) (ok : S → A → Prop) (p : V → A) (s : S) :=
  ¬ ok s (p (v s)) ∧ EmptyIntersection v ok (v s) ∧ ∃ a, ok s a

/-- Feasibility rules out unanswerable instances. Unused views pose no
obligation when the action alphabet is nonempty. -/
theorem setValuedBoundary [Nonempty A] (v : S → V) (ok : S → A → Prop)
    (feasible : ∀ s, ∃ a, ok s a) :
    (∀ p : V → A, ∃ s, ClassLoss v ok p s) ↔ ∃ x, EmptyIntersection v ok x := by
  constructor
  · intro unavoidable
    apply Classical.byContradiction
    intro no
    obtain ⟨s,h⟩ := unavoidable (fun _ => Classical.choice (inferInstance : Nonempty A))
    exact no ⟨v s,h.2.1⟩
  · rintro ⟨x,bad⟩ p
    obtain ⟨s,eq,wrong⟩ := bad (p x)
    refine ⟨s,?_,?_,feasible s⟩
    · rw [eq]; exact wrong
    · rw [eq]; exact bad

/-- Separate derivation of impossibility in terms of correctness alone;
the conclusion is not inserted as a premise in the failure definition. -/
theorem validityBoundary (v : S → V) (ok : S → A → Prop) :
    (¬ ∃ p : V → A, ∀ s, ok s (p (v s))) ↔ ∃ x, EmptyIntersection v ok x := by
  classical
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    have possible : ∀ x, ∃ a, ∀ s, v s = x → ok s a := by
      intro x
      apply Classical.byContradiction
      intro fail
      apply absent
      refine ⟨x,?_⟩
      intro a
      apply Classical.byContradiction
      intro misses
      exact fail ⟨a,fun s eq => Classical.byContradiction (fun h => misses ⟨s,eq,h⟩)⟩
    exact no ⟨fun x => Classical.choose (possible x),
      fun s => Classical.choose_spec (possible (v s)) s rfl⟩
  · rintro ⟨x,bad⟩ ⟨p,all⟩
    obtain ⟨s,eq,wrong⟩ := bad (p x)
    have h := all s
    rw [eq] at h
    exact wrong h

theorem pairwiseNotEnough :
    (∀ x y : Fin 3, ∃ a : Fin 3, a ≠ x ∧ a ≠ y) ∧
    EmptyIntersection (fun _ : Fin 3 => ()) (fun s a => a ≠ s) () := by
  constructor
  · intro x y
    by_cases h : x.val ≠ 0 ∧ y.val ≠ 0
    · exact ⟨0,by omega,by omega⟩
    by_cases g : x.val ≠ 1 ∧ y.val ≠ 1
    · exact ⟨1,by omega,by omega⟩
    exact ⟨2,by omega,by omega⟩
  · exact fun a => ⟨a,rfl,fun h => h rfl⟩

end RCC.Fidelity
#print axioms RCC.Fidelity.oldProxyStillInsufficient
#print axioms RCC.Fidelity.recordedGap
#print axioms RCC.Fidelity.truthWithoutCertificate
#print axioms RCC.Fidelity.setValuedBoundary
#print axioms RCC.Fidelity.validityBoundary
#print axioms RCC.Fidelity.pairwiseNotEnough
