import RCCFutureEvidence

/-!
# An exact universal testing problem

A battery is fixed before the trial is known. Each test reveals one
deterministic coarsening of a single auxiliary source. The pass/fail oracle
for that test checks equality of the complete repairable sets. This is not
a test using one row, a black-box implementation or one empirical sample.
-/
namespace RCC.Battery
open RCC.REVAS RCC.Future
variable {R I D : Type}

def Block (f : R → D) (a b : R) : Prop :=
  ∀ x, f x = f a ↔ x = a ∨ x = b

def Hits (tests : I → R → D) : Prop :=
  ∀ a b, ∃ i, Block (tests i) a b

def Universal (tests : I → R → D) : Prop :=
  ∀ {S A V C : Type} (t : Trial S A) (v : S → V) (c : V → C) (r : S → R),
    (∀ i, Retains t v c r (tests i)) → ∀ {F : Type} (f : R → F), Retains t v c r f

theorem sufficient (tests : I → R → D) (hits : Hits tests) : Universal tests := by
  intro S A V C t v c r passes F f
  refine covered_suffices t v c r ?_ f
  intro s h gain risk merge
  obtain ⟨i, block⟩ := hits (r s) (r h)
  apply Classical.byContradiction
  intro missing
  have before : Repairable t (fun w => (v w, tests i (r w))) s := by
    apply (repairable_iff _ _ _).mpr
    refine ⟨gain, ?_⟩
    intro z hazard eq
    exact missing ⟨z, hazard, congrArg Prod.fst eq,
      (block (r z)).mp (congrArg Prod.snd eq).symm⟩
  have same : tests i (r h) = tests i (r s) := (block (r h)).mpr (Or.inr rfl)
  have after : Repairable t (fun w => (c (v w), tests i (r w))) s :=
    (passes i s).mpr before
  exact collision_blocks t (fun w => (c (v w), tests i (r w))) (s := s)
    risk (Prod.ext merge same.symm) after

/-! For each demanded block, build a trial whose only way to witness
information loss is to reveal exactly that block (the other cells can vary). -/
inductive Row (R : Type) where
  | gain
  | extra
  | guardRow (x : R)

def trial (a b : R) : Trial (Row R) Bool where
  base := fun _ => false
  candidate := fun _ => true
  valid := fun w y => match w with
    | .gain => y = true
    | .extra => y = false
    | .guardRow x => y = false ∨ x = a ∨ x = b

def view : Row R → Bool
  | .extra => false
  | _ => true

def raw (a b : R) : Row R → R
  | .gain => a
  | .extra => b
  | .guardRow x => x

def mergeAll : Bool → Unit := fun _ => ()

private theorem gainOnly (a b : R) (s : Row R) (h : Gain (trial a b) s) :
    s = .gain := by
  cases s with
  | gain => rfl
  | extra => exact False.elim (h.1 rfl)
  | guardRow _ => exact False.elim (h.1 (Or.inl rfl))

private theorem guardRisk (a b x : R) (outside : ¬ (x = a ∨ x = b)) :
    Hazard (trial a b) (.guardRow x) := by
  refine ⟨Or.inl rfl, ?_⟩
  intro h
  change true = false ∨ x = a ∨ x = b at h
  rcases h with h | h
  · contradiction
  · exact outside h

theorem isolatingTrial (a b : R) (f : R → D) :
    Retains (trial a b) view mergeAll (raw a b) f ↔ ¬ Block f a b := by
  constructor
  · intro keep block
    have before : Repairable (trial a b) (fun w => (view w, f (raw a b w))) .gain := by
      apply (repairable_iff _ _ _).mpr
      refine ⟨⟨by change false ≠ true; decide, rfl⟩, ?_⟩
      intro z risk eq
      cases z with
      | gain => exact risk.2 rfl
      | extra =>
        have h : true = false := congrArg Prod.fst eq
        contradiction
      | guardRow x =>
        have h : f a = f x := congrArg Prod.snd eq
        exact risk.2 (Or.inr ((block x).mp h.symm))
    have extraRisk : Hazard (trial a b) .extra :=
      ⟨rfl, by change true ≠ false; decide⟩
    have after : Repairable (trial a b) (fun w => (mergeAll (view w), f (raw a b w))) .gain :=
      (keep .gain).mpr before
    exact collision_blocks (trial a b) (fun w => (mergeAll (view w), f (raw a b w)))
      (s := .gain) extraRisk (Prod.ext rfl ((block b).mpr (Or.inr rfl)).symm) after
  · intro missed
    unfold Retains
    apply (compression_iff _ _ _).mpr
    intro s z can risk fused
    have gain := ((repairable_iff _ _ _).mp can).1
    have hs := gainOnly a b s gain
    subst s
    have distinct : ∀ x, ¬ (x = a ∨ x = b) → f x ≠ f a := by
      intro x outside eq
      exact collision_blocks (trial a b) (fun w => (view w, f (raw a b w)))
        (s := .gain) (guardRisk a b x outside) (Prod.ext rfl eq.symm) can
    have together : f a = f (raw a b z) := congrArg Prod.snd fused
    cases z with
    | gain => exact risk.2 rfl
    | guardRow x =>
      exact distinct x (fun side => risk.2 (Or.inr side)) together.symm
    | extra =>
      apply missed
      intro x
      constructor
      · intro eq
        exact Classical.byContradiction (fun outside => distinct x outside eq)
      · intro pair
        rcases pair with e | e
        · exact congrArg f e
        · exact (congrArg f e).trans together.symm

theorem universal_iff_hits (tests : I → R → D) : Universal tests ↔ Hits tests := by
  constructor
  · intro all a b
    apply Classical.byContradiction
    intro absent
    have passes : ∀ i, Retains (trial a b) view mergeAll (raw a b) (tests i) :=
      fun i => (isolatingTrial a b (tests i)).mpr (fun block => absent ⟨i, block⟩)
    have keep := all (trial a b) view mergeAll (raw a b) passes (pairBit a b)
    apply (isolatingTrial a b (pairBit a b)).mp keep
    intro x
    have yes : pairBit a b a = true := by simp [pairBit]
    rw [yes]
    simp [pairBit]
  · exact sufficient tests

/-- Fix one anchor. Each possible mate (itself included) requires a
different test index. This gives a cardinal lower bound without assuming
a bound on the number of output labels. -/
theorem indexLowerBound (tests : I → R → D) (ok : Universal tests) (a : R) :
    ∃ pick : R → I, ∀ b c, pick b = pick c → b = c := by
  have hit := (universal_iff_hits tests).mp ok a
  let pick : R → I := fun b => Classical.choose (hit b)
  have valid : ∀ b, Block (tests (pick b)) a b := fun b => Classical.choose_spec (hit b)
  refine ⟨pick, ?_⟩
  intro b c eq
  have hb := valid b
  rw [eq] at hb
  have left := (valid c b).mp ((hb b).mpr (Or.inr rfl))
  have right := (hb c).mp ((valid c c).mpr (Or.inr rfl))
  rcases left with e | e
  · rcases right with d | d
    · exact e.trans d.symm
    · exact d.symm
  · exact e

end RCC.Battery

#print axioms RCC.Battery.sufficient
#print axioms RCC.Battery.isolatingTrial
#print axioms RCC.Battery.universal_iff_hits
#print axioms RCC.Battery.indexLowerBound
