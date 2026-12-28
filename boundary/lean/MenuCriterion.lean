import ChangingViews

/-!
Exact quantifier distinction for a menu of admissible observations.
For finite adaptive procedures the terminal transcript, including all
accessible history, must be used as the view. A Plan can encode an
entire acquisition strategy. No computational bound on policies is used.
-/
namespace RCC.FourCheck
open RCC.Audit
variable {S V I E Plan : Type}

def Selectable (v : Plan → S → V) : Prop :=
  ∃ (route : (S → Bool) → Plan) (solve : (S → Bool) → V → Bool),
    ∀ q s, solve q (v (route q) s) = q s

/-- There must be one question that defeats every permissible plan.
Different plans may leave different unresolved pairs for that question. -/
theorem menuCriterion (v : Plan → S → V) :
    ¬ Selectable v ↔ ∃ q : S → Bool, ∀ i : Plan, Hidden (v i) q := by
  classical
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    have perQuery : ∀ q : S → Bool, ∃ i, ¬ Hidden (v i) q := by
      intro q
      apply Classical.byContradiction
      intro none
      exact absent ⟨q,fun i => Classical.byContradiction (fun h => none ⟨i,h⟩)⟩
    let route : (S → Bool) → Plan := fun q => Classical.choose (perQuery q)
    have sufficient : ∀ (q : S → Bool) a b, v (route q) a = v (route q) b → q a = q b := by
      intro q a b eq
      apply Classical.byContradiction
      intro ne
      exact Classical.choose_spec (perQuery q) ⟨a,b,eq,ne⟩
    obtain ⟨f,ok⟩ := (RCC.familyCriterion (fun q => v (route q))
      (fun (q : S → Bool) s => q s)).mpr sufficient
    exact no ⟨route,f,ok⟩
  · rintro ⟨q,hidden⟩ ⟨route,f,ok⟩
    obtain ⟨a,b,same,ne⟩ := hidden (route q)
    exact ne ((ok q a).symm.trans ((congrArg (f q) same).trans (ok q b)))

/-- The quantifier swap fails on the same explicit menu as orderSeparation.
Each channel misses a question but no single question defeats them all. -/
theorem notInterchangeable :
    (∀ i : Menu.Q, ∃ q : Menu.Q, Hidden (Menu.observe i) q) ∧
    ¬ (∃ q : Menu.Q, ∀ i : Menu.Q, Hidden (Menu.observe i) q) := by
  classical
  constructor
  · intro i
    obtain ⟨a,b,same,ne⟩ := (Menu.fourForEveryQuestion i).1
    let q : Menu.Q := fun w => if w.inside = a.inside then true else false
    exact ⟨q,a,b,same,by simp [q,Ne.symm ne]⟩
  · intro ex
    apply (menuCriterion Menu.observe).mpr ex
    refine ⟨id,fun q w => q w,?_⟩
    intro q w
    exact Option.some.inj (Menu.rightForEveryQuestion q w)

/-- Fixed blind spot even over the pooled transcript implies failure.
This is sufficient, not generally necessary. -/
theorem pooledBlindness (v : Plan → S → V) (feature : S → E)
    (blind : Hidden (fun s i => v i s) feature) : ¬ Selectable v := by
  classical
  obtain ⟨a,b,eq,ne⟩ := blind
  refine (menuCriterion v).mpr ⟨fun s => if feature s = feature a then true else false,
    fun i => ⟨a,b,congrFun eq i,?_⟩⟩
  simp [Ne.symm ne]

/-- The combined transcript need not itself be a permitted plan.
Two single-bit sensors collectively reconstruct both bits; no single
one determines the equality of the bits on every input. -/
def coord (i : Bool) (s : Bool × Bool) := if i then s.1 else s.2

theorem pooledRecoveryNotEnough :
    (∀ s t, (∀ i, coord i s = coord i t) → s = t) ∧ ¬ Selectable coord := by
  constructor
  · exact fun _ _ eq => Prod.ext (eq true) (eq false)
  · refine (menuCriterion coord).mpr ⟨fun s => s.1 == s.2,?_⟩
    intro i
    cases i
    · exact ⟨(false,false),(true,false),rfl,by decide⟩
    · exact ⟨(false,false),(false,true),rfl,by decide⟩

end RCC.FourCheck
#print axioms RCC.FourCheck.menuCriterion
#print axioms RCC.FourCheck.notInterchangeable
#print axioms RCC.FourCheck.pooledBlindness
#print axioms RCC.FourCheck.pooledRecoveryNotEnough
