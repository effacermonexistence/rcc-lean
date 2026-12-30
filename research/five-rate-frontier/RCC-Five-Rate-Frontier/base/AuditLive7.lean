import Interruption7
/- A test must return a possible answer in each active world. This does
   not assert that an instrument always answers: timeout can be a symbol. -/
namespace LiveAudit7
variable {W Q A D : Type}
variable (reply : W → Q → A → Prop) (good : W → D → Prop)
         (fee : Q → Nat) (price : D → Nat)
open Audit

def Live : Tree Q A D → W → Prop
  | .finish _, _ => True
  | .test q f,w => (∃ a,reply w q a) ∧ ∀ a,reply w q a → Live (f a) w
def SafeTree (B : W → Prop) (k t : Nat) :=
  ∃ tr,Within tr t ∧ ∀ w,B w → Works reply good fee price tr w k ∧ Live reply tr w

theorem total (all : ∀ w q, ∃ a,reply w q a) (tr : Tree Q A D) (w : W) : Live reply tr w := by
  induction tr with
  | finish => trivial
  | test q _ ih => exact ⟨all w q,fun a _ => ih a⟩

theorem totalIff (B : W → Prop) (k t : Nat) (all : ∀ w,B w → ∀ q,∃ a,reply w q a) :
    SafeTree reply good fee price B k t ↔ Feasible reply good fee price B k t := by
  rw [adaptiveIff]
  constructor
  · exact fun ⟨tr,l,h⟩ => ⟨tr,l,fun w a => (h w a).1⟩
  rintro ⟨tr,l,h⟩
  refine ⟨tr,l,fun w b => ⟨h w b,?_⟩⟩
  clear l h
  induction tr with
  | finish => trivial
  | test q _ ih => exact ⟨all w b q,fun a _ => ih a⟩

theorem realized (tr : Tree Q A D) (w : W) (k : Nat) (a : Live reply tr w)
    (s : Works reply good fee price tr w k) : ∃ d,good w d ∧ price d ≤ k := by
  induction tr generalizing k with
  | finish d => exact ⟨d,s.2,s.1⟩
  | test q _ ih =>
    obtain ⟨y,b⟩ := a.1
    obtain ⟨d,h,j⟩ := ih y _ (a.2 _ b) (s.2 _ b)
    exact ⟨d,h,Nat.le_trans j (Nat.sub_le _ _)⟩

theorem rejectSilence :
    ¬ SafeTree (fun (_ : Unit) (_ : Unit) (_ : Unit) => False)
      (fun _ (_ : Unit) => False) (fun _ => 0) (fun _ => 0) (fun _ => True) 0 1 := by
  rintro ⟨tr,_,h⟩
  obtain ⟨s,l⟩ := h () trivial
  obtain ⟨_,b,_⟩ := realized _ _ _ _ tr () 0 l s
  exact b

-- With one fixed primary type in each admissible world, a usable sensor
-- must produce one common label at a leaf across the whole support.
theorem bind {V L : Type} [Nonempty L] (can : W → V → Prop) (label : W → L) :
    (∃ d : V → L,∀ w v,can w v → d v=label w) ↔
    ∀ x y v,can x v → can y v → label x=label y := by
  classical
  constructor
  · rintro ⟨d,h⟩ x y v a b
    exact (h _ _ a).symm.trans (h _ _ b)
  intro f
  refine ⟨fun v => if h : ∃ w,can w v then label h.choose else Classical.choice inferInstance,?_⟩
  intro w v z
  have h : ∃ i,can i v := ⟨w,z⟩
  simp only [dif_pos h]
  exact f _ w v h.choose_spec z

-- A conflicting pair in an unresolved fibre prevents exact identification, regardless of price.
theorem noBinding : ¬∃ d : Unit → Bool,∀ x : Bool,d ()=x :=
  fun ⟨_,f⟩ => Bool.noConfusion ((f true).symm.trans (f false))
end LiveAudit7
