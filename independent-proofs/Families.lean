import Cells
namespace RCC14.Families
variable {R D I : Type}
structure Demand (R : Type) where
  a : R
  b : R
  bad : R → Prop

def wins (d : Demand R) (p : R → D) := Hit p d.a d.b d.bad
def Cover (X : Demand R → Prop) (p : I → R → D) :=
  ∀ d, X d → ∃ i, wins d (p i)
def dom (H : (R → Prop) → Prop) (d : Demand R) :=
  H d.bad ∧ ¬ d.bad d.a ∧ ¬ d.bad d.b

theorem convert (H : (R → Prop) → Prop) (p : I → R → D) :
    Sep H p ↔ Cover (dom H) p :=
  ⟨fun h _ x => h _ _ _ x.1 x.2.1 x.2.2,fun h a b B e f g => h ⟨a,b,B⟩ ⟨e,f,g⟩⟩

def Batch (X : Demand R → Prop) (D : Type) : Prop :=
  ∃ p : R → D, ∀ d, X d → wins d p

theorem partitionCost (X : Demand R → Prop) (I D : Type) :
    (∃ p : I → R → D, Cover X p) ↔
    ∃ tag : {d // X d} → I, ∀ i, Batch (fun d => ∃ h : X d, tag ⟨d,h⟩ = i) D := by
  constructor
  · rintro ⟨p,h⟩
    let t := fun d : {d // X d} => Classical.choose (h _ d.property)
    refine ⟨t,fun i => ⟨p i,?_⟩⟩
    rintro d ⟨hd,rfl⟩
    exact Classical.choose_spec (h d hd)
  · rintro ⟨t,h⟩
    exact ⟨fun i => Classical.choose (h i),fun d hd =>
      ⟨t ⟨d,hd⟩, Classical.choose_spec (h _) d ⟨hd,rfl⟩⟩⟩

/-- Equivalently find a proper coloring factoring through any quotient
identifying the positive pairs; no constraint on the colors of two negatives. -/
theorem quotient (X : Demand R → Prop) (D : Type) (E : R → R → Prop)
    (edges : ∀ d, X d → E d.a d.b)
    (least : ∀ p : R → D, (∀ d, X d → p d.a = p d.b) →
      ∀ u v, E u v → p u = p v) :
    Batch X D ↔ ∃ p : R → D, (∀ u v, E u v → p u = p v) ∧
      ∀ d, X d → ∀ z, d.bad z → p z ≠ p d.a := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,least p (fun d hd => (h d hd).1.symm),fun d hd => (h d hd).2⟩
  · rintro ⟨p,c,n⟩
    exact ⟨p,fun d hd => ⟨(c _ _ (edges _ hd)).symm,n d hd⟩⟩

/- A deterministic oracle strategy, queried on a no-loss instance and on
individual hidden demands. A true answer identifies a loss. -/
inductive Tree (T : Type)
  | stop (result : Bool)
  | ask (query : T) (no yes : Tree T)

def run {T : Type} (o : T → Bool) : Tree T → Bool
  | .stop b => b
  | .ask q n y => if o q then run o y else run o n

def silent {T : Type} : Tree T → List T
  | .stop _ => []
  | .ask q n _ => q :: silent n

theorem agreement {T} (o : T → Bool) (t : Tree T) (neg : ∀ x ∈ silent t, o x = false) :
    run o t = run (fun _ => false) t := by
  induction t with
  | stop => rfl
  | ask q n y ih _ =>
    have h := neg q (by simp [silent])
    simp [run,h,ih (fun x hx => neg x (by simp [silent,hx]))]

theorem allPass (X : Demand R → Prop) (o : Demand R → (R → D) → Bool)
    (exactHit : ∀ d f, o d f = true ↔ wins d f)
    (t : Tree (R → D)) (safe : run (fun _ => false) t = false)
    (find : ∀ d, X d → run (o d) t = true) :
    ∀ d, X d → ∃ f ∈ silent t, wins d f := by
  intro d hd
  apply Classical.byContradiction
  intro no
  have neg (f) (hf : f ∈ silent t) : o d f = false := by
    cases e : o d f
    · rfl
    · exact False.elim (no ⟨f,hf,(exactHit d f).mp e⟩)
  have r := agreement (o d) t neg
  rw [find d hd,safe] at r
  contradiction

def possible (m d k q : Nat) :=
  ∃ p : Fin q → Fin m → Fin k, Sep (fun B =>
    ∃ tag : {z // B z} → Fin d, ∀ i j, tag i = tag j → i = j) p

def optimum (m d k q : Nat) :=
  possible m d k q ∧ ∀ n, possible m d k n → q ≤ n
end RCC14.Families

#print axioms RCC14.Families.convert
#print axioms RCC14.Families.partitionCost
#print axioms RCC14.Families.quotient
#print axioms RCC14.Families.agreement
#print axioms RCC14.Families.allPass
