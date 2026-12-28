import Horizon
import RCCRounds

/-! Independent finite-capacity test, including a tight converse for an
unrestricted encoder. The bound is on distinct JOINT views, not channels,
file size, substrate identity, or separate sensors considered in isolation. -/
namespace RCC.Embedding.Size
open RCC.Observer.Compression

def Fits {S V : Type} (v : S → V) (k : Nat) : Prop :=
  ∃ code : S → Fin k, ∀ a b, code a = code b → v a = v b

def AtLeast (S : Type) (n : Nat) : Prop :=
  ∃ put : Fin n → S, ∀ i j, put i = put j → i = j

theorem capacityGap {S V : Type} (v : S → V) (n k : Nat)
    (possible : AtLeast S n) (limit : Fits v k) (small : k < n) :
    Residual v := by
  obtain ⟨put,inject⟩ := possible
  obtain ⟨code,h⟩ := limit
  apply Classical.byContradiction
  intro no
  apply (Nat.not_le_of_lt small)
  apply RCC.Battery.injectionSize k n (fun i => code (put i))
  intro i j eq
  apply inject
  exact Classical.byContradiction fun ne => no ⟨_,_,h _ _ eq,ne⟩

/-- A bound on the local register is useful only if the whole view is
mediated by it. Any extra memory or incoming channel must be accounted for. -/
theorem fromRegister (o : ObserverSpec) (k : Nat) (locality : Mediated o)
    (encode : o.Internal → Fin k) (inj : ∀ a b, encode a = encode b → a = b) :
    Fits (total o) k :=
  ⟨fun s => encode (o.inner s),fun a b e => funext (locality a b (inj _ _ e))⟩

def Outnumbered (o : ObserverSpec) : Prop :=
  ∃ n k, AtLeast o.State n ∧ Fits (total o) k ∧ k < n

theorem sizeBoundary : BoundaryAxiom Outnumbered := by
  apply (boundaryIff _).mpr
  rintro o ⟨n,k,pop,cap,lt⟩
  exact capacityGap _ n k pop cap lt

theorem sizeConsequence : ∀ o, Outnumbered o → ¬ GloballyExact (total o) :=
  (singleAxiomIff _).mp sizeBoundary

/-- Sharp all-encoders statement. When k >= n, at least one code
distinguishes every state. It need not be the code actually in use. -/
theorem exactThreshold (n k : Nat) :
    (∀ v : Fin n → Fin k, Residual v) ↔ k < n := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro notSmall
    have h : n ≤ k := Nat.le_of_not_lt notSmall
    let embed : Fin n → Fin k := fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩
    obtain ⟨a,b,eq,ne⟩ := all embed
    have vals := congrArg Fin.val eq
    exact ne (Fin.ext vals)
  · intro small v
    exact capacityGap _ n k ⟨id,fun _ _ e => e⟩ ⟨v,fun _ _ e => e⟩ small

/-- Equal bit capacity need not imply that the deployed mapping succeeds. -/
theorem equalSizeNotEnough :
    Residual (fun _ : Bool => false) ∧ ¬ Residual (id : Bool → Bool) := by
  refine ⟨⟨true,false,rfl,by decide⟩,?_⟩
  rintro ⟨_,_,e,d⟩
  exact d e

end RCC.Embedding.Size

#print axioms RCC.Embedding.Size.capacityGap
#print axioms RCC.Embedding.Size.fromRegister
#print axioms RCC.Embedding.Size.sizeBoundary
#print axioms RCC.Embedding.Size.sizeConsequence
#print axioms RCC.Embedding.Size.exactThreshold
#print axioms RCC.Embedding.Size.equalSizeNotEnough
