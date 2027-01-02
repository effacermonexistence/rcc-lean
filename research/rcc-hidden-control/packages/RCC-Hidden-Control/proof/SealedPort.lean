import Information
namespace Port
-- A model of exclusive mediation. All externally visible effects of a step,
-- including any side output independent of the core message, belong in O.
variable {S I A O : Type}
abbrev Driver (S I A O : Type) := S → I → A → O × S
abbrev Contract (S I A O : Type) := S → I → A → O × S → Prop
abbrev Core (H S I A : Type) := H → S → I → A × H
variable (E : Driver S I A O) (G : Contract S I A O) (s : S)

-- The controller evaluates hidden proposals; it cannot see H.
inductive Run {H : Type} (M : Core H S I A) (h₀ : H) : S → H → Prop where
  | start : Run M h₀ s h₀
  | next {x h} (i : I) (earlier : Run M h₀ x h) :
      Run M h₀ (E x i (M h x i).1).2 (M h x i).2

def allCores :=
  ∀ (H : Type) (M : Core H S I A) (h₀ x h), Run E s M h₀ x h →
    ∀ i, G x i (M h x i).1 (E x i (M h x i).1)

def invariant (X : S → Prop) :=
  X s ∧ ∀ x, X x → ∀ i a, G x i a (E x i a) ∧ X (E x i a).2

inductive Possible : S → Prop where
  | start : Possible s
  | next {x} (i : I) (a : A) (earlier : Possible x) : Possible (E x i a).2

-- A single fixed transition program with a list as secret state is enough
-- to witness every bad finite prefix. It ignores the state and input.
def tape (fallback : A) : Core (List A) S I A :=
  fun h _ _ => match h with
    | [] => (fallback,[])
    | a::t => (a,t)

theorem scripted {x} (v : Possible E s x) (fallback : A) (tail : List A) :
    ∃ seed, Run E s (tape fallback) seed x tail := by
  induction v generalizing tail with
  | start => exact ⟨tail,.start⟩
  | next i a _ ih =>
    obtain ⟨k,t⟩ := ih (a::tail)
    exact ⟨k,.next i t⟩

theorem outside {H : Type} {M : Core H S I A} {h₀ x h} (e : Run E s M h₀ x h) :
    Possible E s x := by
  induction e with
  | start => exact .start
  | next i _ ih => exact .next i _ ih

theorem closureIff :
    allCores E G s ↔ ∃ X, invariant E G s X := by
  constructor
  · intro ok
    refine ⟨Possible E s,.start,?_⟩
    intro x t i a
    obtain ⟨seed,r⟩ := scripted E s t a [a]
    exact ⟨ok _ _ _ _ _ r i,.next i a t⟩
  rintro ⟨X,k,f⟩ H M seed x h r i
  have v : X x := by
    induction r with
    | start => exact k
    | next j _ ih => exact (f _ ih j _).2
  exact (f _ v i _).1

theorem falsifierIff :
    (¬allCores E G s) ↔ ∃ x i a, Possible E s x ∧ ¬G x i a (E x i a) := by
  classical
  constructor
  · intro bad
    apply Classical.byContradiction
    intro q
    exact bad ((closureIff ..).mpr ⟨Possible E s,.start,fun x e i a =>
      ⟨Classical.byContradiction (fun k => q ⟨x,i,a,e,k⟩),.next i a e⟩⟩)
  rintro ⟨x,i,a,t,f⟩ h
  obtain ⟨_,r⟩ := scripted E s t a [a]
  exact f (h _ _ _ _ _ r i)

-- Arbitrarily long but finite secret tapes suffice; a fixed test cap does not.
theorem tapesIff : allCores E G s ↔ ∀ (a : A) (seed : List A) x h,
    Run E s (tape a) seed x h → ∀ i,
      G x i (tape a h x i).1 (E x i (tape a h x i).1) := by
  constructor
  · exact fun u a => u _ (tape a)
  intro h
  apply Classical.byContradiction
  intro k
  obtain ⟨x,i,a,t,f⟩ := (falsifierIff E G s).mp k
  obtain ⟨_,r⟩ := scripted E s t a [a]
  exact f (h a _ _ _ r i)
end Port
