import Spine
namespace SevenCuts
open Spine Horizon

/- Seven deletion tests for this presentation. A single missing clause
   is waived. Nothing else about the tested plant or its goal changes. -/
inductive Part where
  | seed | share | respond | legal | close | credit | descent
  deriving DecidableEq, Repr
variable {S V A K C : Type}

def relax (d : Plant S V A K C) (off : Option Part) :=
  ∃ w : Witness S K C,
    (∀ s, d.seed s → (off=some .seed ∨ w.keep s) ∧
      (off=some .credit ∨ ∀ c, w.credit c s≤d.cap c)) ∧
    ∀ x, w.keep x → ∃ n a, ∀ s, w.keep s →
      (if off=some .share then s=x else view (d.signal s) n=view (d.signal x) n) →
      (off=some .respond ∨ ∃ t, d.next s n a t) ∧
      ∀ t, d.next s n a t →
        (off=some .legal ∨ d.legal s n a t) ∧
        (off=some .close ∨ w.keep t) ∧
        (off=some .credit ∨ ∀ c, d.charge c s t+w.credit c t≤w.credit c s) ∧
        (off=some .descent ∨ ∀ k, d.pending k s t → w.rank k t s)

theorem intact (d : Plant S V A K C) : relax d none ↔ certificate d := by
  simp [relax,certificate,init,Spine.common,valid]

-- Each row is a genuine plant with one or two possible initial states.
-- The action and state have only two values; the observation is constant.
def exampleOf (p : Part) : Plant Bool Unit Bool Unit Unit where
  seed s := s=false ∨ p=.share
  inhabited := ⟨false,.inl rfl⟩
  signal _ _ := ()
  next s _ _ t := p≠.respond ∧ t=(if p=.close then true else s)
  legal s _ a _ := p≠.seed ∧ p≠.legal ∧ (p=.share → a=s) ∧ (p=.close → s=false)
  pending _ _ _ := p=.descent
  charge _ _ _ := if p=.credit then 1 else 0
  cap _ := 0

def sample (p : Part) : Witness Bool Unit Unit where
  keep s := p≠.seed ∧ (s=false ∨ p=.share)
  credit _ _ := 0
  rank _ _ _ := False
  wf _ := (Moving.wfIff _).mpr (by rintro ⟨f,h⟩;exact h 0)

theorem admitsWithout (p : Part) : relax (exampleOf p) (some p) := by
  refine ⟨sample p,?_,?_⟩
  · intro s h
    cases p <;> simp [exampleOf,sample] at * <;> simp_all
  intro x h
  refine ⟨0,x,?_⟩
  intro s k eq
  cases p <;> simp [exampleOf,sample] at h k eq ⊢ <;> simp_all

theorem failsIntact (p : Part) : ¬certificate (exampleOf p) := by
  rintro ⟨w,start,ok⟩
  have a := start false (.inl rfl)
  obtain ⟨n,b,h⟩ := ok false a.1
  obtain ⟨⟨y,e⟩,step⟩ := h false a.1 rfl
  obtain ⟨permit,yes,money,move⟩ := step y e
  have law := permit
  change p≠.seed ∧ p≠.legal ∧ (p=.share → b=false) ∧ (p=.close → false=false) at law
  have edge : p≠.respond ∧ y=(if p=.close then true else false) := e
  cases p with
  | seed => exact law.1 rfl
  | legal => exact law.2.1 rfl
  | respond => exact edge.1 rfl
  | share =>
    have other := (start true (.inr rfl)).1
    obtain ⟨⟨t,u⟩,c⟩ := h true other rfl
    have v : b=true := (c t u).1.2.2.1 rfl
    exact Bool.false_ne_true ((law.2.2.1 rfl).symm.trans v)
  | close =>
    have gy : y=true := edge.2
    subst y
    obtain ⟨_,_,v⟩ := ok true yes
    obtain ⟨⟨t,j⟩,c⟩ := v true yes rfl
    exact Bool.noConfusion ((c t j).1.2.2.2 rfl)
  | credit =>
    have v : y=false := edge.2
    have q : 1+w.credit () y≤w.credit () false := money ()
    rw [v] at q;omega
  | descent =>
    have v : y=false := edge.2
    subst y
    exact (Moving.wfIff _).mp (w.wf ()) ⟨fun _ => false,fun _ => move () rfl⟩

theorem irredundant (p : Part) :
    relax (exampleOf p) (some p) ∧ ¬realizable (exampleOf p) :=
  ⟨admitsWithout p,fun h => failsIntact p (necessity _ h)⟩
end SevenCuts
