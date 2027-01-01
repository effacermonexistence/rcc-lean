import SevenCuts
namespace OriginSpine
open Spine Horizon

variable {S V A : Type}

-- No resource channels or liveness obligations. Every problem is an
-- initial input. An arbitrary action relation may have many right answers.
def passive (sig : S → Stream V) (ok : S → Nat → A → Prop)
    (inh : Nonempty S) : Plant S V A Empty Empty where
  seed _ := True
  inhabited := ⟨Classical.choice inh,trivial⟩
  signal := sig
  next s _ _ t := s=t
  legal s n a _ := ok s n a
  pending k := nomatch k
  charge k := nomatch k
  cap k := nomatch k

def plain (S : Type) : Witness S Empty Empty where
  keep _ := True
  credit k := nomatch k
  rank k := nomatch k
  wf k := nomatch k

-- A pointwise relation over possible hidden situations. A whole
-- prefix cell needs a common action; pairwise overlap need not suffice.
theorem cell (sig : S → Stream V) (ok : S → Nat → A → Prop) (inh : Nonempty S) :
    certificate (passive sig ok inh) ↔
      ∀ s, ∃ n a, ∀ t, view (sig t) n=view (sig s) n → ok t n a := by
  constructor
  · rintro ⟨w,h,c⟩ s
    obtain ⟨n,a,u⟩ := c s (h s trivial).1
    exact ⟨n,a,fun t e => ((u t (h t trivial).1 e).2 t rfl).1⟩
  intro h
  refine ⟨plain S,fun _ _ => ⟨trivial,fun c => nomatch c⟩,?_⟩
  intro s _
  obtain ⟨n,a,x⟩ := h s
  exact ⟨n,a,fun t _ e => ⟨⟨t,rfl⟩,fun _ _ =>
    ⟨x t e,trivial,(fun c => nomatch c),(fun k => nomatch k)⟩⟩⟩

def instant [Nonempty S] (v : S → V) (ok : S → A → Prop) :=
  passive (fun s _ => v s) (fun s _ a => ok s a) inferInstance

theorem selector [Nonempty S] [Nonempty A] (v : S → V) (ok : S → A → Prop) :
    certificate (instant v ok) ↔ ∃ f : V → A, ∀ s, ok s (f (v s)) := by
  classical
  rw [instant,cell]
  constructor
  · intro known
    have u (z : V) : ∃ a, ∀ s, v s=z → ok s a := by
      by_cases e : ∃ s, v s=z
      · obtain ⟨s,rfl⟩ := e
        obtain ⟨n,a,b⟩ := known s
        refine ⟨a,?_⟩
        intro t h
        exact b t (by funext; simp [view,h])
      exact ⟨Classical.choice inferInstance,fun s k => False.elim (e ⟨s,k⟩)⟩
    exact ⟨fun z => Classical.choose (u z),fun s => Classical.choose_spec (u _) s rfl⟩
  rintro ⟨f,h⟩ s
  refine ⟨1,f (v s),?_⟩
  intro t e
  have same : v t=v s := congrFun e ⟨0,by decide⟩
  rw [←same];exact h t

theorem foundation [Nonempty S] [Nonempty A] (v : S → V) (ans : S → A) :
    realizable (instant v (fun s a => a=ans s)) ↔
      ∀ x y, v x=v y → ans x=ans y := by
  rw [Spine.exact,selector]
  exact RCC.exactCriterion v ans

-- Cross-check the two original cases, using the original world.
theorem casesFromOrigin :
    RCC.HidesInternal ∧ RCC.HidesExternal ∧
    (∃ f, RCC.UniformlyCorrect RCC.localView RCC.World.publicBit f) ∧
    ¬(∃ f, RCC.UniformlyCorrect RCC.localView RCC.World.hiddenExternal f) :=
  ⟨RCC.partialAccessCanStillBeExact.1,RCC.partialAccessCanStillBeExact.2.1,
   RCC.partialAccessCanStillBeExact.2.2,RCC.hiddenTargetCannotBeGuaranteed⟩

open RCC.REVAS
def choiceOK (u : Trial S A) (s : S) (take : Bool) :=
  (Hazard u s → take=false) ∧ (Gain u s → take=true)

theorem adoption [Nonempty S] (u : Trial S A) (v : S → V) :
    realizable (instant v (choiceOK u)) ↔ FullRepair u v := by
  rw [Spine.exact,selector]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,(safe_iff ..).mpr (fun s g => (h s).1 g),fun s g =>
      (fixed_iff ..).mpr ⟨g,(h s).2 g⟩⟩
  rintro ⟨f,a,b⟩
  exact ⟨f,fun s => ⟨(safe_iff ..).mp a s,fun g => ((fixed_iff ..).mp (b s g)).2⟩⟩

theorem hazard [Nonempty S] (u : Trial S A) (v : S → V) :
    certificate (instant v (choiceOK u)) ↔
      ∀ s z, Gain u s → Hazard u z → v s≠v z := by
  rw [←Spine.exact,adoption,fullRepair_iff]

-- All three two-world subfamilies are solvable. The triple is not.
def allowed (s a : Fin 3) := a≠s
theorem noPairTest :
    (∀ i j : Fin 3, ∃ a, allowed i a ∧ allowed j a) ∧
    ¬realizable (instant (fun _ : Fin 3 => ()) allowed) := by
  constructor
  · intro i j
    unfold allowed
    by_cases a : 0 ≠ i ∧ 0 ≠ j
    · exact ⟨0,a⟩
    by_cases b : 1 ≠ i ∧ 1 ≠ j
    · exact ⟨1,b⟩
    exact ⟨2,by omega,by omega⟩
  rw [Spine.exact,selector]
  rintro ⟨f,h⟩
  exact h (f ()) rfl

end OriginSpine
