import SwitchLab
import Fit
import Motion
import Projection
import Cosmos

/- RCC §3–4, §14. Definition of this interpretation: an observer's
   full available view is a map. Forced answer does not mean forced error.
   The frame can be lossy and sufficient for a given action at once. -/
namespace AtlasRead
open AtlasCosmos
theorem exactTask {X V : Type} [Nonempty X] (p : X → V) (goal : X → Bool) :
    Spine.realizable (OriginSpine.instant p (fun x a => a=goal x)) ↔ Retains p goal := by
  rw [OriginSpine.foundation,hypothesis_criterion]

theorem cannotInfer {X V : Type} (p : X → V) (a b : X)
    (same : p a=p b) (diff : a≠b) :
    ∃ t : X → Bool, ¬Retains p t :=
  RCC.someTaskCannotBeGuaranteed p a b same diff

-- A synthesized feature of an existing view adds no resolving power.
theorem derived {X V U A : Type} (p : X → V) (f : V → U) (t : X → A) :
    Retains (joint p (f ∘ p)) t ↔ Retains p t := by
  constructor
  · intro h
    have base : Retains p (joint p (f ∘ p)) := ⟨fun v => (v,f v),fun _ => rfl⟩
    exact retains_trans base h
  exact fun h => retains_trans (joint_retains p (f ∘ p)).1 h

theorem stableOutput {X V Y : Type} (p : X → V) (f : V → Y) (x y : X)
    (h : p x=p y) : f (p x)=f (p y) := congrArg f h

-- Different observer interfaces need not differ on every scene.
def eyeA (s : Bool × Bool) := s.1
def eyeB (s : Bool × Bool) := s.2
theorem localAgreement :
    eyeA ≠ eyeB ∧ (∃ x, eyeA x=eyeB x) ∧
    (∃ x y, eyeA x=eyeA y ∧ eyeB x≠eyeB y) ∧
    (∃ x y, eyeB x=eyeB y ∧ eyeA x≠eyeA y) := by
  exact ⟨fun h => Bool.false_ne_true (congrFun h (false,true)),
    ⟨(true,true),rfl⟩,⟨(false,false),(false,true),rfl,by decide⟩,
    ⟨(false,false),(true,false),rfl,by decide⟩⟩

theorem jointResolves (t : Bool × Bool → Bool) :
    Retains (joint eyeA eyeB) t := ⟨t,fun _ => rfl⟩

-- OIL + OUFT + the control criterion: the same joint frame is
-- sufficient for one task and inadequate for a different task.
theorem taskShift :
    Spine.realizable (OriginSpine.instant (joint firstView secondView)
      (fun x a => a=(firstView x == secondView x))) ∧
    ¬Spine.realizable (OriginSpine.instant (joint firstView secondView)
      (fun x a => a=backstage x)) :=
  ⟨(exactTask ..).mpr agreement_readable,
    fun h => joint_blind_spot ((exactTask ..).mp h)⟩

-- Four finite proxies as in the original audit: two hidden features,
-- no full decoder, and a mandatory answer. A constant trajectory on a
-- visible task need not drift or err. No subjective state is postulated.
def four {X V : Type} (p : X → V) (i e : X → Bool) (output : V → Option Bool) :=
  (∃ a b, p a=p b ∧ i a≠i b) ∧ (∃ a b, p a=p b ∧ e a≠e b) ∧
  (¬∃ d : V → X, ∀ s, d (p s)=s) ∧ ∀ s, output (p s) ≠ none

theorem counter :
    four RCC.localView RCC.World.hiddenInternal RCC.World.hiddenExternal some ∧
    (∀ s : RCC.World, some (RCC.localView s)=some s.publicBit) ∧
    (∀ (s : RCC.World) (n : Nat), (fun _ : Nat => RCC.localView s) n=RCC.localView s) ∧
    ¬Retains RCC.localView RCC.World.hiddenExternal := by
  obtain ⟨i,e,_⟩ := RCC.partialAccessCanStillBeExact
  obtain ⟨x,y,a,_,b⟩ := i
  obtain ⟨v,w,c,_,d⟩ := e
  refine ⟨⟨⟨x,y,a,b⟩,⟨v,w,c,d⟩,?_,fun _ => by simp⟩,
    fun _ => rfl,fun _ _ => rfl,RCC.hiddenTargetCannotBeGuaranteed⟩
  rintro ⟨read,h⟩
  exact b (congrArg RCC.World.hiddenInternal
    ((h x).symm.trans ((congrArg read a).trans (h y))))

open AtlasMind.ISEI
-- An identity cue need only determine the observable behavior, not
-- the hidden state. The complete profile trace is an alternate view.
def trace {S A : Type} (step : S → A → S) (profile : S → Profile) (s : S) :=
  fun xs => profile (replay step s xs)
theorem identity {S A O : Type} [Nonempty S] (step : S → A → S)
    (profile : S → Profile) (cue : S → O) (pick : O → S)
    (r : ∀ o, cue (pick o)=o) :
    (∃ restart, restored step profile cue restart) ↔
      Spine.realizable (OriginSpine.instant cue (fun s v => v=trace step profile s)) := by
  haveI : Nonempty Profile := ⟨profileA⟩
  rw [reboot_iff step profile cue pick r, OriginSpine.foundation]
  exact ⟨fun h s t g => funext (h s t g),fun h s t g => congrFun (h s t g)⟩

-- A full reset cannot preserve two behaviors with different future traces
-- if it is the only signal available on restart.
theorem erasure {S A P C R D : Type} (eng : Engine S P C R D)
    (c : C) (r : R) (root : S) (blank : ∀ p, eng.H p r=root)
    (step : S → A → S) (profile : S → Profile) (x y : S)
    (ne : trace step profile x ≠ trace step profile y) :
    ¬∃ reboot, restored step profile (AtlasCosmos.reset eng c r) reboot := by
  rintro ⟨b,h⟩
  have eq : AtlasCosmos.reset eng c r x = AtlasCosmos.reset eng c r y :=
    (blank _).trans (blank _).symm
  exact ne (funext (necessary h x y eq))
end AtlasRead
