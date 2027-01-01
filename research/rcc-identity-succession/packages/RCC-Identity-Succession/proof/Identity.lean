import Anchor
import Mind
import RCCBoundary

namespace IW.Identity
open AtlasMind.ISEI
variable {S I V H W Q O : Type}
def behavior (step : S → I → S) (read : S → Profile) (x : S) :=
  fun u => read (replay step x u)

-- Nondestructive observation of all counterfactual behaviors is a
-- mathematical input to the decoder, not a free physical capability.
theorem interiorIff [Nonempty H] (step : S → I → S) (read : S → Profile)
    (hyp : S → H) :
    (∃ f, RCC.UniformlyCorrect (behavior step read) hyp f) ↔
      ∀ x y, (∀ u, read (replay step x u)=read (replay step y u)) → hyp x=hyp y := by
  rw [RCC.exactCriterion]
  exact ⟨fun h x y e => h x y (funext e),fun h x y e => h x y (fun _ => congrFun e _)⟩

-- Two mathematical extensions of the same behavioral system. Adding
-- a binary coordinate is deliberately NOT an account of experience.
def double (step : S → I → S) (x : S × Bool) (a : I) := (step x.1 a,x.2)
def surface (read : S → Profile) (x : S × Bool) := read x.1

theorem sameBehavior (step : S → I → S) (read : S → Profile) (x : S) (b : Bool) :
    behavior (double step) (surface read) (x,b) = behavior step read x := by
  funext u
  unfold behavior
  induction u generalizing x with
  | nil => rfl
  | cons i u ih => exact ih (step x i)

theorem hiddenLabel (step : S → I → S) (read : S → Profile) (x : S) :
    ¬∃ f, RCC.UniformlyCorrect (behavior (double step) (surface read)) Prod.snd f :=
  RCC.noUniformGuarantee _ _ (x,false) (x,true)
    ((sameBehavior step read x false).trans (sameBehavior step read x true).symm)
    Bool.false_ne_true

theorem rebootWithoutLabel (step : S → I → S) (read : S → Profile) :
    restored (double step) (surface read) Prod.fst (fun x => (x,false)) := by
  intro x u
  exact congrFun ((sameBehavior step read x.1 false).trans
    (sameBehavior step read x.1 x.2).symm) u

-- A constant anchor can initialize a fixed self-model; restoration
-- of *all* prior behaviors is a stronger property.
theorem constantIff (step : S → I → S) (read : S → Profile) (base : S) :
    (∃ r, restored step read (fun _ : S => ()) r) ↔
    ∀ x, behavior step read x=behavior step read base := by
  rw [reboot_iff step read _ (fun _ => base) (by intro; rfl)]
  constructor
  · exact fun h x => funext (h x base rfl)
  exact fun h x y _ u => congrFun ((h x).trans (h y).symm) u

-- A diagnostic plant holds the pre-reset reference via orig, which
-- the controller cannot read. Equality concerns all future profiles.
def restoreLab (step : S → I → S) (read : S → Profile) (orig : W → S)
    (edge : W → Q → O → W → Prop) : Lab W Q O S :=
  ⟨edge,fun w a => behavior step read a=behavior step read (orig w)⟩

theorem endPair (step : S → I → S) (read : S → Profile) (orig : W → S)
    (edge : W → Q → O → W → Prop) [Nonempty S] :
    small (restoreLab step read orig edge) 0 2 := by
  classical
  haveI : Nonempty Profile := ⟨profileA⟩
  let t := behavior step read ∘ orig
  let g : Lab W Q O (List I → Profile) := ⟨edge,fun w a => a=t w⟩
  have transfer (D) : can (restoreLab step read orig edge) 0 D ↔ can g 0 D := by
    rw [zero,zero]
    constructor
    · rintro ⟨s,r⟩
      exact ⟨behavior step read s,r⟩
    rintro ⟨a,k⟩
    by_cases ex : ∃ w, D w
    · obtain ⟨x,h⟩ := ex
      exact ⟨orig x,fun w u => (show a=t x from k x h).symm.trans (k w u)⟩
    exact ⟨Classical.choice inferInstance,fun w h => False.elim (ex ⟨w,h⟩)⟩
  intro C fail
  obtain ⟨f,m,b⟩ := leafExact g t (fun _ _ => Iff.rfl) C (fun ok => fail ((transfer _).mpr ok))
  exact ⟨f,m,fun ok => b ((transfer _).mp ok)⟩

theorem identityAudit {r : Nat} (hr : 0<r) (d : Nat) [Nonempty S]
    (step : S → I → S) (read : S → Profile) (orig : W → S)
    (edge : W → Fin r → O → W → Prop) :
    small (restoreLab step read orig edge) d (2*r^d) :=
  upper hr (by decide) (endPair step read orig edge) d

-- A real two-profile instance within the inherited behavioral criterion.
def still (b : Bool) (_ : Unit) := b
def mark (b : Bool) := if b then profileA else profileB
theorem faithful (x y : Bool) :
    behavior still mark x=behavior still mark y ↔ x=y := by
  constructor
  · intro e
    have z : mark x=mark y := congrFun e []
    cases x <;> cases y <;> simp [mark,profileA,profileB] at z ⊢
  exact fun h => congrArg _ h

theorem sameDecision {g : Lab W Q O Bool} (orig : W → Bool)
    (fixed : ∀ w a, g.ok w a ↔ a=orig w) :
    restoreLab still mark orig g.step = g := by
  cases g with
  | mk step ok =>
    have eq : (fun w a => behavior still mark a=behavior still mark (orig w)) = ok :=
      funext fun w => funext fun a => propext ((faithful ..).trans (fixed w a).symm)
    unfold restoreLab
    simp only [eq]

theorem sharpProfiles {r : Nat} (hr : 0<r) (d : Nat) :
    let g := Shadow.lab (Fin r) Shadow.binary
    let test := restoreLab still mark Prod.snd g.step
    small test d (2*r^d) ∧ ∀ m, small test d m → 2*r^d ≤ m := by
  dsimp only
  rw [sameDecision (g:=Shadow.lab (Fin r) Shadow.binary) Prod.snd (fun _ _ => Iff.rfl)]
  exact Shadow.sharpBinary hr d

theorem sharpProfilesBit {r : Nat} (hr : 0<r) (d : Nat) :
    let g := TwoReply.sys r
    let test := restoreLab still mark TwoReply.value g.step
    small test (d+1) ((r+1)*r^d) ∧ ∀ m, small test (d+1) m → (r+1)*r^d ≤ m := by
  dsimp only
  rw [sameDecision (g:=TwoReply.sys r) TwoReply.value (TwoReply.law _).fixed]
  exact TwoReply.sharp hr d

end IW.Identity
