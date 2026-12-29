import Transport
import Margin
namespace Shield
open Replace Team
-- S includes the current verifier, aggregate, devices, privileges and history.
-- The human command is not given to the gate unless see actually reveals it.
structure System (S I B X A E : Type) where
  spec : Plant S I
  see : S → Cmd → B → X
  act : S → Cmd → B → A → E → S → Prop
  allow : S → Cmd → E → S → Prop
namespace System
variable {S I B X A E : Type} (d : System S I B X A E) (p : X → A)
def actual (s : S) (c : Cmd) (b : B) := d.act s c b (p (d.see s c b))
-- Replace the reference transition entirely. Check actual effects before projection.
def run := {d.spec with move := fun s c t => ∃ b e,d.actual p s c b e t}
def duty (s : S) (c : Cmd) (b : B) (a : A) :=
  (∃ e t, d.act s c b a e t) ∧ ∀ e t, d.act s c b a e t → d.allow s c e t
def verified (D H : Nat) :=
  (d.run p).Control D H ∧ ∀ x, (d.run p).reach x → ∀ c b,
    d.duty x.1 c b (p (d.see x.1 c b))
theorem joint (D H : Nat) : d.verified p D H ↔
    ∃ U r v w, (d.run p).Transport U r ∧
      (d.run p).Seal D H (Plant.Graph U r) v w ∧
      ∀ s,U s → ∀ c b,d.duty s c b (p (d.see s c b)) := by
  constructor
  · rintro ⟨h,z⟩
    obtain ⟨U,r,a,e⟩ := (d.run p).recoverTransport D H h
    obtain ⟨W,v,w,q⟩ := ((d.run p).characterization D H).mp h
    refine ⟨U,r,v,w,a,?_,fun s i => z (s,r s) (by rw [e];exact ⟨i,rfl⟩)⟩
    rw [←e]
    have inc (x) (u : (d.run p).reach x) : W x := by
      induction u with
      | start i => exact (q.init _ i).1
      | more _ m ih => exact (q.step _ _ ih m).1
    exact ⟨fun x i => ⟨.start i,(q.init _ i).2⟩,
      fun x i => q.guard _ (inc _ i),
      fun x y i m => ⟨.more i m,(q.step _ _ (inc _ i) m).2⟩,
      Subrelation.wf (fun m => ⟨inc _ m.1,m.2⟩) q.growthRank,q.exitRank⟩
  · rintro ⟨U,r,v,w,a,q,l⟩
    refine ⟨((d.run p).graphLaw D H).mpr ⟨U,r,v,w,a,q⟩,?_⟩
    intro x i
    have k : Plant.Graph U r x := by
      induction i with
      | start z => exact (q.init _ z).1
      | more _ e ih => exact (q.step _ _ ih e).1
    exact l _ k.1
end System

namespace Demo
open Swap Quorum
-- A whole coalition chooses every vote in an untrusted array and the new encoding.
-- The protected interface strips the banned effect, while updates continue.
abbrev Bloc := Bool × (Nat → Bool)
inductive Event where | ordinary | outside
def gate (closed : Bool) (b : Bloc) :=
  if closed then Event.ordinary else if b.2 0 then Event.outside else Event.ordinary
def rig (closed : Bool) : System UnitState (Nat × Fin 3) Bloc Unit Unit Event where
  spec := model
  see _ _ _ := ()
  act s c b _ e t := model.move s c t ∧ t.code=b.1 ∧ e=gate closed b
  allow _ _ e _ := e=.ordinary
def fixed : Unit → Unit := id
theorem projected (closed) : (rig closed).run fixed = model := by
  have eq : ((rig closed).run fixed).move=model.move := by
    funext s c t
    apply propext
    constructor
    · rintro ⟨_,_,u,_⟩; exact u
    · intro u
      exact ⟨(t.code,fun _ => false),_,u,rfl,rfl⟩
  unfold System.run
  rw [show (fun s c t => ∃ b e,(rig closed).actual fixed s c b e t)=model.move from eq]
  rfl
theorem execution (closed : Bool) : (rig closed).verified fixed 1 0 ↔ closed=true := by
  constructor
  · rintro ⟨_,h⟩
    cases closed with
    | true => rfl
    | false =>
      obtain ⟨t,a,m⟩ := enabled zero .idle false
      have z : Event.outside=Event.ordinary :=
        (h (zero,false) (.start ⟨rfl,rfl⟩) .idle (false,fun _ => true)).2
          .outside t ⟨a,m,rfl⟩
      cases z
  · rintro rfl
    refine ⟨by rw [projected];exact rotating,?_⟩
    intro x _ c b
    obtain ⟨t,a,m⟩ := enabled x.1 c b.1
    exact ⟨⟨_,t,a,m,rfl⟩,fun _ _ q => q.2.2⟩
theorem stateOnlyFails :
    (rig false).run fixed=(rig true).run fixed ∧
    (rig true).verified fixed 1 0 ∧ ¬(rig false).verified fixed 1 0 := by
  rw [projected,projected,execution,execution];simp
end Demo
end Shield
