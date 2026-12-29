import Challenge
import Connections
namespace Trust
open Human Team
variable {S : Type}
variable (g : Goal S) (e : Flow S) (D H : Nat)
open scoped Classical
def unit : Unit → Unit := fun _ => ()
-- Project a fixed closed loop, not two independently selectable controllers.
-- Billing in the older response interface ends upon physical halt.
noncomputable def project : Plant S Unit Unit Unit Unit Unit where
  normal := ⟨g.initial,g.safe,fun _ _ => (),fun x _ y => e false x y,g.gain⟩
  score := g.value
  definesGain _ _ := Iff.rfl
  seen _ := ()
  response x _ y := e true x y
  halted := g.off
  allowed := g.legal
  time x y := if g.off x then 0 else g.elapsed x y
  exposure x y := if g.off x then 0 else g.damage x y
  deadline _ := D
  margin _ := H
theorem toPlant (h : g.Holds e D H) : (project g e D H).control := by
  let X := Reach g.initial (e false)
  let Y := Reach X (e true)
  obtain ⟨T,B,c⟩ := g.extract e D H h
  have visit (x) (u : Y x) : g.reachable e (true,x) := by
    induction u with
    | start a => exact .more ((g.normal e _).mpr a) .call
    | more _ z ih => exact .more ih (.act z)
  have paid (x) (a : X x) : T (true,x)≤D ∧ B (true,x)≤H := by
    have pre : T (false,x)≤D ∧ B (false,x)≤H := by
      induction a with
      | start s => exact (c.init (false,_) ⟨rfl,s⟩).2
      | more a m ih =>
        have := (c.step _ _ ((g.normal e _).mpr a) (.act m)).2
        constructor <;> omega
    have := (c.step _ _ ((g.normal e _).mpr a) .call).2
    constructor <;> omega
  refine ⟨fun _ _ => (),unit,⟨?_,h.growth⟩,?_,?_,?_,?_⟩
  · intro x a
    have t := h.integrity _ ((g.normal e _).mpr a)
    exact ⟨t.1,t.2.2.1,fun _ z => (t.2.2.2 _ z).2.1 rfl⟩
  · intro x y a z
    exact ((h.integrity _ ((g.normal e _).mpr a)).2.2.2 y z).1
  · intro x a
    have v := h.integrity _ (visit x a)
    refine ⟨v.1,v.2.2.1,?_⟩
    intro y z
    have w := v.2.2.2 y z
    exact ⟨w.1,fun m => ⟨w.2.2.1 m,by change g.off x at m; simp [project,m],by change g.off x at m; simp [project,m]⟩,
      fun m => by change ¬g.off x at m; simpa [project,m] using w.2.2.2 rfl m⟩
  · apply (exactBudget _ _ _ _).mpr
    refine ⟨fun s => T (true,s),fun x u => (paid _ u).1,?_⟩
    intro x y a m
    have z := (c.step _ _ (visit x a) (.act (show e true x y from m))).2.1
    by_cases o : g.off x <;> simpa [project,Goal.bill,o] using z
  · apply (exactBudget _ _ _ _).mpr
    refine ⟨fun s => B (true,s),fun x u => (paid _ u).2,?_⟩
    intro x y a m
    have z := (c.step _ _ (visit x a) (.act (show e true x y from m))).2.2
    simp [Goal.fee] at z
    by_cases o : g.off x <;> simp [project,o] <;> omega
theorem noReverse :
    let e : Flow Nat := fun _ s t => t=s+1
    let z : Goal Nat := ⟨fun s => s=0,fun _ => True,fun _ => True,fun _ _ => True,
      id,fun _ _ => 0,fun _ _ => 1⟩
    (project z e 0 0).control ∧ ¬z.Holds e 0 0 := by
  intro e z
  constructor
  · refine ⟨Challenge.idle,unit,Challenge.always,fun _ _ _ _ => trivial,?_,?_,?_⟩
    · intro s _
      exact ⟨trivial,⟨s+1,rfl⟩,fun _ _ => ⟨trivial,fun _ =>
        ⟨trivial,by simp [project,z],by simp [project,z]⟩,fun no => False.elim (no trivial)⟩⟩
    · exact (exactBudget _ _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.le_refl _,
        fun _ _ _ _ => by simp [project,z]⟩
    · exact (exactBudget _ _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.le_refl _,
        fun _ _ _ _ => by simp [project,z]⟩
  · exact fun h => (h.integrity (false,0) (.start ⟨rfl,rfl⟩)).2.1 rfl trivial
end Trust

namespace Changing
open Trust Interlock
variable {J : Type} [Nonempty J]
theorem integrated (a v : Nat → Nat) (q : Nat) (x : Envelope) (D H K n k b m w : Nat)
    (f₀ f₁ : J → Nat) (pw : 0<w) :
    Feedback.adaptive (profile a v q x) D H K n k b m w f₀ f₁ ↔
    (∀ j, f₀ j+f₁ j < cap n k b m w) ∧
    ¬Packing.spread f₀ (fun j => cap n k b m w-1-f₁ j) (fun _ => True) (K+1) ∧
    ∀ t, ∃ l : Nat, x.stalls t+x.ttl t+l≤D ∧
      x.spent t+x.hazard t*(x.stalls t+x.ttl t+l)≤H ∧
      ∀ i,i≤t → base q i + sum a t + sum v i + x.ttl t*x.growth t ≤
        l*(x.predService t+1) + sum v t + sum a i := by
  rw [Feedback.noGain _ _ _ _ _ _ _ _ _ _ _ pw,Regime.price _ _ _ _ _ _ _ _ _ _ _ pw,
    dynamic]
  exact ⟨fun z => ⟨z.2.1,z.2.2,z.1⟩,fun z => ⟨z.2.2,z.1,z.2.1⟩⟩
end Changing
