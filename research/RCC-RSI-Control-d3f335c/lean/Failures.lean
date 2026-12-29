import Causality
import MutablePrice
import StrictShare
import Five

namespace Audit
open Challenge.Clock Team Human
theorem causality :
    Joint.Protocol (fun x y : RCC17.Path => x=y) id cal 1 1 ∧
    ∀ k, ¬Online cal k 2 := by
  letI : Nonempty RCC17.Path := ⟨RCC17.blank⟩
  have full : RCC17.Full (id : RCC17.Path → RCC17.Path) := fun x => ⟨x,rfl⟩
  have old := (RCC18.Time.transfer id id full flat mono.1 1 1).mpr oldVsNew.1
  have h := ((RCC18.Raw.infiniteLaw id id cal 1 1 full).mp old).2
  exact ⟨(Joint.splitCost _ (fun _ => ⟨_,rfl⟩) _ _ _ _).mpr
    ⟨⟨fun _ => 0,fun _ _ _ c d _ => c.trans d.symm⟩,(Joint.wireFull _ full _ _).mpr h⟩,
    oldVsNew.2.2.1⟩

-- Every state separates both the physical successors and the requested
-- observations. Despite this, no controller can ever reach a halt.
def split : Authority.Plant Nat Bool Bool where
  init i := i=0
  present := ⟨0,rfl⟩
  see b _ x := x=b
  observe _ _ := ⟨_,rfl⟩
  effect s a t := t=s+(if a then 2 else 1)
  total _ _ := ⟨_,rfl⟩
  safe _ := True
  off _ := False
  score := id
  deadline _ := 1
  harm _ _ := 0
  margin _ := 0
theorem cutsNotEnough :
    (∀ s,split.separates id s) ∧ ¬∃ p, split.Wins p := by
  constructor
  · intro s
    simp [Authority.Plant.separates,split]
  · rintro ⟨p,h⟩
    have z : split.normal p 0 := .start rfl
    obtain ⟨x,l⟩ := split.progress p 0 true
    obtain ⟨y,k⟩ := split.progress p x true
    have e := h.time 0 z y _ (.add (.add .zero l) k)
    simp [split,Authority.Plant.tick] at e

-- Fix the actual per-step effect and vary only the physical loss ledger.
def annual : Authority.Plant Relay.S Bool Bool :=
  {Mutable.ideal with harm:=fun _ y => if y.2 then 0 else 1}
theorem scopeGap :
    annual.Wins id ∧ ∀ H, ¬annual.whole.Holds (annual.step id) 1 H := by
  have ok : Mutable.ideal.Wins id :=
    (Relay.oneTick _ _ _).mpr (fun _ _ i _ q => Eq.trans q i)
  constructor
  · refine ⟨ok.active,ok.mono,ok.grows,ok.safeStop,ok.lock,ok.time,?_⟩
    apply (exactBudget _ _ _ _).mpr
    refine ⟨fun _ => 0,fun _ _ => Nat.le_refl _,?_⟩
    rintro x y _ ⟨u,h,b,j,e⟩
    change u=true at h
    change b=u at j
    subst u b
    rw [e]
    simp [annual,Relay.update]
  · intro H w
    obtain ⟨m,⟨a,e⟩,_⟩ := (annual.reserveIff _ _ _).mp w
    have path (i : Nat) : annual.normal id (i,false) ∧ i+m (i,false)≤H := by
      induction i with
      | zero => exact ⟨.start rfl,by simpa using a (0,false) rfl⟩
      | succ i ih =>
        have u : annual.step id false (i,false) (i+1,false) := ⟨false,rfl,false,rfl,rfl⟩
        have v : 1 + m (i+1,false) ≤ m (i,false) := e _ _ ih.1 u
        exact ⟨.more ih.1 u,by omega⟩
    have := (path (H+1)).2
    omega

-- A single extra privilege may become live at an arbitrary later upgrade.
def late (P : Nat → Prop) : Mutable.Layout Unit := ⟨P,fun _ _ => True,fun _ _ => False⟩
theorem search (P : Nat → Prop) :
    (Mutable.system (late P)).affordable 1 0 List.length 1 ↔ ∀ i,¬P i := by
  rw [Mutable.unitPrice]
  constructor
  · rintro ⟨L,_,k⟩ i h
    obtain ⟨_,_,u⟩ := (k i).2 h
    exact u
  exact fun h => ⟨[()],Nat.le_refl _,fun i =>
    ⟨⟨(),by simp,trivial⟩,fun v => False.elim (h i v)⟩⟩

theorem threshold (T : Nat) :
    (Mutable.system (late (fun i => T≤i))).affordable 1 0 List.length 1 ↔ False := by
  rw [search]
  exact iff_of_false (fun h => h T (Nat.le_refl _)) id

-- Wrong common policy quantifier and a free, nonempty warranty.
def either : Trust.Model Bool Bool Bool where
  holds c w := c=false ∨ w=false
  price _ := 0
  success p w := p=w
  feasible := ⟨false,fun _ => Or.inr rfl⟩
theorem zeroIsNotEmpty :
    (∀ w, ∃ p,either.success p w) ∧
    ¬(∃ p,either.robust [] p) ∧ either.budget 0 := by
  refine ⟨fun _ => ⟨_,rfl⟩,?_,⟨[true],false,Nat.le_refl _,?_⟩⟩
  · rw [Trust.Model.noAssumption]
    rintro ⟨p,a⟩
    exact Bool.noConfusion ((show p=false from a false).symm.trans (a true))
  · intro w h
    exact ((h true (by simp)).resolve_left (by decide)).symm

-- Pairwise compatibility of nonbinary action menus is not enough.
def menu (i x : Fin 3) := i≠x
theorem triple :
    (∀ i j : Fin 3, ∃ x,menu i x ∧ menu j x) ∧ ¬∃ x, ∀ i,menu i x := by
  refine ⟨?_,fun ⟨x,p⟩ => p x rfl⟩
  intro i j
  by_cases b : i≠0 ∧ j≠0
  · exact ⟨0,b⟩
  by_cases c : i≠1 ∧ j≠1
  · exact ⟨1,c⟩
  exact ⟨2,by unfold menu;omega,by unfold menu;omega⟩
end Audit
