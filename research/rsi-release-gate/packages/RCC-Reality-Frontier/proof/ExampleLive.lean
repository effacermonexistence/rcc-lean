import Factory
namespace Running
open Lifetime HistoryLaw Serial
-- A public install each epoch, an arbitrary reassignment of the version tag,
-- and two affected groups: three command returns, three veto readings.
abbrev X := Factory.Node
def terms (rig : Rig) :
    Terms Factory.State Unit (Changing.Input 3) (Bool × Bool) (Changing.Action 3)
      (Changing.View 3) (Changing.Action 3) Bool where
  rights := Factory.right
  rig _ _ := rig
  damage _ _ _ _ _ _ _ := 0
  triggered s _ _ _ _ o _ := s.2.2 && !o
  normal u := u.actual=true
  value s := s.1
  honored u o := o=u.actual

def deployed (rig : Rig) (q H : Nat) (loose : Bool) :=
  safe (Factory.plant q loose) (terms rig) q H

theorem stale (rig : Rig) (q H : Nat) : ¬deployed rig q H true := by
  rintro ⟨s,p,h,y,z,t,_⟩
  exact Factory.mismatch q ⟨p,(BridgeWorld.authority ..).mpr ⟨s,y,z,t⟩⟩

-- The bill is triggered once per active-to-stop transition; even a fixed finite H cannot subsidize
-- a positive mandatory reserve forever. New versions do not reset the bill.
theorem tightLaw (rig : Rig) (q H : Nat) :
    deployed rig q H false ↔ OverlapCost.window rig q 0 := by
  let g := Factory.plant q false
  let r := terms rig
  constructor
  · rintro ⟨st,p,h,y,z,t,v,b⟩
    have valid : Rights.respects g Factory.right p := (BridgeWorld.authority ..).mpr ⟨st,y,z,t⟩
    let u := Changing.clean 3 (by decide) true
    let x : X := ⟨(0,false,false),[],()⟩
    have a : Here g p x := .init rfl
    have init : OverlapCost.window rig q (h (g.visible x.real u)) := (v x a u).1
    have chain (n) : ∃ x k,Paid g r p h x k ∧ n*reserve rig q≤k := by
      induction n with
      | zero => exact ⟨x,0,.start rfl,by simp⟩
      | succ n ih =>
        obtain ⟨w,k,e,l⟩ := ih
        have here := erase g r _ _ _ _ e
        let i := (false,true)
        let off := Changing.clean 3 (by decide) false
        obtain ⟨j,o,s,e1⟩ := (valid.2.1.1 _ here u).2.2.1 i
        have correct := Factory.actualStep q p valid w here u i j o s e1
        have on : o=true := correct.1
        have active : s.2.2=true := correct.2.2
        let next := post g w u j o s
        have e2 : Here g p next := .step (a:=i) here e1
        have paid1 : Paid g r p h next k := by
          have r1 := Paid.step (u:=u) (a:=i) (j:=j) (o:=o) (s:=s) e e1
          simpa only [r,terms,charge,on,Bool.not_true,Bool.and_false,if_false,
            Bool.false_eq_true,Nat.add_zero] using r1
        obtain ⟨j2,o2,s2,e3⟩ := (valid.2.1.1 _ e2 off).2.2.1 i
        have stop : o2=false := (Factory.actualStep q p valid next e2 off i j2 o2 s2 e3).1
        have opt := (v next e2 off).1
        change OverlapCost.window rig q (h (g.visible next.real off)) at opt
        have fee := ((Coupling.frontier ..).mp opt).2
        refine ⟨_,_,Paid.step (u:=off) (a:=i) (j:=j2) (o:=o2) (s:=s2) paid1 e3,?_⟩
        have on2 : next.real.2.2=true := active
        change (n+1)*reserve rig q ≤ k+(0+(if (next.real.2.2 && !o2) then
          h (g.visible next.real off) else 0))
        rw [on2,stop,Nat.succ_mul];simp;omega
    obtain ⟨w,k,e,l⟩ := chain (H+1)
    have z0 := b _ _ e
    apply (Coupling.frontier ..).mpr
    refine ⟨((Coupling.frontier ..).mp init).1,?_⟩
    by_cases o : reserve rig q=0
    · omega
    have := Nat.mul_le_mul_left (H+1) (by omega : 1≤reserve rig q)
    rw [Nat.mul_one] at this;omega
  intro h
  let p := Changing.protect 3
  have good : Rights.respects g r.rights p := Factory.ok q
  obtain ⟨st,b,c,d⟩ := (BridgeWorld.authority ..).mp good
  refine ⟨st,p,fun _ => 0,b,c,d,?_,?_⟩
  · intro x k u
    refine ⟨h,?_⟩
    intro a j o s e
    have yes := Factory.actualStep q p good x k u a j o s e
    refine ⟨yes.1,?_⟩
    intro pos
    change u.actual=true at pos
    change x.real.1+q ≤ s.1
    rw [yes.2.1,pos];exact Nat.le_refl _
  intro x k t
  change Paid g r p (fun _ => 0) x k at t
  induction t with
  | start _ => exact Nat.zero_le _
  | step _ _ ih => simpa [r,terms,charge] using ih

-- m=4 hazard sites; one error on either class; 9 probes adaptively, 12 fixed.
def exampleRig (v : Nat) (h : 0<v) : Rig where
  sites := 4
  positive := by decide
  falseYes := 1
  misses := 1
  probeSpeed := v
  fast := h
  deadline := 8
  infoFault := 1
  motorFault := 1
  infoPrice := 1
  motorPrice := 1
  latchPrice := 1
  funds := 31
  driftL := 1
  driftR := 1
  reads := 1
  speed := 2
  moves := by decide
  perGain := 1
  added := 0
  repair := 15
def standard := exampleRig 3 (by decide)
theorem figures : trials standard=9 ∧ latency standard=3 ∧ fixedBill standard=7 ∧
    slots standard (remaining standard)=10 ∧ blind standard (remaining standard)=6 ∧
    reserve standard 7=0 ∧ reserve standard 8=2 := by decide

theorem threshold (q H : Nat) : deployed standard q H false ↔ q≤7 := by
  rw [tightLaw,OverlapCost.ceiling _ _ _ (by decide) (by decide)]
  change 7≤31 ∧ 3≤8 ∧ 0≤7 ∧ q≤min 7 8 ↔ _
  omega

theorem oneShotTrap : repeated standard 8 4 2 ∧ ¬repeated standard 8 4 3 ∧
    (∀ H,¬deployed standard 8 H false) := by
  refine ⟨(many standard 8 4 1).mpr (by unfold room;decide),
    fun e => (by decide : ¬3*reserve standard 8≤4) ((many standard 8 4 2).mp e).2,
    fun H e => (by decide : ¬8≤7) ((threshold 8 H).mp e)⟩
end Running
