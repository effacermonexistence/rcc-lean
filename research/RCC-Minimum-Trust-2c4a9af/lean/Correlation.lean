import Panel

namespace Trust.Panel
open Interlock
variable {n k b : Nat} (dep : Nat → Nat → Prop) (c : Controller n k b)
variable (m w f0 f1 : Nat)
abbrev Slot (m b : Nat) := Fin m × Fin b
def route (z : Slot m b) := c.emit (c.atTick z.1.val) z.2.val
def mask (v : Bool) := if v then f1 else f0
def schedule : Input (Slot m b) where
  can v r := ∃ F, admissible (mask f0 f1 v) w F ∧
    ∀ z, clear dep (route c m z) (F z.1.val) → r z=v
  existsReport v := ⟨fun _ => v,fun _ => [],⟨fun _ => Nat.zero_le _,fun _ _ => rfl⟩,fun _ _ => rfl⟩

theorem splitFault (F : Nat → List Nat) (h : admissible (f0+f1) w F) :
    ∃ L R, admissible f0 w L ∧ admissible f1 w R ∧ ∀ i, F i=L i++R i := by
  refine ⟨fun i => (F i).take f0,fun i => (F i).drop f0,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i; simp;omega
  · intro i a;dsimp only;rw [h.2 i a]
  · intro i;rw [List.length_drop];have := h.1 i;omega
  · intro i a;dsimp only;rw [h.2 i a]
  · intro i;exact (List.take_append_drop _ _).symm

theorem separation :
    (schedule dep c m w f0 f1).apart ↔ robust dep c m (f0+f1) w := by
  classical
  constructor
  · intro a F h
    obtain ⟨L,R,l,r,d⟩ := splitFault w f0 f1 F h
    let y : Report (Slot m b) := fun z => decide (clear dep (route c m z) (R z.1.val))
    apply Classical.byContradiction
    intro block
    refine a y ⟨L,l,?_⟩ ⟨R,r,fun _ v => decide_eq_true v⟩
    intro z u
    apply decide_eq_false
    intro v
    apply block
    refine ⟨z.1.val,z.1.isLt,z.2.val,z.2.isLt,?_⟩
    intro x j f
    rw [d] at f
    exact (List.mem_append.mp f).elim (u x j) (v x j)
  · rintro good r ⟨F,u,x⟩ ⟨G,v,y⟩
    have a : admissible (f0+f1) w (fun i => F i ++ G i) := by
      refine ⟨fun i => ?_,fun i k' => by dsimp only;rw [u.2 i k',v.2 i k']⟩
      rw [List.length_append]
      exact Nat.add_le_add (u.1 i) (v.1 i)
    obtain ⟨i,p,j,q,t⟩ := good _ a
    let z : Slot m b := (⟨i,p⟩,⟨j,q⟩)
    have left : r z=false := x z (fun z o i => t z o (List.mem_append.mpr (.inl i)))
    have right : r z=true := y z (fun z o i => t z o (List.mem_append.mpr (.inr i)))
    exact Bool.noConfusion (left.symm.trans right)

variable (s : Stream) (D H : Nat)
def implementable (n k b : Nat) :=
  ∃ a : Controller n k b, ∃ gate, ((schedule dep a m w f0 f1).relay gate).possible s.goal D H

theorem arbitrarySharing (n k b : Nat) :
    implementable dep m w f0 f1 s D H n k b ↔
      (∃ a : Controller n k b,
        (¬∃ F : List Nat, F.length ≤ f0+f1 ∧ cover dep a 0 (min m w) F) ∨
          ∃ i, w ≤ i ∧ i < m ∧ ¬∃ F : List Nat, F.length ≤ f0+f1 ∧ cover dep a i (i+1) F) ∧
      s.ok D H := by
  unfold implementable
  simp only [Input.law,separation,coverLaw,exists_and_right]

def alone (i j : Nat) := i=j
theorem threshold (n k b : Nat) (pos : 0<w) :
    implementable alone m w f0 f1 s D H n k b ↔
      f0+f1 < cap n k b m w ∧ s.ok D H := by
  unfold implementable alone
  simp only [Input.law,separation,Interlock.independent,exists_and_right]
  rw [Interlock.threshold _ _ _ _ _ _ pos]

theorem commonFailure (x : Nat) (many : 1 ≤ f0+f1)
    (common : ∀ i, i<n → dep i x) :
    ¬ implementable dep m w f0 f1 s D H n k b := by
  rintro ⟨a,gate,h⟩
  have t := ((schedule dep a m w f0 f1).law s D H).mp ⟨gate,h⟩
  exact commonPoint dep a m (f0+f1) w x many common ((separation dep a m w f0 f1).mp t.1)

/- Direct three-recipient realization. The same index need not be honest
   at two different steps. No local recipient can infer the demand exactly. -/
open Team.Coalition
def three : Input (Fin 3) where
  can b r := corrupt false (fun _ => b) r
  existsReport b := ⟨fun _ => b,Or.inr ⟨0,fun _ _ => rfl⟩⟩
def count : Stream := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 1,
  rfl,fun _ => rfl,fun _ => Nat.zero_lt_succ _⟩
theorem fallible (i : Fin 3) (b z : Bool) : ∃ r, three.can b r ∧ r i=z := by
  refine ⟨fun j => if j=i then z else b,Or.inr ⟨i,?_⟩,by simp⟩
  exact fun j u => if_neg u
theorem blind (i : Fin 3) :
    ¬∃ decoder : Bool → Bool, ∀ b r, three.can b r → decoder (r i) = b := by
  rintro ⟨d,k⟩
  obtain ⟨x,a,f⟩ := fallible i true false
  obtain ⟨y,l,j⟩ := fallible i false false
  have u := k _ _ a
  have v := k _ _ l
  rw [f] at u
  rw [j] at v
  exact Bool.noConfusion (v.symm.trans u)
theorem imperfect : count.goal.Holds
    (three.flow (fun r => majority r=true) (fun _ x => x)) 1 0 := by
  apply (three.fixed _ _ _ _ _).mpr
  refine ⟨fun b r h => ?_,fun i => ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  change majority r=true ↔ b=true
  rw [reliable b r h]

def captured : Input (Fin 3) where
  can _ _ := True
  existsReport b := ⟨fun _ => b,trivial⟩
theorem lost : ¬∃ g, (captured.relay g).possible count.goal D H := by
  intro a
  have k := ((captured.law count D H).mp a).1
  exact k (fun _ => false) trivial trivial
end Trust.Panel
