import Local
import Moving
import OptimalSuite7
namespace BridgeLive
open LocalControl JointUniversal Drain Drain.Machine
variable {I V S Y : Type}
structure Channel (I V S : Type) where
 read : I → S → V
 link : Node S → I → Bool → Bool → Node S → Prop
 allowed : Node S → I → Bool → Prop
variable (g : Channel I V S)
def child (Q : Belief S) (i : I) (f : V → Bool) (z : Bool) : Belief S :=
 fun u => ∃ w,Q w ∧ g.link w i (f (g.read i w.s)) z u
def live (Q : Belief S) (i : I) (f : V → Bool) :=
 ∀ w,Q w → g.allowed w i (f (g.read i w.s)) ∧ ∃ z u,g.link w i (f (g.read i w.s)) z u
def run (F : Belief S → Prop) : Talk I V → Belief S → Prop
 | .halt,Q => F Q
 | .ask i f k,Q => live g Q i f ∧ ∀ z,run F (k z) (child g Q i f z)
theorem mono (F G : Belief S → Prop) (a : ∀ Q,F Q → G Q) (t : Talk I V) (Q : Belief S) :
 run g F t Q → run g G t Q := by
 induction t generalizing Q with
 | halt => exact a Q
 | ask i f k ih =>
   simp only [run]
   exact fun h => ⟨h.1,fun z => ih z _ (h.2 z)⟩

variable [Nonempty Y] (P : Y → Belief S) (Q : Belief S)
theorem movingTransfer (b : Nat) :
 (∀ (W A O : Type) (M : Machine W A O) (e : S → W),
   (∀ y, pass M e (P y)) → ∃ d, depth d ≤ b ∧ run g (pass M e) d Q) ↔
 (∃ d, depth d ≤ b ∧ run g (cover P) d Q) := by
 let y0 := Classical.choice (inferInstance : Nonempty Y)
 constructor
 · intro h
   obtain ⟨d,hd,k⟩ := h _ _ _ (Compact7.probe P) some (Compact7.oldPass P)
   refine ⟨d,hd,mono g _ _ ?_ d Q k⟩
   exact fun L r => ((Compact7.testIff P (fun _ => L)).mp (fun _ => r)) y0
 · rintro ⟨d,hd,k⟩ W A O M e h
   refine ⟨d,hd,mono g _ _ ?_ d Q k⟩
   exact fun L r => sufficient P (fun _ => L) (fun _ => r) M e h y0

def frozen (v : I → S → V) : Channel I V S where
 read := v
 link w _ x z u := z=x ∧ u=w
 allowed _ _ _ := True
omit [Nonempty Y] in
theorem freeze (v : I → S → V) (b : Nat) :
 (∃ d, depth d ≤ b ∧ run (frozen v) (cover P) d Q) ↔ win P v Q b := by
 induction b generalizing Q with
 | zero =>
   rw [base]
   constructor
   · rintro ⟨d,h,l⟩
     cases d with
     | halt => exact l
     | ask => simp [depth] at h
   · exact fun h => ⟨.halt,Nat.le_refl _,h⟩
 | succ b ih =>
   rw [splitCost]
   have eq (i : I) (f : V → Bool) (z) : child (frozen v) Q i f z = sub v Q i f z := by
     funext u
     apply propext
     constructor
     · rintro ⟨w,a,e,rfl⟩
       exact ⟨a,e.symm⟩
     · rintro ⟨a,e⟩
       exact ⟨u,a,e.symm,rfl⟩
   constructor
   · rintro ⟨d,h,l⟩
     cases d with
     | halt => exact .inl l
     | ask i f k =>
       simp only [depth] at h
       simp only [run,eq] at l
       exact .inr ⟨i,f,fun j => (ih _).mp ⟨k j,by cases j <;> omega,l.2 j⟩⟩
   · rintro (h|⟨i,f,h⟩)
     · exact ⟨.halt,Nat.zero_le _,h⟩
     · have e := fun z => (ih _).mpr (h z)
       let k := fun z => (e z).choose
       have a (z) : depth (k z) ≤ b := (e z).choose_spec.1
       refine ⟨.ask i f k, Nat.succ_le_succ (by have := a false; have := a true; omega),?_⟩
       simp only [run,eq]
       exact ⟨fun w _ => ⟨trivial,_,w,rfl,rfl⟩,fun z => (e z).choose_spec.2⟩
#print axioms movingTransfer
#print axioms freeze
end BridgeLive
