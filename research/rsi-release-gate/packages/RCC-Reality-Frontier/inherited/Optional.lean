import Controller
import BridgeLive
import Unbounded
import Adaptive

namespace Dialogue
open Adaptive LocalControl JointUniversal Drain Drain.Machine
variable {S X : Type}
-- A single public address, with a singleton local value. Either transmitted
-- bit is selectable; arbitrary error, cost and physical state transitions.
abbrev Link (S : Type) := BridgeLive.Channel Unit Unit S
def advance (g : Link S) : Step (Node S) Bool :=
  ⟨fun x b => g.allowed x () b, fun x b o y => g.link x () b o y⟩
def ready (g : Link S) (P : Bool → Belief S) (k : Nat) (Q : Belief S) :=
  ∃ t,depth t≤k ∧ BridgeLive.run g (cover P) t Q
def transfer (g : Link S) (P : Bool → Belief S) (k : Nat) (Q : Belief S) :=
  ∀ (W A O : Type) (M : Machine W A O) (e : S → W),
    (∀ y,pass M e (P y)) → ∃ d,depth d≤k ∧ BridgeLive.run g (pass M e) d Q

theorem link (g : Link S) (P : Bool → Belief S) (k : Nat) (Q : Belief S) :
    transfer g P k Q ↔ ready g P k Q := BridgeLive.movingTransfer g P Q k
theorem start (g : Link S) (P : Bool → Belief S) : ready g P 0 = cover P := by
  funext Q
  apply propext
  constructor
  · rintro ⟨t,u,v⟩
    cases t with
    | halt => exact v
    | ask => simp [depth] at u
  exact fun h => ⟨.halt, Nat.le_refl _, h⟩

theorem unfoldStep (g : Link S) (P : Bool → Belief S) (k : Nat) (Q : Belief S) :
    ready g P (k+1) Q ↔ cover P Q ∨
    tries (advance g) (ready g P k) false Q ∨ tries (advance g) (ready g P k) true Q := by
  have e : (∃ a,tries (advance g) (ready g P k) a Q) ↔
      tries (advance g) (ready g P k) false Q ∨ tries (advance g) (ready g P k) true Q := by
    constructor
    · rintro ⟨a,v⟩;cases a
      · exact Or.inl v
      exact Or.inr v
    exact fun h => h.elim (fun u => ⟨false,u⟩) (fun u => ⟨true,u⟩)
  rw [←e]
  constructor
  · rintro ⟨t,h,s⟩
    cases t with
    | halt => exact Or.inl s
    | ask i f p =>
      cases i
      have eq : ∀ u : Unit,u=() := fun _ => rfl
      have m : f = (fun _ => f ()) := funext (fun u => congrArg f (eq u))
      rw [m] at s
      rw [depth] at h
      rw [BridgeLive.run] at s
      exact Or.inr ⟨f (),s.1,fun o => ⟨p o,by cases o <;> omega,s.2 o⟩⟩
  rintro (h|⟨a,u,v⟩)
  · exact ⟨.halt,Nat.zero_le _,h⟩
  let t := fun z => Classical.choose (v z)
  have j (z) : depth (t z)≤k := (Classical.choose_spec (v z)).1
  refine ⟨.ask () (fun _ => a) t,?_,u,fun z => (Classical.choose_spec (v z)).2⟩
  rw [depth];have := j false;have := j true;omega

theorem either {P R : (X → Prop) → Prop} {n m : Nat} (p : Core P n) (q : Core R m) :
    Core (fun A => P A ∨ R A) (n+m) := by
  intro A h
  obtain ⟨l,s,a,u⟩ := p A (fun x => h (.inl x))
  obtain ⟨r,t,b,v⟩ := q A (fun x => h (.inr x))
  refine ⟨l++r,by rw [List.length_append];omega,?_,?_⟩
  · exact fun x e => (List.mem_append.mp e).elim (a x) (b x)
  exact fun B c z => z.elim (u B (fun x e => c x (List.mem_append.mpr (.inl e))))
    (v B (fun x e => c x (List.mem_append.mpr (.inr e))))

theorem atom (R : X → Prop) : Core (fun A => ∀ x,A x → R x) 1 := by
  classical
  intro A h
  have u : ∃ x,A x ∧ ¬R x := Classical.byContradiction (fun e =>
    h (fun x a => Classical.byContradiction (fun t => e ⟨x,a,t⟩)))
  obtain ⟨x,a,e⟩ := u
  exact ⟨[x],Nat.le_refl _,by simp [a],fun B b p => e (p x (b x (by simp)))⟩

theorem last (P : Bool → Belief S) : Core (cover P) 2 := by
  have eq : cover P = fun A => (∀ x,A x → Enough P false x) ∨ (∀ x,A x → Enough P true x) := by
    funext A
    apply propext
    constructor
    · rintro ⟨y,h⟩;cases y
      · exact Or.inl h
      exact Or.inr h
    exact fun h => h.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
  rw [eq];exact either (atom _) (atom _)

def width (k : Nat) := 2*(2^(k+1)-1)
theorem upper (g : Link S) (P : Bool → Belief S) (k : Nat) :
    Core (ready g P k) (width k) := by
  induction k with
  | zero => rw [start];exact last P
  | succ k ih =>
    have b : 0<width k := by
      have e : 0<2^k := Nat.pow_pos (by decide)
      unfold width;rw [Nat.pow_succ];omega
    have t : width (k+1)=2+(width k+width k) := by
      have p : 0<2^(k+1) := Nat.pow_pos (by decide)
      unfold width;rw [Nat.pow_succ 2 (k+1)];omega
    have e := either (last P) (either (one (advance g) b ih false) (one (advance g) b ih true))
    rw [t]
    simpa only [Core,unfoldStep] using e

theorem universalUpper (g : Link S) (P : Bool → Belief S) (k : Nat) :
    Core (transfer g P k) (width k) := by
  rw [show transfer g P k = ready g P k from funext fun x => propext (link _ _ _ x)]
  exact upper g P k
end Dialogue
