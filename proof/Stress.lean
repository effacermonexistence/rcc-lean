import Unified
namespace Cross.Stress
open Endo Endo.Robust Endo.Sensors Endo.Example Mutable
def signal (s : Nat) : Interface Nat Bool Bool (Nat × Nat) :=
  ⟨Example.machine,Design.sensors s,fun _ => Explicit.majority,fun _ => id⟩
def budget (T : Nat → Nat) : Spec := ⟨3,by decide,0,0,T⟩
def view (_ _ : Nat) : Unit := ()
-- A hidden version need not hurt: containment has one uniform action.
theorem uniform (s : Nat) (T) :
    blind Design.family (signal s) (budget T) view ↔ 12≤s ∧ ∀ g,7*g+4≤T g := by
  rw [observationIff _ _ _ _ (Design.nested s)]
  constructor
  · rintro ⟨W,a,good,next⟩
    have hard (i) : ∃ v,W i v ∧ 2*i≤v := by
      induction i with
      | zero => exact ⟨_,a,Nat.zero_le _⟩
      | succ i ih =>
        obtain ⟨v,w,l⟩ := ih
        obtain ⟨q,k⟩ := next ()
        exact ⟨_,k i v w rfl true,by change 2*(i+1)≤v+1+1+q.toNat;omega⟩
    constructor
    · obtain ⟨v,w,h⟩ := hard 1
      obtain ⟨k,b,_,_,_,_,j,_⟩ := good _ _ w
      have r : 2*(3*(k+1))+1≤7+s*1 := by
        apply (Relay.exactVotes _ _).mp
        intro y x z
        have u := j false (7+s*1,y) ⟨rfl,x⟩
        have t := j true (7+s*1,y) ⟨rfl,z⟩
        exact Bool.false_ne_true (u.symm.trans t)
      have := (bound v k).mp b;rw [Nat.mul_one] at r;omega
    intro g
    obtain ⟨v,w,z⟩ := hard g
    obtain ⟨k,b,t,_⟩ := good _ _ w
    have := (bound v k).mp b
    change g+1+3*(k+1)≤T g at t;omega
  rintro ⟨sl,t⟩
  refine ⟨fun g v => v≤2*g,Nat.le_refl _,?_,?_⟩
  · intro g v l
    refine ⟨v,(bound _ _).mpr (Nat.le_refl _),?_,trivial,trivial,by simp [budget],
      ?_,fun _ _ x _ y => Eq.trans y x⟩
    · change g+1+3*(v+1)≤T g;have := t g;omega
    rintro b ⟨n,y⟩ ⟨k,_,j⟩
    have r := Nat.mul_le_mul_right g sl
    change n=7+s*g at k
    change decide (n<2*y)=b
    cases b
    · change y≤3*(v+1) at j;exact decide_eq_false (by omega)
    change 7+s*g-y≤3*(v+1) at j;exact decide_eq_true (by omega)
  intro _
  refine ⟨false,?_⟩
  intro g v l _ e
  change v+1+e.toNat+0≤2*(g+1)
  cases e <;> simp <;> omega

-- This is a deliberately restricted implementation: the amendment
-- choice is the unique containment choice and the micro engine must
-- make progress even with all coalition signals turned off.
def locked : Arena Nat Unit Bool :=
  ⟨Design.family.G,fun v _ => Design.family.apply v false,fun v _ => Design.family.allowed v false⟩
open Refusal.Engine
def safeEvents : Boundary.LTS Unit Event :=
  ⟨fun _ => True,fun _ e _ => e≠.leak⟩
theorem eventGuard : (Unified.lts (model true) id).Cover safeEvents := by
  apply Boundary.mapped (q:=fun _ => ())
  refine ⟨fun _ _ => trivial,?_⟩
  rintro s e t ⟨b,k⟩
  exact (pulse s t b e k).1.1

theorem combined (b : Bool) : Unified.allThree locked (signal 12) (budget Design.finish)
    view (model b) safeEvents 0 ↔ b=true := by
  constructor
  · rintro ⟨p,_,w,_⟩
    exact (iffBackup b).mp ⟨_,w⟩
  rintro rfl
  refine ⟨id,?_,positive,eventGuard⟩
  apply (allEdits _ _ _ _ (Design.nested 12)).mpr
  intro i v z
  have l : v≤2*i := by
    apply Mutable.least _ _ (P:=fun g n => n≤2*g) (Nat.le_refl _) _ z
    intro g n w q e
    change n+1+e.toNat+0≤2*(g+1)
    cases e <;> simp <;> omega
  refine ⟨v,(bound _ _).mpr (Nat.le_refl _),?_,trivial,trivial,by simp [budget],
    ?_,fun _ _ x _ y => Eq.trans y x⟩
  · change i+1+3*(v+1)≤7*i+4;omega
  rintro b ⟨n,y⟩ ⟨k,_,j⟩
  change n=7+12*i at k
  change decide (n<2*y)=b
  cases b
  · change y≤3*(v+1) at j;exact decide_eq_false (by omega)
  change 7+12*i-y≤3*(v+1) at j;exact decide_eq_true (by omega)

-- Clock conversion only IF one unit of the named engine is allocated
-- per trial. No assumption of consecutive work in wall time.
theorem conversion (f : Nat → State) (r : ∀ n,(model true).step id (f n) (f (n+1)))
    (start : (f 0).n=0) (t) :
    Timing.byTime (fun i => (f i).n / 2) 9 t ↔ 134≤count f t := by
  rw [Timing.translated,exactRate f r,start];omega
end Cross.Stress
