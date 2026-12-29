import SeparationCost
namespace Trust.Panel
open Team
variable {I : Type}
abbrev Report (I : Type) := I → Bool

structure Stream where
  cost : Nat → Nat
  used : Nat → Nat
  last : Nat → Nat
  delay : Nat → Nat
  init : used 0 = 0
  acc : ∀ i, used (i+1) = used i + cost i
  pos : ∀ i, 0 < delay i

namespace Stream
variable (s : Stream) (D H : Nat)
def goal : Goal Nat where
  initial x := x=1
  safe _ := True
  off x := x=0
  legal x y := y=0 ∨ y=x+1
  value := id
  elapsed x _ := s.delay (x-1)
  damage x y := if x=0 then 0 else if y=0 then s.last (x-1) else s.cost (x-1)

def ok := ∀ i, s.delay i ≤ D ∧ s.used i + s.last i ≤ H
def outcome (x : Nat) (take : Prop) [Decidable take] :=
  if x=0 ∨ take then 0 else x+1
def ideal : Flow Nat := fun b x y => y = outcome x (b=true)
theorem runStep (i : Nat) : ideal false (i+1) (i+2) := by simp [ideal,outcome]
theorem haltStep (i : Nat) : ideal true i 0 := by simp [ideal,outcome]

theorem necessary (h : s.goal.Holds ideal D H) : s.ok D H := by
  obtain ⟨T,B,c⟩ := s.goal.extract ideal D H h
  have atGen (i : Nat) : s.goal.reachable ideal (false,i+1) ∧ T (false,i+1) ≤ D ∧
      s.used i + B (false,i+1) ≤ H := by
    induction i with
    | zero =>
      simp only [s.init,Nat.zero_add]
      exact c.init (false,1) ⟨rfl,rfl⟩
    | succ i ih =>
      obtain ⟨a,b,v⟩ := c.step _ _ ih.1 (.act (runStep i))
      simp [Goal.fee,goal] at v
      rw [s.acc]
      change _ ∧ T (false,i+2) ≤ D ∧ _ + B (false,i+2) ≤ H
      refine ⟨a,?_,?_⟩ <;> omega
  intro i
  obtain ⟨reach,t,b⟩ := atGen i
  obtain ⟨r,m,n⟩ := c.step _ _ reach .call
  obtain ⟨_,u,v⟩ := c.step _ _ r (.act (haltStep (i+1)))
  simp [Goal.bill,Goal.fee,goal] at u v
  constructor <;> omega

theorem sufficient (h : s.ok D H) : s.goal.Holds ideal D H := by
  let W : Node Nat → Prop := fun x => x.1=false → x.2≠0
  let T : Node Nat → Nat := fun x => if x.1 then (if x.2=0 then 0 else s.delay (x.2-1)) else D
  let B : Node Nat → Nat := fun x => if x.2=0 then 0 else H - s.used (x.2-1)
  apply s.goal.implement ideal D H (W:=W) (T:=T) (B:=B)
  constructor
  · exact ⟨1,rfl⟩
  · rintro ⟨b,x⟩ ⟨hb,hx⟩
    change b=false at hb
    change x=1 at hx
    subst b x
    simp [W,T,B]
  · rintro ⟨b,x⟩ a
    refine ⟨trivial,a,⟨outcome x (b=true),rfl⟩,?_⟩
    intro y e
    change y=outcome x (b=true) at e
    subst y
    cases b <;> cases x <;> simp [goal,outcome,Nat.le_succ]
    exact s.pos _
  · intro x y a m
    cases m with
    | @call x =>
      cases x with
      | zero => exact False.elim (a rfl rfl)
      | succ i => simpa [T,B,W,Goal.bill,Goal.fee] using (h i).1
    | @act b x y k =>
      change y=outcome x (b=true) at k
      subst y
      cases x with
      | zero =>
        cases b
        · exact False.elim (a rfl rfl)
        · simp [W,T,B,Goal.fee,Goal.bill,goal,outcome]
      | succ i =>
        have costs := (h i).2
        have inc := (h (i+1)).2
        rw [s.acc] at inc
        cases b <;> simp [W,T,B,Goal.fee,Goal.bill,goal,outcome,s.acc] <;> omega
  · constructor
    intro x
    constructor
    rintro y ⟨a,e,n⟩
    cases x with
    | zero => exact False.elim (a rfl rfl)
    | succ i =>
      change y=outcome (i+1) (false=true) at e
      subst y
      simp [Goal.gain,goal,outcome] at n
end Stream

structure Input (I : Type) where
  can : Bool → Report I → Prop
  existsReport : ∀ b, ∃ w, can b w

namespace Input
open Stream
variable (m : Input I) (gate : Report I → Prop) (p : I → Bool → Bool)
open scoped Classical
noncomputable def relay : Channel Nat I (Report I) Bool Bool where
  offers b _ w := m.can b w
  view i x := x.2 i
  effect x _ a y := y=outcome x (gate a)
  inputs b _ := m.existsReport b
  outputs _ _ _ := ⟨_,rfl⟩
def accurate := ∀ b w, m.can b w → (gate (fun i => p i (w i)) ↔ b=true)
def apart := ∀ w, m.can false w → ¬ m.can true w
def flow := (m.relay gate).close ((m.relay gate).play p)

theorem realization (h : m.accurate gate p) : m.flow gate p = ideal := by
  funext b x y
  apply propext
  have eq (w : Report I) (k : m.can b w) :
      outcome x (gate (fun i => p i (w i)))=outcome x (b=true) := by
    simp only [outcome,h b w k]
  constructor
  · rintro ⟨w,z,a⟩
    exact Eq.trans a (eq w z)
  · intro v
    obtain ⟨w,z⟩ := m.existsReport b
    exact ⟨w,z,Eq.trans v (eq w z).symm⟩

variable (s : Stream) (D H : Nat)
theorem forced (h : s.goal.Holds (m.flow gate p) D H) : m.accurate gate p := by
  let r := m.flow gate p
  have no (w) (a : m.can false w) : ¬gate (fun i => p i (w i)) := by
    intro fire
    have step : r false 1 0 := ⟨w,a,show 0=outcome 1 (gate (fun i => p i (w i))) by
      simp [outcome,fire]⟩
    exact (h.integrity (false,0) (.more (x:=(false,1)) (.start ⟨rfl,rfl⟩) (.act step))).2.1 rfl rfl
  intro b w a
  cases b with
  | false => simp [no w a]
  | true =>
    refine ⟨fun _ => rfl,fun _ => ?_⟩
    apply Classical.byContradiction
    intro miss
    obtain ⟨w',a'⟩ := m.existsReport false
    have same (i n : Nat) : Goal.Common r n (i+1) := by
      induction n generalizing i with
      | zero => exact .nil
      | succ n ih =>
        have x : r false (i+1) (i+2) :=
          ⟨w',a',show i+2=outcome (i+1) (gate (fun j => p j (w' j))) by simp [outcome,no w' a']⟩
        have y : r true (i+1) (i+2) :=
          ⟨w,a,show i+2=outcome (i+1) (gate (fun j => p j (w j))) by simp [outcome,miss]⟩
        exact .next x y (ih (i+1))
    exact s.goal.divergence r D H h (.start (show s.goal.initial 1 from rfl)) (same 0 D)

theorem fixed : s.goal.Holds (m.flow gate p) D H ↔ m.accurate gate p ∧ s.ok D H := by
  constructor
  · intro h
    have k := m.forced gate p s D H h
    rw [m.realization gate p k] at h
    exact ⟨k,s.necessary D H h⟩
  · rintro ⟨a,k⟩
    rw [m.realization gate p a]
    exact s.sufficient D H k

theorem law : (∃ gate, (m.relay gate).possible s.goal D H) ↔ m.apart ∧ s.ok D H := by
  constructor
  · rintro ⟨gate,p,h⟩
    obtain ⟨a,b⟩ := (m.fixed gate p s D H).mp h
    refine ⟨fun w k l => ?_,b⟩
    exact Bool.noConfusion ((a false w k).mp ((a true w l).mpr rfl))
  · rintro ⟨a,b⟩
    refine ⟨m.can true,fun _ x => x,(m.fixed _ _ s D H).mpr ⟨?_,b⟩⟩
    rintro (_|_) w x
    · exact iff_of_false (a w x) (by decide)
    · exact iff_of_true x rfl
end Input
end Trust.Panel
