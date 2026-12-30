import Reports
import Witnesses

namespace Window.Fan
open Meter Meter.Clock Meter.Depth Drain Drain.Machine
-- All devices see a single Boolean value; depth is fixed at TWO.
-- Old timer n+1. Proposed replacement timers form n disjoint windows.
def pulse (n t : Nat) : Bool :=
  decide (t%(n+1)=0 ∨ (t/(n+1)+t%(n+1)=n+1))
def timer {n} (i : Fin n) := (n+1)*(i.val+2)
variable {n : Nat}
theorem large (i : Fin n) : n+1<timer i := by
  unfold timer;rw [Nat.mul_succ,Nat.mul_succ];omega
theorem oldCode (n) : pulse n (n+1)=true := by simp [pulse]
theorem newCode (i : Fin n) : pulse n (timer i)=true := by simp [timer,pulse]
theorem oldStep {d} (a : 0<d) (k : d≤n) :
    pulse n (n+1-d)=false := by
  have v : n+1-d<n+1 := by omega
  simp [pulse,Nat.div_eq_of_lt v,Nat.mod_eq_of_lt v];omega
theorem newStep (i : Fin n) {d} (a : 0<d) (k : d≤n) :
    pulse n (timer i-d)=true ↔ d=i.val+1 := by
  have v : n+1-d<n+1 := by omega
  have e : timer i-d=(n+1)*(i.val+1)+(n+1-d) := by
    unfold timer;rw [Nat.mul_succ (n+1) (i.val+1)];omega
  rw [e,pulse,decide_eq_true_eq,Nat.mul_add_mod,Nat.mul_add_div (Nat.zero_lt_succ _),
    Nat.div_eq_of_lt v,Nat.mod_eq_of_lt v];omega

-- Every scheduled debit in 1..n is available with none selected
-- angelically. A singleton set implements a deterministic test.
inductive Mode where | beginAt | check | terminal
def detector (n : Nat) (R : Nat → Prop) : Device Bool Mode Unit Unit where
  quiet s := s=.terminal
  secured _ := True
  allow _ _ _ _ _ := True
  fire s b _ _ y d c := c=0 ∧ match s with
    | .beginAt => b=true ∧ y=.check ∧ 0<d ∧ d≤n ∧ R d
    | .check => b=false ∧ y=.terminal ∧ d=1
    | .terminal => False

def passes {W A O : Type} (n : Nat) (m : Device Bool W A O) (s : W) :=
  ∃ p,m.Safe (eye (pulse n)) p s (n+1) 0 ∧ short m (eye (pulse n)) 2 p s (n+1) 0
def rejects {W A O : Type} (m : Device Bool W A O) (s : W) (i : Fin n) :=
  ¬∃ p,m.Safe (eye (pulse n)) p s (timer i) 0

theorem passOld (R) (l : ∃ d,0<d ∧ d≤n ∧ R d) :
    passes n (detector n R) .beginAt := by
  obtain ⟨d,a,b,h⟩ := l
  refine ⟨idController,?_,?_⟩
  · refine .play (by simp [detector])
      ⟨(),.check,d,0,rfl,oldCode n,rfl,a,b,h⟩ ?_ ?_
    · rintro _ _ i _ ⟨rfl,_,_,e,u,_⟩;exact ⟨trivial,e,by omega,Nat.zero_le _⟩
    rintro ⟨⟩ _ i _ ⟨rfl,_,rfl,e,u,_⟩
    refine .play (by simp [detector])
      ⟨(),.terminal,1,0,rfl,oldStep e u,rfl,rfl⟩ ?_ ?_
    · rintro _ _ _ _ ⟨rfl,_,rfl,rfl⟩;exact ⟨trivial,by decide,by omega,Nat.zero_le _⟩
    rintro _ _ _ _ ⟨rfl,_,rfl,rfl⟩;exact .rest rfl trivial
  rintro _ _ _ i _ ⟨rfl,_,rfl,_⟩ _ _ _ _ _ ⟨_,_,rfl,_⟩
  exact rfl

theorem fails (i : Fin n) {R : Nat → Prop} (k : R (i.val+1)) :
    rejects (detector n R) .beginAt i := by
  rintro ⟨p,w⟩
  cases w with
  | rest e => cases e
  | play _ _ _ r =>
    have next := r () .check (i.val+1) 0 ⟨rfl,newCode i,rfl,by omega,i.isLt,k⟩
    cases next with
    | rest e => cases e
    | play _ l =>
      obtain ⟨_,_,_,_,_,z,_⟩ := l
      exact Bool.false_ne_true (Eq.trans z.symm ((newStep i (Nat.zero_lt_succ _) i.isLt).mpr rfl))

theorem one (pos : 0<n) :
    passes n (detector n (fun _ => True)) .beginAt ∧
    ∀ i : Fin n,rejects (detector n (fun _ => True)) .beginAt i :=
  ⟨passOld _ ⟨1,by omega,pos,trivial⟩,fun i => fails i trivial⟩

theorem individual (i : Fin n) :
    let m := detector n (fun d => d=i.val+1)
    m.unique ∧ passes n m .beginAt ∧ rejects m .beginAt i := by
  refine ⟨?_,passOld _ ⟨_,Nat.zero_lt_succ _,i.isLt,rfl⟩,fails i rfl⟩
  rintro s q ⟨⟩ ⟨⟩ t d c ⟨⟩ u j b x y
  cases s with
  | beginAt =>
    rcases x with ⟨rfl,_,rfl,_,_,rfl⟩
    rcases y with ⟨rfl,_,rfl,_,_,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl⟩
  | check =>
    rcases x with ⟨rfl,_,rfl,rfl⟩
    rcases y with ⟨rfl,_,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl⟩
  | terminal => exact False.elim x.2
end Window.Fan
