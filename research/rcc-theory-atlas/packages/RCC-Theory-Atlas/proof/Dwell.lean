import SwitchLab
namespace AtlasDwell
open AtlasCoupling AtlasSwitch

-- This is a repair for the explicit A,B example only. Denominators 4
-- per step are carried analytically, and squared denominators are 16^t.
abbrev State := Nat × Nat
def energy (z : State) := z.1*z.1 + z.2*z.2
def mode (b : Bool) := if b then left else right
def stay (b : Bool) (n : Nat) (z : State) := run (fun _ => mode b) z n

theorem twins (x y : Nat) : x*y+y*x≤x*x+y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm];omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm];omega

theorem row (a b x y : Nat) : (a*x+b*y)*(a*x+b*y)≤(a*a+b*b)*(x*x+y*y) := by
  calc
    _ = a*x*(a*x)+(a*y*(b*x)+b*x*(a*y))+b*y*(b*y) := by
        simp only [Nat.mul_add,Nat.add_mul];ac_rfl
    _ ≤ a*x*(a*x)+(a*y*(a*y)+b*x*(b*x))+b*y*(b*y) :=
        Nat.add_le_add_right (Nat.add_le_add_left (twins _ _) _) _
    _ = _ := by simp only [Nat.mul_add,Nat.add_mul];ac_rfl

def lin (a b c d : Nat) (z : State) : State :=
  (a*z.1+b*z.2,c*z.1+d*z.2)
theorem normBound (a b c d : Nat) (z : State) :
    energy (lin a b c d z) ≤ (a*a+b*b+(c*c+d*d))*energy z := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (row a b z.1 z.2) (row c d z.1 z.2)

def costs (z y : State) (time chunks : Nat) :=
  energy y * 16^chunks ≤ 15^chunks * 16^time * energy z
theorem estimate (a b c d n : Nat) (z : State)
    (p : (a*a+b*b+(c*c+d*d))*16 ≤ 15*16^n) :
    costs z (lin a b c d z) n 1 := by
  unfold costs
  simp only [Nat.pow_one]
  calc
    _ ≤ (a*a+b*b+(c*c+d*d))*energy z*16 := Nat.mul_le_mul_right _ (normBound ..)
    _ = (a*a+b*b+(c*c+d*d))*16*energy z := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ p

theorem three (b : Bool) (z : State) : costs z (stay b 3 z) 3 1 := by
  cases b
  · rw [show stay false 3 z=lin 26 15 45 26 z from Prod.ext (by
        simp [stay,run,mode,applyM,right,AtlasMind.DLCA.step,lin];omega) (by
        simp [stay,run,mode,applyM,right,AtlasMind.DLCA.step,lin];omega)]
    exact estimate _ _ _ _ _ _ (by decide)
  rw [show stay true 3 z=lin 26 45 15 26 z from Prod.ext (by
        simp [stay,run,mode,applyM,left,AtlasMind.DLCA.step,lin];omega) (by
        simp [stay,run,mode,applyM,left,AtlasMind.DLCA.step,lin];omega)]
  exact estimate _ _ _ _ _ _ (by decide)

theorem four (b : Bool) (z : State) : costs z (stay b 4 z) 4 1 := by
  cases b
  · rw [show stay false 4 z=lin 97 56 168 97 z from Prod.ext (by
        simp [stay,run,mode,applyM,right,AtlasMind.DLCA.step,lin];omega) (by
        simp [stay,run,mode,applyM,right,AtlasMind.DLCA.step,lin];omega)]
    exact estimate _ _ _ _ _ _ (by decide)
  rw [show stay true 4 z=lin 97 168 56 97 z from Prod.ext (by
        simp [stay,run,mode,applyM,left,AtlasMind.DLCA.step,lin];omega) (by
        simp [stay,run,mode,applyM,left,AtlasMind.DLCA.step,lin];omega)]
  exact estimate _ _ _ _ _ _ (by decide)

theorem five (b : Bool) (z : State) : costs z (stay b 5 z) 5 1 := by
  cases b
  · rw [show stay false 5 z=lin 362 209 627 362 z from Prod.ext (by
        simp [stay,run,mode,applyM,right,AtlasMind.DLCA.step,lin];omega) (by
        simp [stay,run,mode,applyM,right,AtlasMind.DLCA.step,lin];omega)]
    exact estimate _ _ _ _ _ _ (by decide)
  rw [show stay true 5 z=lin 362 627 209 362 z from Prod.ext (by
        simp [stay,run,mode,applyM,left,AtlasMind.DLCA.step,lin];omega) (by
        simp [stay,run,mode,applyM,left,AtlasMind.DLCA.step,lin];omega)]
  exact estimate _ _ _ _ _ _ (by decide)

theorem join {x y z : State} {n m u v : Nat} (a : costs x y n u) (b : costs y z m v) :
    costs x z (n+m) (u+v) := by
  unfold costs at *
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_add]
  calc
    _ = (energy z * 16^v)*16^u := by ac_rfl
    _ ≤ (15^v*16^m*energy y)*16^u := Nat.mul_le_mul_right _ b
    _ = (15^v*16^m)*(energy y*16^u) := by ac_rfl
    _ ≤ (15^v*16^m)*(15^u*16^n*energy x) := Nat.mul_le_mul_left _ a
    _ = _ := by ac_rfl

theorem segment (b : Bool) (z : State) (n : Nat) (h : 3≤n) :
    ∃ j, n≤5*j ∧ costs z (stay b n z) n j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases eq : n=3
    · subst n; exact ⟨1,by decide,three ..⟩
    by_cases e : n=4
    · subst n; exact ⟨1,by decide,four ..⟩
    by_cases q : n=5
    · subst n; exact ⟨1,by decide,five ..⟩
    obtain ⟨j,k,t⟩ := ih (n-3) (by omega) (by omega)
    have u := join t (three b (stay b (n-3) z))
    change costs z (stay b (n-3+3) z) (n-3+3) (j+1) at u
    rw [show n-3+3=n by omega] at u
    exact ⟨j+1,by omega,u⟩

inductive Blocks (k : Nat) : State → State → Nat → Prop where
  | start (x) : Blocks k x x 0
  | append {x y n} (b : Bool) (m : Nat) : Blocks k x y n → k≤m →
    Blocks k x (stay b m y) (n+m)

def certified (k : Nat) := ∀ x y n, Blocks k x y n →
    ∃ j, n≤5*j ∧ costs x y n j

theorem exact (k : Nat) : certified k ↔ 3≤k := by
  constructor
  · intro ok
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨j,_,bound⟩ := ok _ _ _ (.append true 2 (.start (1,2)) (by omega))
    have cmp : 15^j ≤ 16^j := Nat.pow_le_pow_left (by decide) _
    have p : 0<16^j := Nat.pow_pos (by decide)
    change 1285*16^j≤15^j*256*5 at bound
    omega
  intro high x y n h
  induction h with
  | start => exact ⟨0,by decide,by simp [costs]⟩
  | @append y n b m _ l ih =>
    obtain ⟨i,t,u⟩ := ih
    obtain ⟨j,p,q⟩ := segment b y m (Nat.le_trans high l) 
    exact ⟨i+j,by omega,join u q⟩

def twoPair : Nat → State
  | 0 => (7,12)
  | n+1 => stay false 2 (stay true 2 (twoPair n))
theorem twoGrow (n : Nat) :
    7*257^n≤(twoPair n).1 ∧ 12*257^n≤(twoPair n).2 := by
  induction n with
  | zero => decide
  | succ n h =>
    simp only [twoPair,stay,run,mode,if_true,Bool.false_eq_true,if_false,applyM,
      left,right,AtlasMind.DLCA.step,Nat.pow_succ]
    omega
end AtlasDwell
