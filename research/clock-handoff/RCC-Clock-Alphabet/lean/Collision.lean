import CutMemory
namespace Window.Ternary
open Meter Meter.Clock Coupled
variable {n : Nat}

-- One changed parameter defeats the old controlled comparison.
theorem collision (i : Fin n) (e : i.val+1<n) :
    Good (eye (read n)) (Reset.pool n) (Fan.timer i) 0 := by
  have w : Reset.pool n (i.val+2) 0 := ⟨by omega,by omega,rfl⟩
  have z := Fan.large i
  refine fromPair _ ⟨_,_,_,_,w,w,Nat.le_refl _,⟨by omega,?_⟩,Nat.le_refl _,fun _ _ => rfl⟩
  intro d b
  rw [tick (by omega) (by omega),code i (by omega)]
  by_cases y : d=i.val+1
  · rw [if_pos y,show i.val+2-d=1 by omega,decide_eq_false (by omega : n+1-d≠1)]
    rfl
  rw [if_neg y,decide_eq_false (by omega : i.val+2-d≠1),decide_eq_false (by omega : n+1-d≠1)]

-- Keep all harms at zero. Reserve a third symbol only for
-- earlier single-coordinate flips on the candidate words.
def sensor (n x : Nat) : Option Bool :=
  if x≤n+1 ∨ x%(n+1)=0 then some (read n x)
  else if Fan.pulse n x ∧ x%(n+1)≠1 then none else some (read n x)

theorem regular (p : 0<n) {x} (a : x≤n+1) :
    sensor n x=some (decide (x=1)) := by
  simp [sensor,a,tick p a]

theorem signal (i : Fin n) {d} (a : d≤n) :
    sensor n (Fan.timer i-d)=
    (if d=i.val+1 then (if d=n then some false else none)
     else some (decide (n+1-d=1))) := by
  have w := Fan.large i
  have j := i.isLt
  have g : Fan.timer i-d>n+1 := by
    unfold Fan.timer;rw [Nat.mul_succ (n+1) (i.val+1),Nat.mul_succ];omega
  unfold sensor
  rw [code i a]
  by_cases b : d=0
  · subst d;simp [Fan.timer]
  have m : (Fan.timer i-d)%(n+1)=n+1-d := by
    have x : Fan.timer i-d=(n+1)*(i.val+1)+(n+1-d) := by
      unfold Fan.timer;rw [Nat.mul_succ (n+1) (i.val+1)];omega
    rw [x,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  rw [m,if_neg (by omega)]
  simp only [Fan.newStep i (by omega : 0<d) a]
  by_cases y : d=i.val+1
  · by_cases z : d=n
    · simp [y,show n+1-d=1 by omega,show i.val+1=n by omega];omega
    rw [if_pos ⟨y,by omega⟩,if_pos y,if_neg z]
  simp [y]
theorem diff (i : Fin n) {d} (l : d≤n) :
    sensor n (n+1-d) = sensor n (Fan.timer i-d) ↔ d≠i.val+1 := by
  have := i.isLt
  rw [regular (by omega) (by omega),signal i l]
  by_cases b : d=i.val+1
  · by_cases g : d=n
    · rw [if_pos b,if_pos g,show n+1-d=1 by omega]
      simp [b]
    simp [b,g,show i.val+1≠n by omega]
  simp [b]

theorem genuine (i : Fin n) :
    ¬Good (eye (sensor n)) (Reset.pool n) (Fan.timer i) 0 := by
  intro y
  have g := Cap.every _ _ _ _ y n
  rcases (allCuts _ _ _ _ _).mp ((Window.exact _ _ _ _ _).mp g) with e|w
  · obtain ⟨_,b,_⟩ := e;omega
  obtain ⟨u,a,v,b,⟨l,r,_⟩,_,_,_,_,_,z⟩ :=
    w ((List.range n).map Nat.succ) (by simp)
  have p := Nat.zero_lt_of_lt i.isLt
  let d := min (i.val+1) (u-1)
  have m := (z d (List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨d-1,List.mem_range.mpr (by omega),by omega⟩)) (by omega)).1
  rw [regular p (by omega),signal i (by omega)] at m
  by_cases s : d=i.val+1
  · rw [if_pos s] at m
    split at m
    · rw [show u-d=1 by omega] at m;contradiction
    contradiction
  rw [if_neg s,show u-d=1 by omega,decide_eq_false (by omega : n+1-d≠1)] at m
  contradiction

theorem blackout (p : 0<n) {d} (r : d≤n) :
    sensor n (Fan.timer (⟨n-1,by omega⟩ : Fin n)-d)=some false := by
  rw [signal _ r]
  simp only [Nat.sub_add_cancel p]
  by_cases s : d=n
  · simp [s]
  rw [if_neg s,decide_eq_false (by omega : n+1-d≠1)]
end Window.Ternary
