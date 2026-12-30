import MatchedClock
namespace Window.Coupled
open Meter Meter.Clock Portfolio Common
variable {n : Nat}

def read (n x : Nat) :=
  if x%(n+1)=0 then false else Fan.pulse n x != decide (x%(n+1)=1)
def old (n u a : Nat) := 2≤u ∧ u≤n+1 ∧ a=(if u=n+1 then 0 else 1)

theorem tick (p : 0<n) {x} (h : x≤n+1) :
    read n x = decide (x=1) := by
  by_cases b : x=n+1
  · subst x;simp [read,show n≠0 by omega]
  by_cases e : x=0
  · subst x;simp [read]
  have d : x<n+1 := by omega
  simp [read,Fan.pulse,Nat.mod_eq_of_lt d,Nat.div_eq_of_lt d,e,b]

theorem code (i : Fin n) {d} (l : d≤n) :
    read n (Fan.timer i-d) =
    (if d=i.val+1 then !(decide (n+1-d=1)) else decide (n+1-d=1)) := by
  by_cases b : d=0
  · subst d;have := i.isLt;simp [read,Fan.timer,show n≠0 by omega]
  have x : Fan.timer i-d=(n+1)*(i.val+1)+(n+1-d) := by
    unfold Fan.timer;rw [Nat.mul_succ (n+1) (i.val+1)];omega
  have m : (Fan.timer i-d)%(n+1)=n+1-d := by
    rw [x,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  unfold read
  rw [m,if_neg (by omega)]
  have y := Fan.newStep i (by omega : 0<d) l
  cases z : Fan.pulse n (Fan.timer i-d) <;> simp [← y,z]

theorem diff (i : Fin n) {d} (l : d≤n) :
    read n (n+1-d) = read n (Fan.timer i-d) ↔ d≠i.val+1 := by
  rw [tick (Nat.zero_lt_of_lt i.isLt) (by omega),code i l]
  split <;> simp_all

theorem mask (i : Fin n) (L) :
    indist (read n) (n+1) (Fan.timer i) L ↔ i.val+1∉L := by
  constructor
  · intro v a
    exact (diff i i.isLt).mp (v _ (List.mem_cons_of_mem _ a) (by omega)) rfl
  intro b d z h
  exact (diff i (by omega)).mpr (by rintro rfl;exact b ((List.mem_cons.mp z).resolve_left (by omega)))

theorem blackout (p : 0<n) {d} (r : d≤n) :
    read n (Fan.timer (⟨n-1,by omega⟩ : Fin n)-d)=false := by
  rw [code _ r]
  simp only [Nat.sub_add_cancel p]
  split <;> simp_all <;> omega
theorem genuine (i : Fin n) :
    ¬Good (eye (read n)) (old n) (Fan.timer i) 0 := by
  intro y
  have g := Cap.every _ _ _ _ y n
  rcases (allCuts _ _ _ _ _).mp ((Window.exact _ _ _ _ _).mp g) with e|w
  · obtain ⟨_,b,_⟩ := e;omega
  obtain ⟨u,a,v,b,⟨l,r,_⟩,⟨_,_,h⟩,_,_,_,q,z⟩ :=
    w ((List.range n).map Nat.succ) (by simp)
  have j : v=n+1 := by split at h <;> omega
  subst v
  have p := Nat.zero_lt_of_lt i.isLt
  let d := min (i.val+1) (u-1)
  have m := z d (List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨d-1,List.mem_range.mpr (by omega),by omega⟩)) (by omega)
  have t := (diff i (by omega)).mp m.2
  have b₁ := m.1.trans m.2.symm
  rw [tick p (by omega),tick p (by omega)] at b₁
  simp only [decide_eq_decide] at b₁
  omega

theorem forces (p : 0<n) (k : Nat) (w :
    ¬inherits (read n) (old n) (Fan.timer (⟨n-1,by omega⟩ : Fin n)) 0 k) : n≤k := by
  obtain ⟨_,L,q,b⟩ := (threshold _ _ _ _ _).mp w
  have s : ∀ i,i∈List.range n → i∈L.map (fun j => j-1) := by
    intro i e
    have g := List.mem_range.mp e
    have c : pair (old n) (Fan.timer (⟨n-1,by omega⟩ : Fin n)) 0 (i+2) (n+1) := by
      have j := Fan.large (⟨n-1,by omega⟩ : Fin n)
      exact ⟨⟨_,by omega,by omega,rfl⟩,⟨0,⟨by omega,Nat.le_refl _,by simp⟩,Nat.zero_le _⟩,
        by omega,by omega,by omega⟩
    obtain ⟨d,y,z⟩ := b _ _ c
    have l : d<i+2 := Classical.byContradiction fun x => z (fun a => False.elim (x a))
    have h : d=i+1 := by
      apply Classical.byContradiction
      intro no
      apply z
      intro _
      rw [blackout p (d:=d) (by omega),tick p (by omega),tick p (by omega)]
      simp only [decide_eq_false_iff_not]
      omega
    exact List.mem_map.mpr ⟨d,(List.mem_cons.mp y).resolve_left (by omega),by omega⟩
  have v := Last.count _ _ List.nodup_range s
  rw [List.length_range,List.length_map] at v
  omega
end Window.Coupled
