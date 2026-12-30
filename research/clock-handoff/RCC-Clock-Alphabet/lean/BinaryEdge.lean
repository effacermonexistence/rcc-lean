import Ternary
namespace Window.Binary
open Meter Meter.Clock Common Portfolio
variable {K : Type} (f : Nat → K) (n : Nat)

theorem donor {u t h : Nat} (x : Reset.pool n u 0) (r : u≤t)
    (a : ∀ j,j<u → f (u-j)=f (t-j)) : Good (eye f) (Reset.pool n) t h :=
  fromPair _ ⟨_,_,_,_,x,x,Nat.zero_le _,⟨r,a⟩,Nat.le_refl _,fun _ _ => rfl⟩

-- A bad target must mismatch every eligible old time by its own deadline.
theorem cheap (p : 1<n) (x : f 2 ≠ f (n+1)) (t h : Nat)
    (g : ¬Good (eye f) (Reset.pool n) t h) :
    ¬inherits f (Reset.pool n) t h (n-1) := by
  let eligible := fun u => 2≤u ∧ u≤n+1 ∧ u≤t
  have choices (u) : ∃ d,eligible u → d<u ∧ f (u-d)≠f (t-d) := by
    by_cases v : eligible u
    · obtain ⟨a,b,c⟩ := v
      have y : ∃ d,d<u ∧ f (u-d)≠f (t-d) := by
        apply Classical.byContradiction
        intro y
        exact g (donor _ _ ⟨a,b,rfl⟩ c fun j z => Classical.byContradiction fun w => y ⟨j,z,w⟩)
      obtain ⟨d,w⟩ := y
      exact ⟨d,fun _ => w⟩
    exact ⟨0,fun e => False.elim (v e)⟩
  obtain ⟨d,w⟩ := Classical.axiomOfChoice choices
  classical
  let s := if f 2=f t then 2 else 3
  let L := (List.range (n-1)).map (fun i => d (i+s))
  apply (threshold _ _ _ _ _).mpr
  refine ⟨by simp [zero,Reset.pool],L,by simp [L],?_⟩
  intro u v b
  obtain ⟨⟨_,l,a,_⟩,_,_,r,_⟩ := b
  by_cases z : f u=f t
  · have e : s≤u ∧ u<s+(n-1) := by
      unfold s;split
      next y =>
        have : u≠n+1 := by rintro rfl;exact x (y.trans z.symm)
        omega
      next y =>
        have : u≠2 := by rintro rfl;exact y z
        omega
    obtain ⟨m,q⟩ := w u ⟨l,a,r⟩
    refine ⟨d u, List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨u-s,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel e.1]⟩),fun h => q (h m).1⟩
  exact ⟨0,List.mem_cons_self,fun a => z (a (by omega)).1⟩

def few := ∀ a b c,f a ≠ f c → f b ≠ f c → f a=f b
theorem savings (low : few f) (p : 1<n) (x : f 2=f (n+1)) (P : Pool)
    (b : ∀ t j,P t j → ¬Good (eye f) (Reset.pool n) t j) :
    suite f (ref (n+1) 0) [n-1] P := by
  rw [single,exactSum _ _ _ (by omega),List.sum_nil,Nat.add_zero]
  have edge (t j) (a : P t j) (r : n+1≤t) (y : f (n+1)=f t) :
      f (t-1)≠f 1 := by
    intro z
    apply b t j a
    apply donor _ _ (u:=2) ⟨by omega,by omega,rfl⟩ (by omega)
    intro d m
    have : d=0 ∨ d=1 := by omega
    rcases this with rfl|rfl
    · exact x.trans y
    exact z.symm
  by_cases e : f (n+1-1)=f 1
  · refine ⟨[1],by simp;omega,?_⟩
    rintro t j a ⟨r,_,m⟩
    exact edge _ _ a r (m 0 List.mem_cons_self (by omega))
      ((m 1 (by simp) (by omega)).symm.trans e)
  let L := (List.range (n-1)).map (fun d => d+2)
  refine ⟨L,by simp [L],?_⟩
  rintro t j a ⟨r,_,m⟩
  have z := edge _ _ a r (m 0 List.mem_cons_self (by omega))
  apply b t j a
  apply donor _ _ (u:=n+1) ⟨by omega,Nat.le_refl _,rfl⟩ r
  intro d v
  by_cases l : d=1
  · subst d
    exact low _ _ _ e z
  apply m _ _ v
  by_cases q : d=0
  · exact List.mem_cons.mpr (.inl q)
  exact List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨d-2,List.mem_range.mpr (by omega),by omega⟩)

-- A maximal-cost pooled target and a maximal-cost single-reference
-- family, on the same instances, require three actual sensor outputs.
def hard (P : Pool) :=
  (∀ t j,P t j → ¬Good (eye f) (Reset.pool n) t j) ∧
  (∃ t j,P t j ∧ inherits f (Reset.pool n) t j (n-1)) ∧
  ¬suite f (ref (n+1) 0) [n-1] P

theorem needsThree (p : 1<n) (P) (w : hard f n P) : ¬few f := by
  intro g
  obtain ⟨b,⟨t,j,a,y⟩,v⟩ := w
  by_cases x : f 2=f (n+1)
  · exact v (savings f n g p x P b)
  exact cheap f n p x t j (b _ _ a) y

theorem lower (p : 1<n) (P) (w : hard f n P) :
    ∃ a b c,f a≠f b ∧ f b≠f c ∧ f a≠f c := by
  apply Classical.byContradiction
  intro e
  exact needsThree _ _ p _ w (fun a b c x y =>
    Classical.byContradiction fun z => e ⟨a,b,c,z,y,x⟩)

theorem three (m : 1<n) : hard (Ternary.sensor n) n (Schedule.targets n) := by
  have p : 0<n := by omega
  let i : Fin n := ⟨n-1,by omega⟩
  refine ⟨?_,⟨Fan.timer i,0,⟨i,rfl,rfl⟩,?_⟩,?_⟩
  · rintro _ _ ⟨q,rfl,rfl⟩;exact Ternary.genuine q
  · exact Classical.byContradiction fun w => (by omega : ¬n≤n-1) (Ternary.forces p _ w)
  intro a
  have := (Ternary.sumFixed _ _ _).mp a
  rw [List.sum_nil] at this
  omega
end Window.Binary
