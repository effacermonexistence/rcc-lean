import ClockTight
namespace Window.Schedule
open Meter Meter.Clock Meter.Depth Portfolio

-- One common suite, independently reset. All failing replacements
-- of a single fixed reference must be caught together.
def uniform (n : Nat) (ks : List Nat) :=
  ∀ (K : Type) (f : Nat → K) (h : Nat) (P : Pool),
    (∀ t j,P t j → ¬Good (eye f) (ref (n+1) h) t j) →
    can f (n+1) h ks P

def targets (n t j : Nat) :=
  ∃ i : Fin n,t=Fan.timer i ∧ j=0

theorem bad {n : Nat} (i : Fin n) :
    ¬Good (eye (Fan.pulse n)) (ref (n+1) 0) (Fan.timer i) 0 := by
  intro a
  have : 0<n := Nat.zero_lt_of_lt i.isLt
  obtain ⟨p,q,_⟩ := (Fan.one (n:=n) (by omega)).1
  apply ((Fan.one (n:=n) (by omega)).2 i)
  refine ⟨_,transfer _ a _ p _ ?_⟩
  rintro _ _ ⟨rfl,rfl⟩
  exact q

theorem total (n k : Nat) (ks : List Nat) :
    uniform n (k::ks) ↔ n≤k+ks.sum := by
  constructor
  · intro a
    have d := a Bool (Fan.pulse n) 0 (targets n) (by
      rintro _ _ ⟨i,rfl,rfl⟩;exact bad i)
    obtain ⟨L,r,g⟩ := (exactSum _ _ _ (by omega) _ _ _).mp d
    have x : ∀ j,j∈List.range n → j∈L.map (fun i => i-1) := by
      intro j b
      let i : Fin n := ⟨j,List.mem_range.mp b⟩
      have p : i.val+1∈L := Classical.byContradiction fun z =>
        g _ _ ⟨i,rfl,rfl⟩ ⟨Nat.le_of_lt (Fan.large i),Nat.zero_le _,(Fan.offset i L).mpr z⟩
      exact List.mem_map.mpr ⟨_,p,Nat.add_sub_cancel _ _⟩
    have y := Last.count _ _ List.nodup_range x
    rw [List.length_range,List.length_map] at y
    omega
  intro b K f h P x
  apply (exactSum _ _ _ (by omega) _ _ _).mpr
  refine ⟨(List.range n).map Nat.succ,by simpa using b,?_⟩
  rintro t j y ⟨r,w,a⟩
  apply x t j y
  refine fromPair f ⟨n+1,h,n+1,h,⟨rfl,rfl⟩,⟨rfl,rfl⟩,w,⟨r,?_⟩,Nat.le_refl _,fun _ _ => rfl⟩
  intro i c
  apply a _ _ c
  by_cases z : i=0
  · exact List.mem_cons.mpr (.inl z)
  exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨i-1,List.mem_range.mpr (by omega),by omega⟩)

-- Weaker question: can each bad target be detected, even allowing
-- a different experiment for it? All legacy rows share a policy.
def pointwise (n r : Nat) (ks : List Nat) :=
  ∀ (K : Type) (f : Nat → K) (C : Pool) (R : List Nat) (t h : Nat),
    R.length≤r → Cap.contains C R → (∀ i b,C i b → i≤n+1) →
    ¬Good (eye f) C t h → ∃ k,k∈ks ∧ ¬inherits f C t h k

theorem peak (n r : Nat) (ks : List Nat) :
    pointwise n r ks ↔ ∃ k,k∈ks ∧ min r n ≤k := by
  constructor
  · intro a
    let m := min r n
    obtain ⟨R,d,g,_⟩ := Cap.tight m
    have v : ¬Good (eye lastBit) (Reset.pool m) (m+2) 0 :=
      fun y => (Reset.noPooling m).2 (Cap.every _ _ _ _ y m)
    obtain ⟨k,b,z⟩ := a _ _ _ R _ _ (by omega) g (by rintro _ _ ⟨_,_,_⟩;omega) v
    exact ⟨k,b,(Reset.exactPeak _ _).mp z⟩
  rintro ⟨k,b,a⟩ K f C R t h d g j w
  refine ⟨k,b,fun z => w ?_⟩
  by_cases v : n≤k
  · apply Cap.full
    intro W A O M p s good
    exact z W A O M p s (fun i e x =>
      ⟨(good i e x).1,paid M _ (good i e x).1 _ (Nat.le_trans (j _ _ x) (by omega))⟩)
  apply Cap.full
  apply (Cap.saturate _ _ _ _ R g).mp
  apply Classical.byContradiction
  intro e
  obtain ⟨u,L,l,c⟩ := (threshold _ _ _ _ _).mp e
  exact (threshold _ _ _ _ _).mpr ⟨u,L,by omega,c⟩ z
end Window.Schedule
