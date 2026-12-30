import Thresholds
namespace Window.Schedule

-- An initial segment consists of its first test plus the following s tests.
def more (b : Nat → Nat) (s : Nat) :=
  (List.range s).map (fun i => b (i+1))
def initial (b : Nat → Nat) (s : Nat) := b 0 :: more b s

theorem mem (b : Nat → Nat) (s k) : k∈initial b s ↔ ∃ i,i≤s ∧ b i=k := by
  simp only [initial,more,List.mem_cons,List.mem_map,List.mem_range]
  constructor
  · rintro (rfl|⟨i,x,rfl⟩)
    · exact ⟨0,Nat.zero_le _,rfl⟩
    exact ⟨i+1,x,rfl⟩
  rintro ⟨_|i,x,rfl⟩
  · exact Or.inl rfl
  exact Or.inr ⟨i,x,rfl⟩

def allSingle (b : Nat → Nat) := ∀ n,∃ s,uniform n (initial b s)
def allPools (b : Nat → Nat) := ∀ n r,∃ s,pointwise n r (initial b s)
theorem aggregate (b : Nat → Nat) :
    allSingle b ↔ ∀ n,∃ s,n≤b 0+(more b s).sum := by
  simp only [allSingle,initial,total]
theorem peaks (b : Nat → Nat) :
    allPools b ↔ ∀ n,∃ i,n≤b i := by
  constructor
  · intro v n
    obtain ⟨s,x⟩ := v n n
    obtain ⟨k,y,z⟩ := (peak _ _ _).mp x
    obtain ⟨i,_,rfl⟩ := (mem b _ _).mp y
    exact ⟨i,by simpa using z⟩
  intro w n r
  obtain ⟨i,y⟩ := w n
  exact ⟨i,(peak _ _ _).mpr ⟨b i,(mem _ _ _).mpr ⟨i,Nat.le_refl _,rfl⟩,by omega⟩⟩

theorem dominates (b : Nat → Nat) (a : allPools b) : allSingle b := by
  intro n
  obtain ⟨s,k⟩ := a n n
  obtain ⟨i,p,q⟩ := (peak _ _ _).mp k
  have sm (l : List Nat) (h : i∈l) : i≤l.sum := by
    induction l with
    | nil => cases h
    | cons x xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with e|m
      · omega
      have := ih m
      omega
  have y := sm _ p
  rw [initial,List.sum_cons] at y
  exact ⟨s,(total _ _ _).mpr (by omega)⟩

theorem separation : allSingle (fun _ => 1) ∧ ¬allPools (fun _ => 1) := by
  constructor
  · apply (aggregate _).mpr
    intro n
    have step (l : List Nat) : (l++[1]).sum=l.sum+1 := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]
    have w (s) : (more (fun _ => 1) s).sum=s := by
      induction s with
      | zero => rfl
      | succ s ih =>
        unfold more at *
        rw [List.range_succ,List.map_append,List.map_cons,List.map_nil,step,ih]
    exact ⟨n,by rw [w];omega⟩
  intro g
  obtain ⟨_,a⟩ := (peaks _).mp g 2
  exact (by decide : ¬2≤1) a
end Window.Schedule
