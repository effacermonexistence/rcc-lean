import Threshold
namespace Interlock
-- n physical routes. Up to b commands per tick (duplicates allowed).
-- k controller states. No clock, observation or feedback before success.
structure Controller (n k b : Nat) where
  start : Nat
  legal : start < k
  next : Nat → Nat
  stays : ∀ x, x < k → next x < k
  emit : Nat → Nat → Nat
  valid : ∀ x j, x < k → j < b → emit x j < n

variable {n k b : Nat}
def Controller.atTick (c : Controller n k b) : Nat → Nat
| 0 => c.start
| i+1 => c.next (c.atTick i)

theorem Controller.inside (c : Controller n k b) (i : Nat) : c.atTick i < k := by
  induction i with
  | zero => exact c.legal
  | succ i ih => exact c.stays _ ih

def hits (c : Controller n k b) (D : Nat) (F : Nat → List Nat) :=
  ∃ i, i < D ∧ ∃ j, j < b ∧ c.emit (c.atTick i) j ∉ F i
def fixed (c : Controller n k b) (D f : Nat) :=
  ∀ F : List Nat, F.length ≤ f → hits c D (fun _ => F)
def moving (c : Controller n k b) (D f : Nat) :=
  ∀ F : Nat → List Nat, (∀ i, (F i).length ≤ f) → hits c D F

theorem missing {a : Nat} {L : List Nat} (h : L.length ≤ a) :
    ∃ i, i ≤ a ∧ i ∉ L := by
  induction a generalizing L with
  | zero =>
    have e : L = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨0,Nat.le_refl _,by simp [e]⟩
  | succ a ih =>
    by_cases p : a+1 ∈ L
    · have l : (L.erase (a+1)).length ≤ a := by rw [List.length_erase_of_mem p]; omega
      obtain ⟨i,t,e⟩ := ih l
      exact ⟨i,by omega,fun u => e ((List.mem_erase_of_ne (by omega : i ≠ a+1)).mpr u)⟩
    · exact ⟨_,Nat.le_refl _,p⟩

def collect (g : Nat → Nat → Nat) (m b : Nat) :=
  (List.range m).flatMap fun i => (List.range b).map (g i)
theorem collectLen (g : Nat → Nat → Nat) (m b : Nat) :
    (collect g m b).length = m*b := by
  induction m with
  | zero => simp [collect]
  | succ m ih =>
    unfold collect at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.succ_mul]
    simp
theorem collected (g : Nat → Nat → Nat) {m i j : Nat} (a : i < m) (h : j < b) :
    g i j ∈ collect g m b :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr a,List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩⟩

theorem lower {D f : Nat} {c : Controller n k b} (h : fixed c D f) :
    f < n ∧ f < k*b ∧ f < D*b := by
  refine ⟨?_,?_,?_⟩
  · apply Nat.lt_of_not_ge; intro z
    obtain ⟨i,_,j,t,u⟩ := h (List.range n) (by simpa using z)
    exact u (List.mem_range.mpr (c.valid _ _ (c.inside i) t))
  · apply Nat.lt_of_not_ge; intro z
    obtain ⟨i,_,j,t,u⟩ := h (collect c.emit k b) (by rw [collectLen];exact z)
    exact u (collected _ (c.inside i) t)
  · apply Nat.lt_of_not_ge; intro z
    obtain ⟨i,l,j,t,u⟩ := h (collect (fun x => c.emit (c.atTick x)) D b)
      (by rw [collectLen];exact z)
    exact u (collected (fun x => c.emit (c.atTick x)) l t)

def rotate (n k b : Nat) (pn : 0 < n) (pk : 0 < k) : Controller n k b where
  start := 0
  legal := pk
  next := fun x => (x+1)%k
  stays := fun _ _ => Nat.mod_lt _ pk
  emit := fun x j => (x*b+j)%n
  valid := fun _ _ _ _ => Nat.mod_lt _ pn
theorem tick (pn : 0 < n) (pk : 0 < k) (i : Nat) (h : i < k) :
    (rotate n k b pn pk).atTick i = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Controller.atTick,ih (by omega)]
    exact Nat.mod_eq_of_lt h

theorem staticLaw (n k b D f : Nat) :
    (∃ c : Controller n k b, fixed c D f) ↔ f < n ∧ f < k*b ∧ f < D*b := by
  constructor
  · exact fun ⟨_,h⟩ => lower h
  rintro ⟨x,y,z⟩
  have pn : 0 < n := by omega
  have pk : 0 < k := Nat.pos_of_ne_zero (by intro e; simp [e] at y)
  have pb : 0 < b := Nat.pos_of_ne_zero (by intro e; simp [e] at y)
  refine ⟨rotate n k b pn pk,?_⟩
  intro F a
  obtain ⟨i,t,u⟩ := missing a
  have l : i/b < k := (Nat.div_lt_iff_lt_mul pb).mpr (by omega)
  refine ⟨i/b,(Nat.div_lt_iff_lt_mul pb).mpr (by omega),i%b,Nat.mod_lt _ pb,?_⟩
  rw [tick pn pk _ l]
  change (i/b*b+i%b)%n ∉ F
  rw [Nat.mul_comm,Nat.div_add_mod,Nat.mod_eq_of_lt (by omega : i<n)]
  exact u

theorem movingLaw (n k b D f : Nat) :
    (∃ c : Controller n k b, moving c D f) ↔ 0 < k ∧ 0 < D ∧ f < n ∧ f < b := by
  constructor
  · rintro ⟨c,h⟩
    have z := lower (c:=c) (D:=D) (f:=f) (fun F m => h (fun _ => F) (fun _ => m))
    obtain ⟨i,l,_⟩ := h (fun _ => []) (fun _ => Nat.zero_le _)
    refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) c.legal,by omega,z.1,?_⟩
    apply Nat.lt_of_not_ge
    intro a
    obtain ⟨t,_,j,u,w⟩ := h (fun t => (List.range b).map (c.emit (c.atTick t)))
      (by intro;simpa using a)
    exact w (List.mem_map.mpr ⟨j,List.mem_range.mpr u,rfl⟩)
  · rintro ⟨pk,pd,x,y⟩
    have pn : 0 < n := by omega
    refine ⟨rotate n k b pn pk,?_⟩
    intro F a
    obtain ⟨j,u,h⟩ := missing (a 0)
    refine ⟨0,pd,j,by omega,?_⟩
    change (0*b+j)%n ∉ F 0
    rw [Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt (by omega : j<n)]
    exact h
end Interlock
