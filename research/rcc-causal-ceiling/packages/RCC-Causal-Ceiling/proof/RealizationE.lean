import ThresholdE
namespace Mobile
variable {n d r f w e a : Nat}

theorem within {p q : Bits} (k : inside n p q) : onCount n p≤onCount n q := by
  have := coverCount p q n k
  omega

theorem diagramIff (L : List Bits) :
    resilient n d r f w e a L ↔
      (∀ p, n≤onCount n p+d → a < paths n L p) ∧
      ∀ t ∈ L, r+w*f+e < onCount n t := by
  classical
  constructor
  · exact fun k => ⟨k.1,fun _ m => noShortRoute k m⟩
  rintro ⟨b,h⟩
  refine ⟨b,?_⟩
  intro p x
  have l := (exposedIff ..).mp x
  unfold paths
  by_cases k : (L.filter (fun t => decide (inside n t p)))=[] 
  · rw [k];rfl
  obtain ⟨t,m⟩ := List.exists_mem_of_ne_nil _ k
  obtain ⟨q,z⟩ := List.mem_filter.mp m
  have u := within (of_decide_eq_true z)
  have := h t q
  omega

-- All n-bit masks, constructed without a choice of future failed domains.
def patch (p : Bits) (n : Nat) (b : Bool) : Bits := fun j => if j=n then b else p j
def masks : Nat → List Bits
  | 0 => [fun _ => false]
  | n+1 => (masks n).map (fun p => patch p n false) ++
           (masks n).map (fun p => patch p n true)

theorem represent (n : Nat) (s : Bits) :
    ∃ t ∈ masks n, ∀ i, i<n → t i=s i := by
  induction n with
  | zero => exact ⟨_,List.mem_cons_self ..,fun i h => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨t,l,k⟩ := ih
    refine ⟨patch t n (s n),?_,?_⟩
    · rw [masks]
      cases v : s n
      · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨t,l,rfl⟩))
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t,l,rfl⟩))
    intro j a
    unfold patch
    split
    · subst j;rfl
    exact k j (by omega)

noncomputable def layer (n q : Nat) : List Bits := by
  classical
  exact (masks n).filter (fun p => decide (onCount n p=q))

theorem member (p : Bits) (q : Nat) (v : q≤onCount n p) :
    ∃ t ∈ layer n q, inside n t p := by
  classical
  obtain ⟨t,m,k⟩ := represent n (takeOn p q)
  have a : inside n t (takeOn p q) := fun i l b => (k i l).symm.trans b
  have b : inside n (takeOn p q) t := fun i l u => (k i l).trans u
  have eq : onCount n t=q := by
    rw [Nat.le_antisymm (within a) (within b),takeCount,Nat.min_eq_right v]
  refine ⟨t,List.mem_filter.mpr ⟨m,decide_eq_true eq⟩,?_⟩
  intro j l e
  exact (Bool.and_eq_true_iff.mp (a j l e)).1

theorem appendPaths (n : Nat) (L M : List Bits) (p : Bits) :
    paths n (L++M) p=paths n L p+paths n M p := by
  classical
  simp [paths,List.filter_append]

def copies (L : List Bits) : Nat → List Bits
  | 0 => []
  | j+1 => L ++ copies L j

theorem duplicate (L : List Bits) (p : Bits) (j : Nat) :
    paths n (copies L j) p = j * paths n L p := by
  induction j with
  | zero => simp [paths,copies]
  | succ j ih => rw [copies,appendPaths,ih,Nat.succ_mul,Nat.add_comm]

theorem retainedMember (L : List Bits) (j : Nat) {t} (v : t ∈ copies L j) : t ∈ L := by
  induction j with
  | zero => simp [copies] at v
  | succ j ih =>
    rw [copies] at v
    exact (List.mem_append.mp v).elim id ih

noncomputable def make (n q a : Nat) := copies (layer n q) (a+1)

theorem construct {q : Nat} (high : r+w*f+e < q) (lowRisk : q+d≤n) :
    resilient n d r f w e a (make n q a) := by
  classical
  apply (diagramIff ..).mpr
  constructor
  · intro p l
    obtain ⟨t,m,h⟩ := member (n:=n) p q (by omega)
    have z := activeRoute m h
    rw [make,duplicate]
    exact Nat.le_mul_of_pos_right _ z
  intro t m
  have k : t ∈ layer n q := retainedMember _ _ m
  have z : onCount n t=q := of_decide_eq_true (List.mem_filter.mp k).2
  omega

theorem lower (L : List Bits) (k : resilient n d r f w e a L) :
    d+r+w*f+e<n := by
  apply Nat.lt_of_not_ge
  intro no
  have a1 := k.1 (low (n-d)) (by rw [prefixCount];omega)
  have a2 := k.2 (low (n-d)) ((exposedIff ..).mpr (by rw [prefixCount];omega))
  omega

theorem designIff :
    (∃ L, resilient n d r f w e a L) ↔ d+r+w*f+e<n := by
  constructor
  · rintro ⟨L,k⟩;exact lower L k
  intro h
  exact ⟨_,construct (q:=r+w*f+e+1) (by omega) (by omega)⟩

theorem twoShifts : (∃ L, resilient 7 2 0 2 2 0 0 L) ∧
    ¬(∃ L, resilient 6 2 0 2 2 0 0 L) :=
  ⟨designIff.mpr (by decide),fun k => (by decide : ¬(2+0+2*2+0<6)) (designIff.mp k)⟩
end Mobile
