import ForceE

namespace Mobile
-- Per route occurrence, including identical physical copies. Under grant
-- the complement of p may cooperate selectively, but cannot prevent a
-- route containing only p. Outages may suppress any occurrence.
inductive GrantLog (n : Nat) (p : Bits) : List Bits → Nat → Bool → Prop where
  | empty : GrantLog n p [] 0 false
  | disable {t L k b} : GrantLog n p L k b → GrantLog n p (t::L) (k+1) b
  | available {t L k b} (z : Bool) :
      (inside n t p → z=true) → GrantLog n p L k b →
      GrantLog n p (t::L) k (z || b)

-- Under refusal a cooperative-looking domain can close selectively on
-- precisely one route. A forced event needs only one route, not all of them.
inductive VetoLog (n e : Nat) (p : Bits) : List Bits → Bool → Prop where
  | empty : VetoLog n e p [] false
  | route {t L b} (z : Bool) :
      (z=true → distance n p t≤e) → VetoLog n e p L b →
      VetoLog n e p (t::L) (z || b)

variable {n d r f w e a : Nat} {p t : Bits} {L : List Bits}

theorem pathsHead (n : Nat) (t : Bits) (L : List Bits) (p : Bits) :
    paths n (t::L) p=paths n L p + (by classical exact if inside n t p then 1 else 0) := by
  classical
  by_cases q : inside n t p <;> simp [paths,q]

theorem suppression {k b} (v : GrantLog n p L k b) (s : b=false) : paths n L p≤k := by
  classical
  induction v with
  | empty => simp [paths]
  | disable _ ih =>
    have := ih s
    rw [pathsHead];split <;> omega
  | @available t L k b z f _ ih =>
    have h := Bool.or_eq_false_iff.mp s
    have j : ¬inside n t p := fun r => Bool.noConfusion (h.1.symm.trans (f r))
    rw [pathsHead,if_neg j,Nat.add_zero]
    exact ih h.2

theorem stopExact (n : Nat) (p : Bits) (L : List Bits) : GrantLog n p L (paths n L p) false := by
  classical
  induction L with
  | nil => exact .empty
  | cons t L ih =>
    rw [pathsHead]
    split
    · exact .disable ih
    · rename_i no
      exact .available false (fun h => False.elim (no h)) ih

theorem serviceIff (n a : Nat) (p : Bits) (L : List Bits) :
    (∀ k b, k≤a → GrantLog n p L k b → b=true) ↔ a<paths n L p := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun l => Bool.noConfusion (h _ _ l (stopExact n p L))
  intro k j b l g
  cases b with
  | true => rfl
  | false => have := suppression g rfl;omega

theorem noSignal (n e : Nat) (p : Bits) (L : List Bits) : VetoLog n e p L false := by
  induction L with
  | nil => exact .empty
  | cons _ _ ih => exact .route false (fun h => Bool.noConfusion h) ih

theorem refusalIff (n e : Nat) (p : Bits) (L : List Bits) :
    VetoLog n e p L true ↔ ∃ t ∈ L, distance n p t≤e := by
  induction L with
  | nil =>
    constructor
    · intro h;cases h
    simp
  | cons t L ih =>
    constructor
    · intro h
      have decompose {v : Bool} (q : VetoLog n e p (t::L) v) :
          ∃ z b, v=(z || b) ∧ (z=true → distance n p t≤e) ∧ VetoLog n e p L b := by
        cases q with
        | route z f u => exact ⟨z,_,rfl,f,u⟩
      obtain ⟨z,b,eq,f,u⟩ := decompose h
      cases z with
      | true => exact ⟨t,by simp,f rfl⟩
      | false =>
        have e' : b=true := by simpa using eq.symm
        subst b
        obtain ⟨i,m,g⟩ := ih.mp u
        exact ⟨i,List.mem_cons_of_mem _ m,g⟩
    rintro ⟨i,m,k⟩
    rcases List.mem_cons.mp m with rfl|v
    · exact .route true (fun _ => k) (noSignal ..)
    exact .route false (fun j => Bool.noConfusion j) (ih.mpr ⟨i,v,k⟩)

def durable (n d r f w e a : Nat) (L : List Bits) :=
  (∀ p, normal n d p → ∀ k b, k≤a → GrantLog n p L k b → b=true) ∧
  (∀ p, retained n r f w p → ¬VetoLog n e p L true)

theorem durableIff (L : List Bits) :
    durable n d r f w e a L ↔ resilient n d r f w e a L := by
  rw [geometryIff]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨fun p h => (serviceIff ..).mp (u p h),fun p l t m =>
      Nat.lt_of_not_ge (fun k => v _ l ((refusalIff ..).mpr ⟨t,m,k⟩))⟩
  rintro ⟨u,v⟩
  refine ⟨fun p h => (serviceIff ..).mpr (u p h),?_⟩
  intro p t k
  obtain ⟨i,m,v'⟩ := (refusalIff ..).mp k
  exact Nat.not_lt_of_ge v' (v p t i m)

theorem inverse :
    (∃ L, durable n d r f w e a L) ↔ d+r+w*f+e<n :=
  (exists_congr fun _ => durableIff _).trans designIff
end Mobile
