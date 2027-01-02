import MobileE
namespace Mobile

def inside (n : Nat) (p q : Bits) := ∀ i, i<n → p i=true → q i=true
def takeOn (p : Bits) (k : Nat) : Bits :=
  fun i => p i && decide (onCount i p<k)
def dropOn (p : Bits) (k : Nat) : Bits :=
  fun i => p i && decide (k≤onCount i p)
def unite (s t : Bits) : Bits := fun i => s i || t i
def apart (s t : Bits) : Bits := fun i => s i && !t i

theorem takeCount (p : Bits) (k n : Nat) :
    onCount n (takeOn p k)=min (onCount n p) k := by
  induction n with
  | zero => simp [onCount]
  | succ n ih =>
    rw [onCount,onCount,ih]
    cases t : p n <;> simp [takeOn,t] <;> split <;> omega

theorem dropCount (p : Bits) (k n : Nat) :
    onCount n (dropOn p k)=onCount n p-k := by
  induction n with
  | zero => simp [onCount]
  | succ n ih =>
    rw [onCount,onCount,ih]
    cases t : p n <;> simp [dropOn,t] <;> split <;> omega

theorem coverCount (p q : Bits) (n : Nat) (e : inside n p q) :
    onCount n p + onCount n (apart q p)=onCount n q := by
  induction n with
  | zero => simp [onCount]
  | succ n ih =>
    have u := ih (fun i h => e i (by omega))
    have k := e n (by omega)
    rw [onCount,onCount,onCount]
    cases a : p n <;> cases b : q n <;> simp [apart,a,b] at k ⊢ <;> omega

theorem splitWitness (p : Bits) (k n : Nat) :
    has n (takeOn p k) (dropOn p k) p := by
  intro i _ a
  simp [takeOn,dropOn,a];omega

theorem unionSize (n : Nat) (s t : Bits) :
    onCount n (unite s t) ≤ onCount n s+onCount n t :=
  unionBound (fun _ _ b => Bool.or_eq_true_iff.mp b)

theorem complete (n r f w : Nat) (p : Bits) :
    retained n r f w p ↔ onCount n p≤r+w*f := by
  refine ⟨unionCap,?_⟩
  induction w generalizing p with
  | zero => exact fun e => .initial (by simpa using e)
  | succ w ih =>
    intro e
    rw [Nat.succ_mul] at e
    exact .next (ih _ (by rw [takeCount];omega))
      (by rw [dropCount];omega) (splitWitness p (r+w*f) n)

-- The extra e domains are shorts at the final wiring, not endorsements.
-- The worst-case active mask may use them on top of the mobile history.
def exposed (n r f w e : Nat) (p : Bits) :=
  ∃ v b, retained n r f w v ∧ onCount n b≤e ∧ has n v b p

theorem exposedIff (n r f w e : Nat) (p : Bits) :
    exposed n r f w e p ↔ onCount n p≤r+w*f+e := by
  constructor
  · rintro ⟨v,b,u,k,g⟩
    have := unionBound g
    have := unionCap u
    omega
  intro l
  refine ⟨_,_,(complete ..).mpr ?_,?_,splitWitness p (r+w*f) n⟩
  · rw [takeCount];omega
  rw [dropCount];omega

-- A list of parallel physical series routes, each with its own identity.
-- Distinct routes may have the same contact set. Up to a whole routes can
-- be suppressed under service. Suppression alone cannot produce an output.
noncomputable def paths (n : Nat) (L : List Bits) (p : Bits) : Nat := by
  classical
  exact (L.filter (fun q => decide (inside n q p))).length

def resilient (n d r f w e a : Nat) (L : List Bits) :=
  (∀ p, n≤onCount n p+d → a < paths n L p) ∧
  (∀ p, exposed n r f w e p → paths n L p=0)

theorem activeRoute {n} {L : List Bits} {q p : Bits} (m : q ∈ L) (u : inside n q p) :
    0<paths n L p := by
  classical
  unfold paths
  apply List.length_pos_of_mem
  exact List.mem_filter.mpr ⟨m,decide_eq_true u⟩

theorem noShortRoute {n d r f w e a L} (t : resilient n d r f w e a L)
    {q} (h : q ∈ L) : r+w*f+e < onCount n q := by
  apply Nat.lt_of_not_ge
  intro g
  have s := t.2 q ((exposedIff ..).mpr g)
  have z := activeRoute (n:=n) (p:=q) h (fun _ _ v => v)
  omega

def same (n : Nat) (p q : Bits) := inside n p q ∧ inside n q p

theorem identical {n} {p q : Bits} (e : inside n p q)
    (cost : onCount n q≤onCount n p) : same n p q := by
  have u := coverCount p q n e
  have zero : onCount n (apart q p)=0 := by omega
  refine ⟨e,?_⟩
  clear e u cost
  induction n with
  | zero => intro i z;omega
  | succ n ih =>
    intro i k m
    rw [onCount] at zero
    by_cases b : i=n
    · subst i
      cases t : p n <;> simp [apart,t,m] at zero ⊢
    exact ih (by split at zero <;> omega) i (by omega) m

theorem tight {n d r f w e a L} (t : resilient n d r f w e a L)
    (edge : n=d+(r+w*f+e+1)) (p : Bits) (size : onCount n p=r+w*f+e+1) :
    a < paths n L p ∧ ∀ q ∈ L, inside n q p → same n q p := by
  refine ⟨t.1 p (by omega),?_⟩
  intro q m u
  have := noShortRoute t m
  exact identical u (by omega)
end Mobile
