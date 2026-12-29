import VResource
namespace RCC18.Feedback
open RCC18.Resource

/- State is the number of deployed certified increments. v n is the
   service available in the NEXT tick from deployed level n, not
   recursively spendable again within the very same tick. -/
def Run (v N : Nat → Nat) :=
  Clock N ∧ ∀ t, N (t+1) ≤ N t + v (N t)

def full (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => full v t + v (full v t)

def Rising (v : Nat → Nat) := ∀ a b, a ≤ b → v a ≤ v b

theorem runFull (v : Nat → Nat) : Run v (full v) := by
  refine ⟨⟨rfl,fun s t le => ?_⟩,fun t => Nat.le_refl _⟩
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [full];exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem horizon {v N : Nat → Nat} (ok : Run v N)
    (order : ∀ a b, a ≤ b → a+v a ≤ b+v b) (t : Nat) :
    N t ≤ full v t := by
  induction t with
  | zero => rw [ok.1.1];exact Nat.zero_le _
  | succ t ih =>
    rw [full]
    exact Nat.le_trans (ok.2 t) (order _ _ ih)

theorem deadSeed {v N : Nat → Nat} (ok : Run v N) (h : v 0 = 0) (t : Nat) :
    N t = 0 := by
  induction t with
  | zero => exact ok.1.1
  | succ t ih =>
    have a := ok.2 t
    rw [ih,h] at a
    omega

theorem grows {v : Nat → Nat} (mono : Rising v) (seed : 0<v 0) (t : Nat) :
    t ≤ full v t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [full]
    exact Nat.add_le_add ih (Nat.le_trans seed (mono _ _ (Nat.zero_le _)))

/- The fastest trajectory reaches every finite threshold n in at most
   n ticks and thereafter permanently has at least v n service. -/
theorem lastLower {v : Nat → Nat} (mono : Rising v) (seed : 0<v 0)
    (n t : Nat) : v n * t ≤ full v t + v n * n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [full,Nat.mul_succ]
    by_cases e : n ≤ t
    · have := mono _ _ (Nat.le_trans e (grows mono seed t))
      omega
    · have b := Nat.mul_le_mul_left (v n) (show t+1 ≤ n by omega)
      rw [Nat.mul_succ] at b
      omega

theorem achievable {v : Nat → Nat} (mono : Rising v) (seed : 0<v 0)
    (p q n : Nat) (h : p ≤ q*v n) : Sustains (full v) p q := by
  apply boundedDeficit (q*(v n*n))
  intro t
  have a := Nat.mul_le_mul_left q (lastLower mono seed n t)
  rw [Nat.mul_add,←Nat.mul_assoc] at a
  exact Nat.le_trans (Nat.mul_le_mul_right t h) a

theorem ceiling {v N : Nat → Nat} (ok : Run v N) (p q : Nat) (pos : 0<q)
    (r : Sustains N p q) : p=0 ∨ (0<v 0 ∧ ∃ n, p ≤ q*v n) := by
  by_cases z : p=0
  · exact Or.inl z
  right
  constructor
  · apply Nat.pos_of_ne_zero
    intro h
    have k := cut 0 0 1 r (by simp [deadSeed ok h])
    simp at k
    contradiction
  · apply Classical.byContradiction
    intro bad
    have ub (t : Nat) : q*N t ≤ (p-1)*t := by
      induction t with
      | zero => simp [ok.1.1]
      | succ t ih =>
        have e : ¬ p ≤ q*v (N t) := fun h => bad ⟨N t,h⟩
        have s := Nat.mul_le_mul_left q (ok.2 t)
        rw [Nat.mul_add] at s
        rw [Nat.mul_succ]
        omega
    have h := cut 0 (p-1) q r ub
    have := Nat.le_of_mul_le_mul_left h pos
    omega

theorem frontier {v : Nat → Nat} (mono : Rising v) (p q : Nat) (pos : 0<q) :
    (∃ N, Run v N ∧ Sustains N p q) ↔ p=0 ∨ (0<v 0 ∧ ∃ n, p ≤ q*v n) := by
  constructor
  · exact fun ⟨_,ok,r⟩ => ceiling ok p q pos r
  · intro h
    refine ⟨_,runFull v,?_⟩
    rcases h with z | ⟨seed,n,h⟩
    · subst p
      exact boundedDeficit 0 (by simp)
    · exact achievable mono seed p q n h

theorem unlimited {v : Nat → Nat} (mono : Rising v) :
    (∃ N, Run v N ∧ ∀ p, Sustains N p 1) ↔
      0<v 0 ∧ ∀ p, ∃ n, p ≤ v n := by
  constructor
  · rintro ⟨N,ok,h⟩
    have u (p) := (ceiling ok (p+1) 1 (by decide) (h (p+1))).resolve_left (by omega)
    refine ⟨(u 0).1,fun p => ?_⟩
    obtain ⟨n,a⟩ := (u p).2
    exact ⟨n,by omega⟩
  · rintro ⟨seed,big⟩
    refine ⟨_,runFull v,fun p => ?_⟩
    obtain ⟨n,h⟩ := big p
    exact achievable mono seed p 1 n (by simpa using h)

/- A fixed witness specification: the answer to task x must equal x+1.
   Level n's checker handles x ≤ n. A separate syntactic upgrade gate
   checks a batch for which the current level has sufficient lanes. -/
def check (n x y : Nat) : Bool := decide (x ≤ n ∧ y = x+1)
def gate (n k : Nat) : Bool := decide (0<k ∧ k ≤ n+1)

theorem sound (n x y : Nat) : check n x y = true → y=x+1 := by
  simp [check]

theorem upgrade (n k : Nat) (ok : gate n k = true) :
    (∀ x y, check n x y = true → check (n+k) x y = true) ∧
    (∃ x y, check n x y = false ∧ check (n+k) x y = true) ∧
    (∀ x y, check (n+k) x y = true → y=x+1) ∧ k ≤ n+1 := by
  have g : 0<k ∧ k ≤ n+1 := of_decide_eq_true ok
  refine ⟨?_,⟨n+1,n+2,?_⟩,sound _,g.2⟩
  · intro x y h
    have a : x ≤ n ∧ y=x+1 := of_decide_eq_true h
    exact decide_eq_true ⟨by omega,a.2⟩
  · simp [check];omega

theorem exponential (t : Nat) :
    full Nat.succ t + 1 = 2^t ∧
    gate (full Nat.succ t) (full Nat.succ t + 1) = true := by
  constructor
  · induction t with
    | zero => rfl
    | succ t ih =>
      rw [full,Nat.pow_succ]
      omega
  · exact decide_eq_true ⟨Nat.succ_pos _,Nat.le_refl _⟩

theorem explosive : ∃ N, Run Nat.succ N ∧ ∀ p, Sustains N p 1 :=
  (unlimited (v:=Nat.succ) (fun _ _ h => Nat.succ_le_succ h)).mpr
    ⟨Nat.succ_pos _,fun p => ⟨p,Nat.le_succ _⟩⟩

/- Any other positive constant charge with a linear supply precludes
   such acceleration, independent of the verifier recursion. -/
theorem obstruction {N : Nat → Nat} (a b c : Nat) (pay : 0<c)
    (h : ∀ t, c*N t ≤ b*t + a) : ¬ Sustains N (b+1) 1 := by
  intro big
  have := cut a b c big h
  have l := Nat.mul_le_mul_right (b+1) (show 1 ≤ c from pay)
  omega

/- No monotonicity: taking the largest first step enters a trap,
   whereas delaying one unit bypasses the trap and sustains rate one. -/
def trap (n : Nat) : Nat := if n<2 then 2 else if n=2 then 0 else 1
def skip (t : Nat) : Nat := if t<2 then t else t+1

theorem greedyFails :
    (∀ t, full trap (t+1) = 2) ∧ Run trap skip ∧ Sustains skip 1 1 := by
  constructor
  · intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [full,ih];rfl
  · refine ⟨⟨⟨rfl,?_⟩,?_⟩,boundedDeficit 0 ?_⟩
    · intro s t h
      unfold skip;split <;> split <;> omega
    · intro t
      unfold trap skip
      split <;> split <;> first | omega | (split <;> omega)
    · intro t
      unfold skip;split <;> omega

/- Realize a prescribed strictly rising clock by one state-only law.
   Build t back from n by finite search. Not a complexity guarantee. -/
def stage (F : Nat → Nat) (n : Nat) :=
  search (fun i => decide (F i ≤ n)) n

def capacityFor (F : Nat → Nat) (n : Nat) :=
  F (stage F n+1) - F (stage F n)

theorem stageRecovers (F : Nat → Nat) (z : F 0=0)
    (grow : ∀ i j, i<j → F i < F j) (t : Nat) :
    stage F (F t) = t := by
  have ge (i : Nat) : i ≤ F i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (grow i _ (Nat.lt_succ_self _))
  have h := searchSpec (fun i => decide (F i ≤ F t)) (by simp [z]) (F t)
  have hi : F (stage F (F t)) ≤ F t := of_decide_eq_true h.2.1
  have lo : t ≤ stage F (F t) := h.2.2 t (ge t) (decide_eq_true (Nat.le_refl _))
  exact Nat.le_antisymm (Nat.le_of_not_lt
    (fun bad => Nat.not_lt_of_le hi (grow _ _ bad))) lo

theorem realize (F : Nat → Nat) (z : F 0=0) (grow : ∀ i j, i<j → F i < F j) :
    full (capacityFor F) = F := by
  funext t
  induction t with
  | zero => exact z.symm
  | succ t ih =>
    rw [full,ih,capacityFor,stageRecovers _ z grow]
    exact Nat.add_sub_of_le (Nat.le_of_lt (grow _ _ (Nat.lt_succ_self _)))

/- Succinct certification of a deterministic batch of k successor steps.
   Each intermediate state handles a strictly larger set of tasks;
   the endpoint check is one gate call in this accounting model. -/
def batch (n k m : Nat) : Bool := decide (0<k ∧ m=n+k)

theorem batchSound (n k m : Nat) (ok : batch n k m = true) :
    n < m ∧ (∀ i, i<k → n+i+1 ≤ m ∧ gate (n+i) 1 = true) ∧
      (∀ i x y, i ≤ k → check (n+i) x y = true → y=x+1) := by
  have h : 0<k ∧ m=n+k := of_decide_eq_true ok
  exact ⟨by omega,fun _ lt => ⟨by omega,decide_eq_true ⟨by omega,by omega⟩⟩,
    fun _ _ _ _ => sound _ _ _⟩

theorem onePerTick (F : Nat → Nat) (grow : ∀ i, F i < F (i+1)) (t : Nat) :
    batch (F t) (F (t+1)-F t) (F (t+1)) = true := by
  have := grow t
  exact decide_eq_true ⟨by omega,by omega⟩

end RCC18.Feedback

#print axioms RCC18.Feedback.runFull
#print axioms RCC18.Feedback.horizon
#print axioms RCC18.Feedback.deadSeed
#print axioms RCC18.Feedback.grows
#print axioms RCC18.Feedback.lastLower
#print axioms RCC18.Feedback.achievable
#print axioms RCC18.Feedback.ceiling
#print axioms RCC18.Feedback.frontier
#print axioms RCC18.Feedback.unlimited
#print axioms RCC18.Feedback.sound
#print axioms RCC18.Feedback.upgrade
#print axioms RCC18.Feedback.exponential
#print axioms RCC18.Feedback.explosive
#print axioms RCC18.Feedback.obstruction
#print axioms RCC18.Feedback.greedyFails
#print axioms RCC18.Feedback.stageRecovers
#print axioms RCC18.Feedback.realize
#print axioms RCC18.Feedback.batchSound
#print axioms RCC18.Feedback.onePerTick
