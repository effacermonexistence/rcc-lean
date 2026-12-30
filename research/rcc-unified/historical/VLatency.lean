import EClasses
import VResource
namespace RCC18.Latency
open RCC18.Resource

/- Every job occupies exactly L consecutive unit slots before its
   completion. In slot [s,s+1) those jobs are exactly the finish-ordered
   indices in [N(s), N(s+L)). Numbering starts at zero. A lane must
   remain assigned to that job for the whole interval. -/
def Coloring (P L : Nat) (N : Nat → Nat) :=
  ∃ lane : Nat → Nat, ∀ s i, N s ≤ i → i < N (s+L) →
    lane i < P ∧ ∀ j, N s ≤ j → j < N (s+L) → lane i = lane j → i=j

def Lanes (P L : Nat) (N : Nat → Nat) :=
  Clock N ∧ (∀ t, t<L → N t = 0) ∧ Coloring P L N

theorem sameSlot {P i j : Nat} (hi : i < j+P) (hj : j < i+P)
    (e : i%P = j%P) : i=j := by
  have l := Nat.mod_add_div i P
  have r := Nat.mod_add_div j P
  have key (a b : Nat) (h : a<b) : P*a+P ≤ P*b := by
    rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ h
  rcases Nat.lt_trichotomy (i/P) (j/P) with a|a|a
  · have := key _ _ a;omega
  · rw [a] at l; omega
  · have := key _ _ a;omega

theorem occupancy (P L : Nat) (N : Nat → Nat) :
    Coloring P L N ↔ ∀ s, N (s+L) ≤ N s + P := by
  constructor
  · rintro ⟨f,h⟩ s
    let k := N (s+L) - N s
    have e (i : Fin k) : N s + i.val < N (s+L) := by
      have z := i.isLt
      unfold k at z
      omega
    let g : Fin k → Fin P := fun i =>
      ⟨f (N s + i.val),(h s _ (Nat.le_add_right _ _) (e i)).1⟩
    have b : k ≤ P := by
      apply RCC17.sizeBound g
      intro i j eq
      have a := (h s _ (Nat.le_add_right _ _) (e i)).2 _
        (Nat.le_add_right _ _) (e j) (congrArg Fin.val eq)
      exact Fin.ext (Nat.add_left_cancel a)
    unfold k at b
    omega
  · intro h
    refine ⟨fun i => i%P,fun s i lo hi => ?_⟩
    have := h s
    exact ⟨Nat.mod_lt _ (by omega),fun j u v eq => sameSlot (by omega) (by omega) eq⟩

theorem prefixBound {P L : Nat} {N : Nat → Nat} (lanes : Lanes P L N)
    (pos : 0<L) (t : Nat) : N t ≤ P*(t/L) := by
  have b := (occupancy P L N).mp lanes.2.2
  have step (k : Nat) : N (t%L + L*k) ≤ P*k := by
    induction k with
    | zero => simp [lanes.2.1 _ (Nat.mod_lt t pos)]
    | succ k ih =>
      rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc]
      exact Nat.le_trans (b _) (Nat.add_le_add_right ih _)
  have h := step (t/L)
  rw [Nat.mod_add_div] at h
  exact h

theorem laneCut {P L : Nat} {N : Nat → Nat} (lanes : Lanes P L N)
    (t : Nat) : L*N t ≤ P*t := by
  by_cases pos : 0<L
  · have h := Nat.mul_le_mul_left L (prefixBound lanes pos t)
    rw [show L*(P*(t/L)) = P*(L*(t/L)) by ac_rfl] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
  · simp [show L=0 by omega]

theorem schedule {P L p q : Nat} (pos : 0<q) (row : L*p ≤ q*P)
    (lag : Nat) (warm : L ≤ lag) : Lanes P L (beat p q lag) := by
  refine ⟨beatClock ..,fun t h => ?_,(occupancy _ _ _).mpr (fun s => ?_)⟩
  · simp [beat,Nat.sub_eq_zero_of_le (by omega : t ≤ lag)]
  · have le := Nat.mul_le_mul_left p (show s+L-lag ≤ s-lag+L by omega)
    rw [Nat.mul_add,Nat.mul_comm p L] at le
    have h := Nat.mod_add_div (p*(s-lag)) q
    have m := Nat.mod_lt (p*(s-lag)) pos
    unfold beat
    rw [Nat.div_le_iff_le_mul pos,Nat.mul_comm _ q,Nat.mul_add q]
    omega

/- Rows are charged at completion here. No premature clock credit:
   when L>0 the witness defers completions until at least L ticks. -/
theorem joint {J : Type} (a b c : J → Nat) (lag P L p q : Nat) (pos : 0<q) :
    (∃ N, Fits a b c lag N ∧ Lanes P L N ∧ Sustains N p q) ↔
      (∀ j, c j*p ≤ q*b j) ∧ L*p ≤ q*P := by
  constructor
  · rintro ⟨N,f,l,r⟩
    exact ⟨(target a b c lag p q pos).mp ⟨N,f,r⟩,
      cut 0 P L r (laneCut l)⟩
  · rintro ⟨rows,row⟩
    let d := max lag L
    have f := beatFits a b c d p q pos rows
    refine ⟨_,⟨f.1,?_⟩,schedule pos row d (Nat.le_max_right _ _),beatRate _ _ _ pos⟩
    intro j t
    exact Nat.le_trans (f.2 j t)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
        (Nat.le_max_left lag L) t)) _)

/- P is a decision variable with hardware ceiling H and m memory per
   reserved lane. This models provisioning, not total historical storage. -/
theorem provision {J : Type} (a b c : J → Nat) (lag H L m M p q : Nat) (pos : 0<q) :
    (∃ P, P ≤ H ∧ m*P ≤ M ∧
      ∃ N, Fits a b c lag N ∧ Lanes P L N ∧ Sustains N p q) ↔
      (∀ j, c j*p ≤ q*b j) ∧
      let k := (L*p+(q-1))/q
      k ≤ H ∧ m*k ≤ M := by
  let k := (L*p+(q-1))/q
  have e := (minimum (L*p) q pos).1
  constructor
  · rintro ⟨P,h,u,plan⟩
    have ok := (joint a b c lag P L p q pos).mp plan
    have sm := (e P).mpr ok.2
    exact ⟨ok.1,Nat.le_trans sm h,Nat.le_trans (Nat.mul_le_mul_left _ sm) u⟩
  · rintro ⟨ok,h,u⟩
    exact ⟨k,h,u,(joint a b c lag k L p q pos).mpr ⟨ok,(e k).mp (Nat.le_refl _)⟩⟩

/- Stronger execution convention: every input token is already
   available at job START. Shifting startup by L preserves the rate. -/
def Ready {J : Type} (a b c : J → Nat) (lag L : Nat) (N : Nat → Nat) :=
  ∀ j t, c j * N (t+L) ≤ b j * (t-lag) + a j

theorem startJoint {J : Type} (a b c : J → Nat) (lag P L p q : Nat) (pos : 0<q) :
    (∃ N, Ready a b c lag L N ∧ Lanes P L N ∧ Sustains N p q) ↔
      (∀ j, c j*p ≤ q*b j) ∧ L*p ≤ q*P := by
  constructor
  · rintro ⟨N,h,l,r⟩
    exact (joint a b c lag P L p q pos).mp
      ⟨N,⟨l.1,fun j t => Nat.le_trans
        (Nat.mul_le_mul_left _ (l.1.2 t _ (Nat.le_add_right t L))) (h j t)⟩,l,r⟩
  · rintro ⟨rows,row⟩
    refine ⟨_,?_,schedule pos row (lag+L) (Nat.le_add_left _ _),beatRate _ _ _ pos⟩
    intro j t
    have l := (beatFits a b c lag p q pos rows).2 j t
    unfold beat at *
    rw [show t+L-(lag+L) = t-lag by omega]
    exact l

/- Zero-duration slots impose no constraint in this model. A linear
   completion budget on an independent row still charges those jobs. -/
theorem instant (P : Nat) (N : Nat → Nat) (h : Clock N) : Lanes P 0 N := by
  exact ⟨h,fun _ bad => False.elim (Nat.not_lt_zero _ bad),
    (occupancy _ _ _).mpr (fun _ => Nat.le_add_right _ _)⟩

/- A prefix-area budget cannot certify burst feasibility. -/
def burst (t : Nat) := if t<4 then 0 else 2

theorem areaInsufficient :
    Clock burst ∧ (∀ t, 2*burst t ≤ t) ∧ ¬ Lanes 1 2 burst := by
  refine ⟨⟨rfl,?_⟩,?_,?_⟩
  · intro s t h
    unfold burst;split <;> split <;> omega
  · intro t;unfold burst;split <;> omega
  · intro h
    exact (by decide : ¬ burst (2+2) ≤ burst 2 + 1) ((occupancy _ _ _).mp h.2.2 2)

end RCC18.Latency

#print axioms RCC18.Latency.sameSlot
#print axioms RCC18.Latency.occupancy
#print axioms RCC18.Latency.prefixBound
#print axioms RCC18.Latency.laneCut
#print axioms RCC18.Latency.schedule
#print axioms RCC18.Latency.joint
#print axioms RCC18.Latency.provision
#print axioms RCC18.Latency.startJoint
#print axioms RCC18.Latency.instant
#print axioms RCC18.Latency.areaInsufficient
