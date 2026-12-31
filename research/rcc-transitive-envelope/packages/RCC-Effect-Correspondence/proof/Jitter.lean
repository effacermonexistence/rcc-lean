import ScopeLaw
namespace Jitter

-- Nonnegative integral units after shifting the phase origin.
-- The observation time for frame i is i*period + e_i in a closed band
-- [0,spread]. For centered jitter ±J set spread=2*J. Up to missed
-- consecutive frames can be absent. The incident interval is open.
def covers (period spread missed width : Nat) :=
  ∀ (sample : Nat → Nat) (valid : Nat → Prop),
  (∀ i, i*period ≤ sample i ∧ sample i ≤ i*period + spread) →
  (∀ i, ∃ j, i≤j ∧ j≤i+missed ∧ valid j) →
  ∀ start, ∃ i, valid i ∧ start < sample i ∧ sample i < start+width

theorem exact (period spread missed width : Nat) (pos : 0<period) :
    covers period spread missed width ↔ (missed+1)*period+spread<width := by
  constructor
  · intro all
    let t := fun i : Nat => if i=0 then 0 else i*period+spread
    let ok := fun i : Nat => i=0 ∨ missed+1≤i
    have a : ∀ i, i*period≤t i ∧ t i≤i*period+spread := by
      intro i;unfold t
      split
      · subst i;simp
      omega
    have b : ∀ i, ∃ j, i≤j ∧ j≤i+missed ∧ ok j := by
      intro i
      by_cases first : i=0
      · exact ⟨i,by omega,by omega,Or.inl first⟩
      exact ⟨i+missed,by omega,by omega,Or.inr (by omega)⟩
    obtain ⟨i,k,l,r⟩ := all t ok a b 0
    rcases k with e|e
    · simp [t,e] at l
    have m := Nat.mul_le_mul_right period e
    simp [t,show i≠0 by omega] at r
    omega
  intro ample sample valid bound miss s
  let j := s/period+1
  obtain ⟨i,g,k,b⟩ := miss j
  have lo : s<j*period := by
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have up : (j+missed)*period≤s+(missed+1)*period := by
    unfold j
    rw [show s/period+1+missed=s/period+(missed+1) by omega,Nat.add_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have left := Nat.mul_le_mul_right period g
  have right := Nat.mul_le_mul_right period k
  have q := bound i
  exact ⟨i,b,by omega,by omega⟩

theorem edge :
    ¬covers 10 4 1 24 ∧ covers 10 4 1 25 := by
  rw [exact _ _ _ _ (by decide),exact _ _ _ _ (by decide)];decide

-- Event capture independent of polling time: a durable, unreset
-- single alarm bit detects existence but cannot count or identify events.
def latched (fire : Nat → Bool) : Nat → Bool
  | 0 => false
  | j+1 => latched fire j || fire j

theorem hold (fire : Nat → Bool) (n : Nat) :
    latched fire n=true ↔ ∃ j, j<n ∧ fire j=true := by
  induction n with
  | zero => simp [latched]
  | succ n ih =>
    rw [latched,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,p,k⟩|t)
      · exact ⟨i,by omega,k⟩
      exact ⟨n,by omega,t⟩
    rintro ⟨i,p,k⟩
    by_cases g : i=n
    · subst i;exact Or.inr k
    exact Or.inl ⟨i,by omega,k⟩

theorem countsLost :
    latched (fun j => decide (j=0)) 2=latched (fun _ => true) 2 ∧
    (fun j : Nat => decide (j=0)) 1≠true := by decide
end Jitter
