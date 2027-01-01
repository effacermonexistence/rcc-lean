import Regime

namespace Nine.Repair
open Nine.ISEI Nine.Sep Nine.Bridge Nine.Regime

-- Neither the dominant known-case horizon nor any constant multiple
-- covers the unannounced family uniformly over all P and e.
theorem noFixedFactor (c : Nat) :
    ∃ P N, 0<P ∧ recover P N 0 0 ∧ recover 1 N P 0 ∧
      ¬ unified (demo P P) (c*N) ∧ unified (demo P P) ((P+1)*P) := by
  let P := 2*c+2
  have pos : 0<P := by unfold P;omega
  have g : 1<P := by unfold P;omega
  have first : plainLength P ≤ 2*P+1 := by unfold plainLength;split <;> omega
  have u : 2*P+1≤(P+1)*P := by
    have a := Nat.mul_le_mul_left P (by omega : 1≤P)
    rw [Nat.mul_one] at a
    have v : 2*P≤P*P := by
      exact Nat.mul_le_mul_right _ g
    rw [Nat.add_mul P 1 P,Nat.one_mul];omega
  have v : c*(2*P+1)<(P+1)*P := by
    have a : P*P=(2*c)*P+2*P := by rw [←Nat.add_mul]
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm c 2,Nat.add_mul P 1 P,Nat.one_mul,a]
    have := show c<P by unfold P;omega
    omega
  refine ⟨P,2*P+1,pos,?_,?_,?_,?_⟩
  · rw [exactWindow P _ _ _ pos];exact first
  · rw [exactWindow _ _ _ _ (by decide)]
    simp [needed,show 2*P≠0 by omega]
  · exact fun ok => Nat.not_le_of_gt v (((twoModes P P _ pos).mp ok).2.2)
  exact (twoModes P P _ pos).mpr ⟨Nat.le_trans first u,u,Nat.le_refl _⟩

-- Unknown but finite period and total corruptions: pointwise eventual
-- recovery even though no time works for the entire family. Choose the
-- least budget that can explain the prefix, not the true hidden budget.
def possible (n : Nat) (o : Fin n → Option Bool) (k : Nat) :=
  0<k ∧ ∃ x z, admitted k x ∧ faithful x z n k k ∧ cue z n=o

theorem eventually :
    ∃ f : (n : Nat) → (Fin n → Option Bool) → Bit,
      ∀ k, 0<k → ∀ x z, admitted k x → (∀ n, faithful x z n k k) →
      ∀ n≥needed k k k, f n (cue z n)=x := by
  classical
  have best (n o) (p : ∃ k, possible n o k) := Nine.TDR.least _ p
  let pick (n o) (p : ∃ k, possible n o k) := Classical.choose (best n o p)
  have valid (n o) (p : ∃ k, possible n o k) : possible n o (pick n o p) :=
    (Classical.choose_spec (best n o p)).1
  let f := fun n o => if p : ∃ k, possible n o k then
    Classical.choose (valid n o p).2 else flat
  refine ⟨f,?_⟩
  intro k pos x z a h n size
  have witness : possible n (cue z n) k := ⟨pos,x,z,a,h n,rfl⟩
  have ex : ∃ j, possible n (cue z n) j := ⟨k,witness⟩
  have small : pick n _ ex ≤ k := (Classical.choose_spec (best n _ ex)).2 k witness
  simp only [f,dif_pos ex]
  obtain ⟨v,⟨p,m,l,t⟩,⟨i,j⟩,same⟩ := Classical.choose_spec (valid n _ ex).2
  obtain ⟨decode,ok⟩ := (exactWindow _ _ _ _ pos).mpr size
  have seen := ok _ v ⟨p,m,Nat.le_trans l small,t⟩ ⟨Nat.le_trans i small,Nat.le_trans j small⟩
  rw [same,ok x z a (h n)] at seen
  exact seen.symm

-- A rhythmic identifier only restores full behavior after an
-- independently supplied sufficiency condition on the reference.
open AtlasMind.ISEI
theorem actionBridge {S A : Type} [Nonempty S] (step : S → A → S)
    (read : S → Profile) (signature : S → Bit)
    (sufficesFor : ∀ x y, signature x=signature y → ∀ u,
       read (replay step x u)=read (replay step y u))
    {I : Type} (b : I → Budget) (pos : ∀ i, 0<(b i).period)
    (n : Nat) (enough : ∀ i j, price (b i) (b j)≤n) :
    ∃ boot : (Fin n → Option Bool) → S, ∀ i x z,
      fits (b i) n (signature x) z → ∀ u,
      read (replay step (boot (cue z n)) u)=read (replay step x u) := by
  classical
  obtain ⟨dec,k⟩ := (unannouncedIff b pos n).mpr enough
  let init := fun o => if p : ∃ s, signature s=dec o then
    Classical.choose p else Classical.choice (inferInstance : Nonempty S)
  refine ⟨init,?_⟩
  intro i x z h
  have e := k i _ _ h
  have p : ∃ s, signature s=dec (cue z n) := ⟨x,e.symm⟩
  apply sufficesFor
  simp only [init,dif_pos p]
  exact (Classical.choose_spec p).trans e
end Nine.Repair
