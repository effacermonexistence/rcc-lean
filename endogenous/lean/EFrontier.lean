import ETapes
import ETiming
namespace RCC17.Frontier

/- Truth takes any one of n possible values on a single old observation.
   b reports. l candidates per report. An unconstrained trusted chooser
   sees which value is true. No computational efficiency is promised. -/
def Lists (n b l : Nat) :=
  ∃ (e : Fin n → Fin b) (s : Fin n → Fin l),
    ∀ i j, e i=e j → s i=s j → i=j

theorem exactLists (n b l : Nat) :
    Lists n b l ↔ n ≤ b*l := by
  constructor
  · rintro ⟨e,s,h⟩
    have t := Tapes.strip (fun _ : Fin n => True) e s (fun i j _ _ => h i j)
    rw [copies] at t
    simpa [Tapes.slots] using t
  · intro h
    by_cases pos : 0<l
    · have le (i : Fin n) : i.val/l < b :=
        (Nat.div_lt_iff_lt_mul pos).mpr (Nat.lt_of_lt_of_le i.isLt h)
      refine ⟨fun i => ⟨_,le i⟩,fun i => ⟨_,Nat.mod_lt i.val pos⟩,?_⟩
      intro i j u v
      have div : i.val/l=j.val/l := congrArg Fin.val u
      have md : i.val%l=j.val%l := congrArg Fin.val v
      apply Fin.ext
      exact (Nat.mod_add_div i.val l).symm.trans (by rw [div,md,Nat.mod_add_div])
    · have e : l=0 := by omega
      have f : n=0 := by simpa [e] using h
      subst n
      exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem bits (d b l : Nat) :
    Lists (2^d) (2^b) (2^l) ↔ d≤b+l := by
  rw [exactLists]
  exact ⟨Tapes.residual _ _ _,fun e => by
    rw [←Nat.pow_add];exact Nat.pow_le_pow_right (by decide) e⟩

theorem residualLaw (d b l : Nat) :
    Lists (2^d) (2^b) (2^l) ↔ d-b ≤ l := by rw [bits];omega

/- h independent r-bit verdicts have full Cartesian support. With q useful
   bits per tick, period p and latency lag, a grouped report by the cutoff
   has at most 2^((h*p-lag)*q) alternatives. This is a batch claim. -/
def backlog (r q p lag h : Nat) := h*r - (h*p-lag)*q

theorem batch (r q p lag h l : Nat) :
    Lists (2^(h*r)) (2^((h*p-lag)*q)) (2^l) ↔ backlog r q p lag h ≤ l :=
  residualLaw _ _ _

theorem drift (r q p lag h : Nat) :
    h*(r-p*q) ≤ backlog r q p lag h ∧
    backlog r q p lag h ≤ h*(r-p*q)+lag*q := by
  unfold backlog
  rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_assoc]
  omega

theorem stable (r q p lag : Nat) :
    (∃ l, ∀ h, backlog r q p lag h ≤ l) ↔ r ≤ p*q := by
  constructor
  · rintro ⟨l,h⟩
    by_cases e : r≤p*q
    · exact e
    · have t := Nat.le_trans (drift r q p lag (l+1)).1 (h (l+1))
      have := Nat.mul_le_mul_left (l+1) (show 1≤r-p*q by omega)
      rw [Nat.mul_one] at this
      omega
  · exact fun e => ⟨lag*q,fun h => by
      simpa [Nat.sub_eq_zero_of_le e] using (drift r q p lag h).2⟩

theorem simultaneous (r work q cpu p lag : Nat) (pos : 0<q) (posC : 0<cpu) :
    ((∃ l, ∀ h, backlog r q p lag h ≤ l) ∧
      (∃ t, ∀ n, Time.tandem (fun i => i*p) ((r+(q-1))/q) ((work+(cpu-1))/cpu) n + lag ≤ n*p+t))
    ↔ r ≤ p*q ∧ work ≤ p*cpu := by
  rw [stable]
  have e := Time.workUnits r work q cpu pos posC p
  constructor
  · rintro ⟨_,t,u⟩
    exact e.mp ⟨t,fun n => Nat.le_trans (Nat.le_add_right _ _) (u n)⟩
  · intro s
    obtain ⟨t,h⟩ := e.mpr s
    exact ⟨s.1,t+lag,fun n => by rw [←Nat.add_assoc];exact Nat.add_le_add_right (h n) _⟩

theorem growingUncertainty (h : Nat) : backlog 3 2 1 0 h = h := by
  simp [backlog];omega

theorem boundedButUncertain (h : Nat) : backlog 1 1 1 1 (h+1) = 1 := by
  simp [backlog];omega
end RCC17.Frontier

#print axioms RCC17.Frontier.exactLists
#print axioms RCC17.Frontier.bits
#print axioms RCC17.Frontier.residualLaw
#print axioms RCC17.Frontier.batch
#print axioms RCC17.Frontier.drift
#print axioms RCC17.Frontier.stable
#print axioms RCC17.Frontier.simultaneous
#print axioms RCC17.Frontier.growingUncertainty
#print axioms RCC17.Frontier.boundedButUncertain
