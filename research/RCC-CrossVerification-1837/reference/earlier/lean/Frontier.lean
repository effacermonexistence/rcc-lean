import VCausal
namespace Challenge.Frontier
open RCC16 (Stream)
open RCC18.Resource RCC18.Time RCC18.System RCC18.Latency RCC18.Causal
open RCC14.Deadline (oddFan width band)
def bill : Nat → Nat
  | 0 => 0
  | n+1 => bill n + (if oddFan n=3 then 2 else 0)
theorem clock : Clock bill := by
  refine ⟨rfl,fun s t h => ?_⟩
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [bill];exact Nat.le_trans ih (Nat.le_add_right ..)
theorem enough : Now bill := by
  apply (noPreview _).mpr
  intro i
  unfold inc
  rw [bill,Nat.add_sub_cancel_left]
  unfold oddFan;split <;> decide
theorem least {d : Stream} (c : Clock d) (p : Now d) (n : Nat) : bill n≤d n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have a := (noPreview _).mp p i
    have b : d i ≤ d (i+1) := c.2 i _ (Nat.le_succ _)
    rw [bill];split
    · rename_i e;rw [e] at a
      have : 2≤inc d i := (Nat.le_of_not_lt (fun t => by
        have l := Nat.pow_le_pow_right (show 0<2 by decide) (show inc d i≤1 by omega)
        omega))
      unfold inc at this;omega
    · omega
theorem ratio (n : Nat) : 3^(bill n) = width n * width n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [bill,Nat.pow_add,ih,widthStep]
    unfold oddFan;split
    · simp only [if_true,show 3^2=3*3 from rfl];ac_rfl
    · simp

theorem linear (n : Nat) : 5*n ≤ 4*(bill n+2) := by
  have p (m : Nat) : (3^5)^m ≤ (2^8)^m :=
    Nat.pow_le_pow_left (by decide) _
  have q := Nat.mul_le_mul (band n).2 (band n).2
  rw [←Nat.pow_add,Nat.mul_mul_mul_comm,←ratio,show 3*3=3^2 from rfl,←Nat.pow_add] at q
  have a := Nat.pow_le_pow_left q 5
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm (2+bill n)] at a
  have h := p (2+bill n)
  rw [←Nat.pow_mul,←Nat.pow_mul] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans a h)
  omega

def Service (B U : Stream) (P L : Nat) (N : Stream) :=
  Lanes P L N ∧ (∀ t, N t≤U t) ∧ ∃ d, Clock d ∧ Now d ∧ ∀ t, d (N t)≤B t
theorem replace (B U : Stream) (P L : Nat) (N : Stream) :
    Service B U P L N ↔ Lanes P L N ∧ ∀ t, N t≤U t ∧ bill (N t)≤B t := by
  constructor
  · rintro ⟨l,h,d,c,f,p⟩
    exact ⟨l,fun t => ⟨h t,Nat.le_trans (least c f _) (p t)⟩⟩
  · rintro ⟨l,h⟩
    exact ⟨l,fun t => (h t).1,bill,clock,enough,fun t => (h t).2⟩
def ceilingFor (B U X : Stream) := ∀ t n, n ≤ X t ↔ n≤U t ∧ bill n≤B t
theorem attainment {B U X : Stream} (x : Clock X) (cx : ceilingFor B U X)
    (P L p q : Nat) (l : 0<L) :
    (∃ N, Service B U P L N ∧ Sustains N p q) ↔ Sustains X p q ∧ L*p≤q*P := by
  constructor
  · rintro ⟨N,g,t⟩
    obtain ⟨lanes,u⟩ := (replace ..).mp g
    exact ⟨monotoneRate t (fun i => (cx i _).mpr (u i)),cut 0 P L t (laneCut lanes)⟩
  · intro h
    obtain ⟨lanes,u⟩ := valid X x P L l
    exact ⟨fill X P L,(replace ..).mpr ⟨lanes,fun t => (cx t _).mp (u t)⟩,
      (fillRate X x P L p q l).mpr h⟩

theorem loss {U : Stream} {P L p q : Nat} (a : ∃ N, Service id U P L N ∧ Sustains N p q) :
    5*p≤q*4 := by
  obtain ⟨N,h,g⟩ := a
  apply cut 8 4 5 g
  intro t
  have u := (((replace ..).mp h).2 t).2
  have := linear (N t)
  simp only [id] at u;omega
theorem invalidTransfer :
    (∃ N, RCC18.EndToEnd.Operational id (id : RCC17.Path → RCC17.Path) 1 id id 1 1 N ∧
      Sustains N 1 1) ∧ ¬∃ N, Service id id 1 1 N ∧ Sustains N 1 1 := by
  have x : Clock id := ⟨rfl,fun _ _ e => e⟩
  have z : Sustains id 1 1 := boundedDeficit 0 (fun t => Nat.le_refl _)
  exact ⟨(RCC18.EndToEnd.frontier _ _ _ (fun y => ⟨y,rfl⟩) _ _ x x _ _ _ _
      (by decide) (by decide)).mpr
        ⟨(RCC17.oneHint _ _).mpr (fun _ _ e => e),z,z,by decide⟩,fun e => (by have := loss e;omega)⟩

/- Earlier cumulative supply can be worse under causal arrivals. -/
def shifted (i : Nat) := 2*i + if i=1 then 1 else 0
theorem earlierWorse :
    Clock shifted ∧ (∀ t, smooth id t ≤ shifted t) ∧ Now (smooth id) ∧ ¬Now shifted := by
  refine ⟨⟨rfl,?_⟩,?_,?_,?_⟩
  · intro a b le;unfold shifted;split <;> split <;> omega
  · intro t;unfold shifted smooth id;omega
  · apply (noPreview _).mpr
    intro i
    have e : inc (smooth id) i=2 := by unfold inc smooth id;omega
    rw [e];unfold oddFan;split <;> decide
  · intro h
    exact (by decide : ¬oddFan 1 ≤ 2^(inc shifted 1)) ((noPreview _).mp h 1)

/- Construct the maximizing envelope, not just a conditional optimality check. -/
def affordable (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if bill (n+1) ≤ b then n+1 else affordable b n
theorem largest (b m n : Nat) :
    n ≤ affordable b m ↔ n≤m ∧ bill n≤b := by
  induction m with
  | zero =>
    constructor
    · intro h
      have : n=0 := Nat.eq_zero_of_le_zero h
      simp [this,bill]
    · exact fun h => h.1
  | succ m ih =>
    rw [affordable]
    split
    · rename_i p
      exact ⟨fun h => ⟨h,Nat.le_trans (clock.2 _ _ h) p⟩,fun h => h.1⟩
    · rename_i p
      rw [ih];constructor
      · exact fun h => ⟨by omega,h.2⟩
      · intro a
        have ne : n≠m+1 := by intro e;rw [e] at a;omega
        exact ⟨by omega,a.2⟩
def bank (B U : Stream) (t : Nat) := affordable (B t) (U t)
theorem bankClock {B U : Stream} (b : Clock B) (u : Clock U) : Clock (bank B U) := by
  refine ⟨by simp [bank,u.1,affordable],?_⟩
  intro s t p
  have w := (largest (B s) (U s) _).mp (Nat.le_refl _)
  exact (largest _ _ _).mpr ⟨Nat.le_trans w.1 (u.2 _ _ p),Nat.le_trans w.2 (b.2 _ _ p)⟩
theorem optimumNow {B U : Stream} (b : Clock B) (u : Clock U)
    (P L p q : Nat) (l : 0<L) :
    ((∃ N, Service B U P L N ∧ Sustains N p q) ↔
       Sustains (fill (bank B U) P L) p q) ∧ Service B U P L (fill (bank B U) P L) := by
  have x := bankClock b u
  have cx : ceilingFor B U (bank B U) := fun _ _ => largest _ _ _
  obtain ⟨lanes,w⟩ := valid _ x P L l
  exact ⟨(attainment x cx P L p q l).trans (fillRate _ x P L p q l).symm,
    (replace ..).mpr ⟨lanes,fun t => (cx _ _).mp (w t)⟩⟩

end Challenge.Frontier

#print axioms Challenge.Frontier.clock
#print axioms Challenge.Frontier.enough
#print axioms Challenge.Frontier.least
#print axioms Challenge.Frontier.ratio
#print axioms Challenge.Frontier.linear
#print axioms Challenge.Frontier.replace
#print axioms Challenge.Frontier.attainment
#print axioms Challenge.Frontier.loss
#print axioms Challenge.Frontier.invalidTransfer
#print axioms Challenge.Frontier.earlierWorse
#print axioms Challenge.Frontier.largest
#print axioms Challenge.Frontier.bankClock
#print axioms Challenge.Frontier.optimumNow
