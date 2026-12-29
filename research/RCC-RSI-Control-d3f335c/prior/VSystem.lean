import VBoundary
import VLatency
namespace RCC18.System
open RCC18.Resource RCC18.Latency RCC18.Boundary
open RCC16 (Stream)

/- X t is a cumulative completion ceiling; L positive in the recursion.
   Work can be prepared in advance. A strict release-time model needs its
   own shifted ceiling. -/
def fill (X : Stream) (P L : Nat) (t : Nat) : Nat :=
  if _h : 0 < L ∧ L ≤ t then min (X t) (fill X P L (t-L) + P) else 0
termination_by t
decreasing_by omega

theorem step (X : Stream) (P L : Nat) (l : 0<L) (s : Nat) :
    fill X P L (s+L) = min (X (s+L)) (fill X P L s+P) := by
  rw [fill,dif_pos ⟨l,by omega⟩,Nat.add_sub_cancel]

theorem valid (X : Stream) (hc : Clock X) (P L : Nat) (l : 0<L) :
    Lanes P L (fill X P L) ∧ ∀ t, fill X P L t ≤ X t := by
  have warm (t) (le : t<L) : fill X P L t=0 := by rw [fill,dif_neg (by omega)]
  refine ⟨⟨⟨warm _ l,?_⟩,warm,(occupancy _ _ _).mpr (fun t => ?_)⟩,?_⟩
  · intro i j h
    induction j using Nat.strongRecOn generalizing i with
    | ind j ih =>
      by_cases low : i<L
      · rw [warm _ low];omega
      have small := ih (j-L) (by omega) (i-L) (by omega)
      rw [fill,dif_pos ⟨l,by omega⟩,fill.eq_1 X P L j,dif_pos ⟨l,by omega⟩]
      have := hc.2 _ _ h;omega
  · rw [step _ _ _ l];omega
  · intro t;rw [fill];split <;> omega

theorem dominates (X N : Stream) (P L C : Nat) (l : 0<L)
    (lanes : Lanes P L N) (bound : ∀ t, N t ≤ X t + C) :
    ∀ t, N t ≤ fill X P L t + C := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [fill];split
    · have u := (occupancy _ _ _).mp lanes.2.2 (t-L)
      rw [Nat.sub_add_cancel (by omega : L≤t)] at u
      have := ih (t-L) (by omega)
      have := bound t
      omega
    · rw [lanes.2.1 t (by omega)];omega

theorem fillRate (X : Stream) (hc : Clock X) (P L p q : Nat) (l : 0<L) :
    Sustains (fill X P L) p q ↔ Sustains X p q ∧ L*p ≤ q*P := by
  obtain ⟨v,le⟩ := valid X hc P L l
  constructor
  · exact fun r => ⟨monotoneRate r le,cut 0 P L r (laneCut v)⟩
  rintro ⟨r,row⟩ k
  obtain ⟨T,h⟩ := r k
  let C := p*(T+L)*k
  have b (t) : p*t*k ≤ q*fill X P L t*k + t + C - min t C := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases low : t≤T+L
      · have a : p*t*k ≤ C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ low)
        omega
      have more := ih (t-L) (by omega)
      have a := Nat.mul_le_mul_right k row
      have dt : p*t*k = p*(t-L)*k+L*p*k := by
        rw [Nat.mul_comm L p,←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel (by omega : L≤t)]
      have base := h t (by omega)
      rw [fill,dif_pos ⟨l,by omega⟩]
      by_cases c : X t ≤ fill X P L (t-L)+P
      · rw [Nat.min_eq_left c];omega
      · rw [Nat.min_eq_right (by omega : fill X P L (t-L)+P ≤ X t)]
        rw [Nat.mul_add,Nat.add_mul]
        omega
  refine ⟨C,fun t h' => ?_⟩
  have e := b t
  rw [Nat.min_eq_right h'] at e
  omega

theorem noBurst (X : Stream) (c : Clock X) (i j : Nat) (le : i≤j) :
    completed X j + X i ≤ completed X i + X j := by
  by_cases z : completed X j ≤ completed X i
  · have := c.2 i j le;omega
  have a := ((completion X c).2 i).2
  have b := ((completion X c).2 j).1
  have d := increasing (completed X i+1) (completed X j) (by omega)
  unfold Boundary.profile Time.smooth at a b
  omega

def Envelope (B U : Stream) : Stream := fun t => min (B t) (U t)
def Plan (B U : Stream) (P L : Nat) (N : Stream) :=
  FitsClock B N ∧ Lanes P L N ∧ ∀ t, N t ≤ U t

theorem attainable (B U : Stream) (b : Clock B) (u : Clock U) (P L : Nat) (l : 0<L) :
    Plan B U P L (completed (fill (Envelope B U) P L)) := by
  have h : Clock (Envelope B U) :=
    ⟨by simp [Envelope,b.1],fun i j e => by have := b.2 _ _ e;have := u.2 _ _ e;unfold Envelope;omega⟩
  obtain ⟨v,r⟩ := valid _ h P L l
  obtain ⟨c,q⟩ := completion _ v.1
  have le (t) : completed (fill (Envelope B U) P L) t ≤ fill (Envelope B U) P L t :=
    Nat.le_trans (Nat.le_add_right _ _) (q t).1
  refine ⟨⟨c,Boundary.profile,1,witness.1,witness.2,fun t =>
    Nat.le_trans (q t).1 (Nat.le_trans (r t) (Nat.min_le_left _ _))⟩,
    ⟨c,fun t e => Nat.eq_zero_of_le_zero (Nat.le_trans (le t) (Nat.le_of_eq (v.2.1 t e))),
      (occupancy _ _ _).mpr ?_⟩,fun t =>
      Nat.le_trans (le _) (Nat.le_trans (r t) (Nat.min_le_right _ _))⟩
  intro s
  have := noBurst _ v.1 s (s+L) (by omega)
  have := (occupancy _ _ _).mp v.2.2 s
  omega

theorem envelopeRate (B U : Stream) (p q : Nat) :
    Sustains (Envelope B U) p q ↔ Sustains B p q ∧ Sustains U p q := by
  refine ⟨fun h => ⟨monotoneRate h (fun t => Nat.min_le_left _ _),
    monotoneRate h (fun t => Nat.min_le_right _ _)⟩,?_⟩
  rintro ⟨x,y⟩ k
  obtain ⟨a,f⟩ := x k
  obtain ⟨c,g⟩ := y k
  refine ⟨a+c,fun t e => ?_⟩
  unfold Envelope
  rcases Nat.le_total (B t) (U t) with h|h
  · rw [Nat.min_eq_left h];exact f _ (by omega)
  · rw [Nat.min_eq_right h];exact g _ (by omega)

/- A single explicit optimizer for all rational cuts, with one fixed K=1.
   The upper bound permits an arbitrary finite preamble per policy. -/
theorem optimum (B U : Stream) (b : Clock B) (u : Clock U) (P L p q : Nat)
    (l : 0<L) (pos : 0<q) :
    ((∃ N, Plan B U P L N ∧ Sustains N p q) ↔
      (Sustains B p q ∧ Sustains U p q) ∧ L*p ≤ q*P) ∧
    (Sustains (completed (fill (Envelope B U) P L)) p q ↔
      (Sustains B p q ∧ Sustains U p q) ∧ L*p ≤ q*P) := by
  have hc : Clock (Envelope B U) :=
    ⟨by simp [Envelope,b.1],fun i j e => by have := b.2 _ _ e;have := u.2 _ _ e;unfold Envelope;omega⟩
  have v := (valid _ hc P L l).1
  have eq := (sameRate v.1 pos).trans (fillRate _ hc P L p q l)
  rw [envelopeRate] at eq
  refine ⟨⟨?_,fun h => ⟨_,attainable B U b u P L l,eq.mpr h⟩⟩,eq⟩
  rintro ⟨N,⟨a,t,e⟩,r⟩
  exact ⟨⟨(Boundary.exact B b p q pos).mp ⟨N,a,r⟩,monotoneRate r e⟩,cut 0 P L r (laneCut t)⟩
end RCC18.System

#print axioms RCC18.System.step
#print axioms RCC18.System.valid
#print axioms RCC18.System.dominates
#print axioms RCC18.System.fillRate
#print axioms RCC18.System.noBurst
#print axioms RCC18.System.attainable
#print axioms RCC18.System.envelopeRate
#print axioms RCC18.System.optimum
