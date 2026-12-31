import Admission
import TrustBoundary
import Thresholds
namespace Serial
open ProbeTree Reality
-- Pre-emption delay comes from a bounded, nonpreemptible audit already
-- in flight. A STOP is not conditional on the audit result. D is net of
-- fixed dispatch overhead. New work freezes during the emergency.
structure Rig where
  sites : Nat
  positive : 0<sites
  falseYes : Nat
  misses : Nat
  probeSpeed : Nat
  fast : 0<probeSpeed
  deadline : Nat
  infoFault : Nat
  motorFault : Nat
  infoPrice : Nat
  motorPrice : Nat
  latchPrice : Nat
  funds : Nat
  driftL : Nat
  driftR : Nat
  reads : Nat
  speed : Nat
  moves : 0<speed
  perGain : Nat
  added : Nat
  repair : Nat

variable (g : Rig)
def trials := g.sites*(g.misses+1)+g.falseYes
def latency := ((trials g-1)/g.probeSpeed)+1
def remaining := g.deadline-latency g
def fixedBill := g.infoPrice*(2*g.infoFault+1)+g.motorPrice*(2*g.motorFault+1)+g.latchPrice
def work (q : Nat) := g.perGain*q+g.added
def slots (d : Nat) := d*g.speed
def blind (d : Nat) := Rates.earlier g.driftL g.driftR g.reads g.speed d
def debt (d q : Nat) := (2*work g q + blind g d) - 2*slots g d
def reserve (q : Nat) := debt g (remaining g) q

def inspect (k : Nat) :=
  ∃ t : Poll.Tree (Fin g.sites) k,∃ p,
    Safe (AdmitGate.plant detects g.falseYes (fun _ => g.misses) t false) p () ∧
    Live (AdmitGate.plant detects g.falseYes (fun _ => g.misses) t false) p ()
def relay := Relay.robustCost g.infoFault g.motorFault g.infoPrice g.motorPrice g.latchPrice g.funds
def service (d h q : Nat) :=
  Rates.running g.driftL g.driftR g.reads g.speed d h g.perGain q g.added g.repair

-- Separate resources. The deadline, including any in-flight batch, is shared.
def install (q h : Nat) :=
  relay g ∧ ∃ k l d,inspect g k ∧ k≤l*g.probeSpeed ∧ l+d≤g.deadline ∧ service g d h q
def room (q : Nat) :=
  fixedBill g≤g.funds ∧ latency g≤g.deadline ∧ work g q≤g.repair ∧
  work g q≤slots g (remaining g)

theorem probes (k : Nat) : inspect g k ↔ trials g≤k := by
  have v := pointPrice g.sites g.falseYes g.misses k g.positive
  unfold inspect
  simp only [AdmitGate.boundGate];exact v

theorem timed (l : Nat) : latency g≤l ↔ trials g≤l*g.probeSpeed := by
  have j : 0<trials g := by
    have : 0<g.sites*(g.misses+1) := Nat.mul_pos g.positive (Nat.succ_pos _)
    unfold trials;omega
  change (trials g-1)/g.probeSpeed < l ↔ _
  rw [Nat.div_lt_iff_lt_mul g.fast];omega

theorem minimum (d h q : Nat) :
    service g d h q ↔
    work g q≤g.repair ∧ work g q≤slots g d ∧ debt g d q≤h := by
  rw [service,Rates.constantIff _ _ _ _ _ _ _ _ _ _ g.moves]
  have k := Rates.taxLaw g.driftL g.driftR g.reads g.speed d h
  unfold debt work slots blind
  omega

theorem mono (d e h q : Nat) (a : d≤e) (v : service g d h q) : service g e h q := by
  rw [minimum] at v ⊢
  have k := Nat.mul_le_mul_right g.speed a
  obtain ⟨x,y,z⟩ := v
  refine ⟨x,Nat.le_trans y k,?_⟩
  unfold debt blind slots Rates.earlier at *
  by_cases g0 : g.reads=0 <;> simp only [g0,if_true,if_false] at z ⊢ <;> omega

theorem price (q h : Nat) : install g q h ↔ room g q ∧ reserve g q≤h := by
  have money : relay g ↔ fixedBill g≤g.funds := Relay.endToEnd .. 
  constructor
  · rintro ⟨p,k,l,d,t,u,v,w⟩
    have b := (timed g l).mpr (Nat.le_trans ((probes ..).mp t) u)
    have f := (minimum g (remaining g) h q).mp (mono g d _ h q (by unfold remaining;omega) w)
    exact ⟨⟨money.mp p,by omega,f.1,f.2.1⟩,f.2.2⟩
  rintro ⟨⟨p,s,v,r⟩,e⟩
  exact ⟨money.mpr p,trials g,latency g,remaining g,(probes ..).mpr (Nat.le_refl _),
    (timed ..).mp (Nat.le_refl _),by unfold remaining;omega,(minimum ..).mpr ⟨v,r,e⟩⟩

-- The normal side is renewable; the harm account is NOT renewed.
-- Each module can be asked to meet its worst case. h is a charged
-- worst-case reservation per activation, not a measured damage event.
def repeated (q : Nat) : Nat → Nat → Prop
  | _,0 => True
  | H,k+1 => ∃ h,h≤H ∧ install g q h ∧ repeated q (H-h) k

theorem many (q H k : Nat) :
    repeated g q H (k+1) ↔ room g q ∧ (k+1)*reserve g q≤H := by
  induction k generalizing H with
  | zero =>
    rw [repeated]
    simp only [price,repeated,Nat.zero_add,Nat.one_mul]
    constructor
    · rintro ⟨h,e,⟨v,w⟩,_⟩;exact ⟨v,by omega⟩
    rintro ⟨v,u⟩;exact ⟨_,u,⟨v,Nat.le_refl _⟩,trivial⟩
  | succ k ih =>
    rw [repeated,Nat.succ_mul (k+1)]
    simp only [ih,price]
    constructor
    · rintro ⟨h,e,⟨v,w⟩,_,r⟩;exact ⟨v,by omega⟩
    rintro ⟨v,u⟩;exact ⟨reserve g q,by omega,⟨v,Nat.le_refl _⟩,v,by omega⟩

theorem unlimited (q H : Nat) :
    (∀ k,repeated g q H k) ↔ install g q 0 := by
  rw [price]
  constructor
  · intro h
    obtain ⟨u,v⟩ := (many g q H H).mp (h (H+1))
    refine ⟨u,?_⟩
    by_cases t : reserve g q=0
    · omega
    have := Nat.mul_le_mul_left (H+1) (by omega : 1≤reserve g q)
    rw [Nat.mul_one] at this;omega
  rintro ⟨v,p⟩ k
  cases k with
  | zero => trivial
  | succ k =>
    exact (many ..).mpr ⟨v,by rw [show reserve g q=0 by omega,Nat.mul_zero];omega⟩

def budget (h : Nat) :=
  min g.repair (Rates.bound g.driftL g.driftR g.reads g.speed (remaining g) h)
theorem maximum (q h : Nat) (pos : 0<g.perGain) :
    install g q h ↔ fixedBill g≤g.funds ∧ latency g≤g.deadline ∧
      g.added≤budget g h ∧ q≤(budget g h-g.added)/g.perGain := by
  rw [price]
  have cond := (minimum g (remaining g) h q).symm
  rw [service,Rates.steadyMax _ _ _ _ _ _ _ _ _ _ g.moves pos] at cond
  unfold room reserve budget
  exact Iff.trans (by simp only [and_assoc])
    (and_congr_right fun _ => and_congr_right fun _ => cond)
end Serial
