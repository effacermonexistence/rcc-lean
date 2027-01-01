import Reading
import Geometry

/- UCT, not the constant-parameter UCEQ. A=1, B=0. Integer observation
   times t>=2. The intended real interpretation is p/q = exp(k(t)).
   Here the arithmetic is exact in numerators and denominators. -/
namespace AtlasGauge

structure Law where
  alpha : Nat → Nat
  p : Nat → Nat
  q : Nat → Nat

def num (l : Law) (t : Nat) := t^(l.alpha t) * (l.p t)^t
def den (l : Law) (t : Nat) := (l.q t)^t
def shift (l : Law) (b : Nat → Nat) : Law :=
  ⟨fun t => l.alpha t + t*b t, l.p, fun t => l.q t * t^(b t)⟩
def same (l r : Law) (t : Nat) := num l t * den r t = num r t * den l t

theorem invariance (l : Law) (b : Nat → Nat) (t : Nat) :
    same l (shift l b) t := by
  unfold same num den
  simp only [shift,Nat.pow_add,Nat.mul_pow,←Nat.pow_mul]
  rw [Nat.mul_comm (b t) t]
  ac_rfl

def growth : Law := ⟨id,id,fun _ => 1⟩
def decline : Law := ⟨fun t => 3*t,fun _ => 1,id⟩
def curve (t : Nat) := t^(2*t)
def above (l : Law) (t : Nat) := l.q t < l.p t

theorem observation (t : Nat) :
    num growth t=curve t*den growth t ∧ num decline t=curve t*den decline t := by
  simp only [num,den,growth,decline,id_eq,curve, Nat.one_pow,Nat.mul_one]
  rw [show 3*t=2*t+t by omega,Nat.pow_add,show 2*t=t+t by omega,Nat.pow_add]
  exact ⟨rfl,rfl⟩

theorem opposite (t : Nat) (ht : 2≤t) :
    above growth t ∧ decline.p t<decline.q t ∧
    0<den growth t ∧ 0<den decline t ∧ same growth decline t := by
  obtain ⟨a,b⟩ := observation t
  refine ⟨show 1<t by omega,show 1<t by omega,Nat.pow_pos (by exact Nat.zero_lt_one),
    Nat.pow_pos (show 0<t by omega),?_⟩
  unfold same
  rw [a,b];ac_rfl

-- For these two cases the quotient is exact; integer division
-- does not discard any fractional information.
def law (s : Bool) := if s then growth else decline
def record (s : Bool) (n : Nat) := num (law s) (n+2) / den (law s) (n+2)
theorem exactRecord (s : Bool) (n : Nat) : record s n = curve (n+2) := by
  have h := opposite (n+2) (by omega)
  have o := observation (n+2)
  cases s
  · change num decline _ / den decline _ = _
    rw [o.2,Nat.mul_comm,Nat.mul_div_cancel_left _ h.2.2.2.1]
  change num growth _ / den growth _ = _
  rw [o.1,Nat.mul_comm,Nat.mul_div_cancel_left _ h.2.2.1]

theorem identical : record false = record true := by
  funext n
  rw [exactRecord,exactRecord]

theorem noClassifier :
    ¬Spine.realizable (OriginSpine.instant record (fun s b => b=s)) := by
  rw [OriginSpine.foundation]
  intro h;exact Bool.false_ne_true (h false true identical)

-- Even granting the entire curve to a binary REVAS gate before it
-- chooses a sign, it cannot both gain on one and avoid the other risk.
def problem : RCC.REVAS.Trial Bool Bool where
  base _ := false
  candidate _ := true
  valid s a := a=s

theorem noFullRepair : ¬ RCC.REVAS.FullRepair problem record := by
  rw [RCC.REVAS.fullRepair_iff]
  intro h
  exact h true false ⟨Bool.false_ne_true,rfl⟩ ⟨rfl,Ne.symm Bool.false_ne_true⟩ identical.symm

theorem namedParametersHelp :
    AtlasCosmos.Retains (AtlasCosmos.joint record (fun s => (law s).alpha 2)) id := by
  apply (AtlasCosmos.hypothesis_criterion ..).mpr
  intro x y e
  have a := congrArg Prod.snd e
  cases x <;> cases y <;> simp [AtlasCosmos.joint,law,growth,decline] at a ⊢
end AtlasGauge
