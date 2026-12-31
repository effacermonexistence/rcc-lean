import CaseStudy
/- What if work can consume an arrival in the SAME tick, while the buffer
is empty whenever sampled? Drain is potential service, not an exact energy
account. No scheduling priority between use and discharge is required. -/
namespace Burst
open Release Residual
structure ValidNow (p : Plant) (i a b : Nat) : Prop where
  init : p.stock 0 ≤ i
  gain : ∀ t, p.injected t ≤ a
  drain : ∀ t, b ≤ p.drained t
  next : ∀ t, p.stock (t+1) ≤ p.stock t + p.injected t - p.drained t
  live : ∀ t, p.active t=true → 0<p.stock t+p.injected t

theorem widen {p : Plant} {i a b : Nat} (v : Valid p i a b) : ValidNow p i a b :=
  ⟨v.init,v.inflow,v.sink,v.balance,fun t h => by have := v.needs t h;omega⟩

theorem reduce {p : Plant} {i b : Nat} (v : ValidNow p i 0 b) : Valid p i 0 b :=
  ⟨v.init,v.gain,v.drain,v.next,fun t h => by have := v.live t h;have := v.gain t;omega⟩

def flash (d b : Nat) : Plant :=
  ⟨fun _ => 0,fun t => decide (t=d),fun t => if t=d then 1 else 0,fun _ => b⟩

theorem emptyPulse (i a b d : Nat) (h : 0<a) :
    ValidNow (flash d b) i a b ∧ (∀ t, (flash d b).stock t=0) ∧
    (∀ t, t<d → (flash d b).active t=false) ∧ (flash d b).active d=true := by
  refine ⟨⟨by simp [flash],?_,fun _ => Nat.le_refl _,fun _ => Nat.zero_le _,?_⟩,
    fun _ => rfl,?_,by simp [flash]⟩
  · intro t;simp [flash];split <;> omega
  · intro t h;simp [flash] at h;subst t;simp [flash]
  intro t lt;simp [flash,show t≠d by omega]

def guaranteedNow (i a b d : Nat) := ∀ p, ValidNow p i a b → silentBy p d

theorem exact (i a b d : Nat) :
    guaranteedNow i a b d ↔ a=0 ∧ i≤d*b := by
  constructor
  · intro g
    have z : a=0 := by
      apply Classical.byContradiction;intro h
      obtain ⟨v,_,_,pulse⟩ := emptyPulse i a b d (by omega)
      exact Bool.noConfusion ((g _ v d (by omega)).symm.trans pulse)
    subst a
    have u : guaranteed i 0 b d := fun p h => g p (widen h)
    exact ⟨rfl,by simpa using ((cutoff ..).mp u).2⟩
  rintro ⟨rfl,k⟩ p v
  exact (cutoff ..).mpr ⟨by omega,by simpa using k⟩ p (reduce v)

theorem separation (d : Nat) :
    guaranteed 0 1 3 d ∧ ¬guaranteedNow 0 1 3 d := by
  rw [cutoff,exact];simp

-- Profile actually executed by the registry. A positive bound is not
-- a guarantee of an exposed path, but cannot certify its absence here.
def check (r : Registry) (u : Context) (f : CaseFile) :=
  if Service.strictReason r u f=0 ∧ f.inflow≠0 then 8 else Service.strictReason r u f

theorem profile {r : Registry} {u : Context} {f : CaseFile} :
    check r u f=0 ↔ Requirements r u f ∧ guaranteedNow f.initial f.inflow f.drain 0 := by
  rw [exact,← exactDecision,Nat.zero_mul,Nat.le_zero]
  have h := @Service.strictIff r u f
  unfold check
  split
  · rename_i a
    simp [a.2]
  · rename_i a
    exact ⟨fun p => ⟨(h.mp p).1,Classical.byContradiction (fun n => a ⟨p,n⟩),(h.mp p).2⟩,
      fun p => h.mpr ⟨p.1,p.2.2⟩⟩

def allowed : CaseFile := {CaseStudy.file with inflow:=0}
theorem decision :
    check CaseStudy.registry CaseStudy.ctx allowed=0 ∧
    Service.strictReason CaseStudy.registry CaseStudy.ctx CaseStudy.file=0 ∧
    check CaseStudy.registry CaseStudy.ctx CaseStudy.file=8 := by decide +kernel

end Burst
