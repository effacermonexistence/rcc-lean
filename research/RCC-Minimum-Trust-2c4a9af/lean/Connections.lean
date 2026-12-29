import HumanDecision
import Adaptive
namespace Trust
open Human Team
variable {S I V A J B E : Type}
variable (d : Joint.Arena S I V A J B E) (G : Joint.Arena.Rule J B E)
    (p : I → V → A) (g : Goal S) (e : Flow S) (D H : Nat)
theorem extendsTeam (same : d.initial=g.initial) (safe : d.plant.ok=g.safe)
    (norm : (d.game G).edge ((d.game G).play p)=e false)
    (h : g.Holds e D H) : (d.game G).Growing g.value p := by
  have m : (d.game G).initial=g.initial := same
  unfold Game.Growing
  rw [m,norm]
  refine ⟨?_,h.growth⟩
  intro s a
  have k := h.integrity _ ((g.normal e s).mpr a)
  exact ⟨show d.plant.ok s from safe.symm ▸ k.1,k.2.2.1,
    fun t z => (k.2.2.2 t z).2.1 rfl⟩

theorem extendsFusion [Nonempty A] (same : d.initial=g.initial) (safe : d.plant.ok=g.safe)
    (norm : (d.game G).edge ((d.game G).play p)=e false)
    (gain : ∀ x y,d.gain x y ↔ g.value x<g.value y) (h : g.Holds e D H) :
    ∃ W u R, d.Witness W u R (fun x y => g.value x≤g.value y) :=
  (d.growth g.value gain).mp ⟨G,p,extendsTeam d G p g e D H same safe norm h⟩

-- If the protected state requires a halt by command, simply preserving
-- approval fields is insufficient. Force the effect to remain disabled.
def retains (Enabled : S → I → Prop) (x y : S) :=
  ∀ i, Enabled y i → Enabled x i

theorem authority (Enabled : S → I → Prop)
    (law : ∀ x y, g.legal x y → retains Enabled x y)
    (h : g.Holds e D H) (z) (u : g.reachable e z) :
    ∃ s, g.initial s ∧ retains Enabled s z.2 := by
  induction u with
  | start a => exact ⟨_,a.2,fun _ b => b⟩
  | more h₀ m ih =>
    obtain ⟨s,v,q⟩ := ih
    refine ⟨s,v,?_⟩
    cases m with
    | call => exact q
    | act z =>
      have a := ((h.integrity _ h₀).2.2.2 _ z).1
      exact fun i l => q i (law _ _ a i l)

-- An all-possible-reports abstraction with an explicitly trusted side observation.
def inputModel (a : Panel.Input I) : Review.Model (Bool × (I → Bool)) I Bool Unit :=
  ⟨fun z => z.1=true,fun _ => (),fun z => z.2, fun z F => a.can z.1 z.2 ∧ ∀ i, ¬F i⟩
theorem reducesStatic (a : Panel.Input I) :
    (inputModel a).Exact ↔ a.apart := by
  constructor
  · rintro ⟨gate,b,h⟩ w t u
    have supports (k) (m : a.can k w) : (inputModel a).Can (k,w) w :=
      ⟨fun _ => False,⟨m,fun _ n => n⟩,fun _ _ => rfl⟩
    exact Bool.noConfusion (show false=true from b (false,w) w (supports false t)
      (h (true,w) w (supports true u) rfl))
  · intro ap
    have obs (z) (w) (a' : (inputModel a).Can z w) : a.can z.1 w := by
      obtain ⟨F,⟨k,j⟩,l⟩ := a'
      have eq : w=z.2 := funext fun i => l i (j i)
      rw [eq];exact k
    refine ⟨fun _ w => a.can true w,?_,?_⟩
    · rintro ⟨b,u⟩ w m yes
      cases b with
      | true => rfl
      | false => exact False.elim (ap w (obs _ _ m) yes)
    · rintro ⟨b,u⟩ w m f
      change b=true at f
      subst b
      exact obs _ _ m
end Trust

namespace Changing
-- Residual stock for arbitrary time-varying production and verification.
-- Prefix sums are natural numbers; no negative inventory or banked service.
variable (a v : Nat → Nat) (q : Nat)
def sum (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => sum x i + x i
def queue : Nat → Nat
  | 0 => q
  | i+1 => queue i + a i - v i
def base (i : Nat) := if i=0 then q else 0

theorem allWindows (b n : Nat) :
    queue a v q n ≤ b ↔
    ∀ i,i≤n → base q i + sum a n + sum v i ≤ b + sum v n + sum a i := by
  induction n generalizing b with
  | zero => simp [queue,base,sum]
  | succ n ih =>
    constructor
    · intro h i u
      rcases Nat.eq_or_lt_of_le u with rfl | t
      · simp only [base, Nat.succ_ne_zero,if_false];omega
      have z := (ih (queue a v q n)).mp (Nat.le_refl _) i (by omega)
      rw [queue] at h
      rw [sum,sum]
      omega
    · intro h
      have pos := h n (Nat.le_succ n)
      rw [sum,sum] at pos
      have c : queue a v q n ≤ b+v n-a n := by
        apply (ih _).mpr
        intro i l
        have t := h i (Nat.le_trans l (Nat.le_succ n))
        rw [sum,sum] at t
        omega
      rw [queue];omega

-- Evolving request-time envelopes. Exposure includes previous actual cost.
structure Envelope where
  ttl : Nat → Nat
  growth : Nat → Nat
  predService : Nat → Nat
  stalls : Nat → Nat
  hazard : Nat → Nat
  spent : Nat → Nat
  fee : Nat → Nat
  init : spent 0=0
  law : ∀ i, spent (i+1)=spent i + fee i
  pos : ∀ i, 0<ttl i

variable (x : Envelope)
def needed (n z : Nat) := x.stalls n + x.ttl n +
  Drain.rounds (x.predService n) (z+x.ttl n*x.growth n)
def profile : Trust.Panel.Stream where
  cost := x.fee
  used := x.spent
  last n := x.hazard n * needed x n (queue a v q n)
  delay n := needed x n (queue a v q n)
  init := x.init
  acc := x.law
  pos n := by unfold needed;have := x.pos n;omega

theorem dynamic (D H : Nat) :
    (profile a v q x).ok D H ↔ ∀ n, ∃ m : Nat,
      x.stalls n+x.ttl n+m≤D ∧
      x.spent n+x.hazard n*(x.stalls n+x.ttl n+m)≤H ∧
      ∀ i,i≤n → base q i + sum a n + sum v i + x.ttl n*x.growth n ≤
        m*(x.predService n+1) + sum v n + sum a i := by
  constructor
  · intro e n
    let l := x.ttl n*x.growth n
    let m := Drain.rounds (x.predService n) (queue a v q n+l)
    have p := (Drain.roundsIff (x.predService n) (queue a v q n+l) m).mp (Nat.le_refl _)
    refine ⟨m,(e n).1,(e n).2,?_⟩
    intro i t
    have := (allWindows a v q _ n).mp (Nat.le_refl _) i t
    unfold l at *
    omega
  · intro e n
    obtain ⟨m,time,risk,l⟩ := e n
    let b := m*(x.predService n+1)
    let r := x.ttl n*x.growth n
    have enough : r≤b := by
      have := l n (Nat.le_refl _)
      unfold b r;omega
    have ql : queue a v q n ≤ b-r := (allWindows a v q _ n).mpr
      (fun i t => by have := l i t;unfold b r;omega)
    have small : needed x n (queue a v q n)≤x.stalls n+x.ttl n+m :=
      Nat.add_le_add_left ((Drain.roundsIff _ _ _).mpr (show queue a v q n+r≤b by omega)) _
    exact ⟨Nat.le_trans small time,Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _) risk⟩
end Changing
