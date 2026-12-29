import Drain
import Correlation
namespace Trust.Front
open Human.Boundary Interlock Trust.Panel

/- A serial, fixed-window macro plant. Collection time m is paid in both
   modes as part of an operating epoch; here the stop budget starts when
   the demand is issued. During the window and the remaining lease, up to
   r work units per tick can accumulate. Freeze pauses generate no work.
   The emergency service rate is v+1; normal arrival/service are a/u.
   c measures realized irreversible cost per normal advance. -/
structure Plan where
  q : Nat
  a : Nat
  u : Nat
  lag : Nat
  r : Nat
  v : Nat
  pause : Nat
  rho : Nat
  c : Nat

namespace Plan
variable (z : Plan)
def maxTime (m x : Nat) :=
  z.pause + (m+z.lag + Drain.rounds z.v (x+(m+z.lag)*z.r))
theorem span (m x : Nat) (h : 0<m) :
    Drain.span z.r z.v (⟨m+z.lag,x⟩,z.pause)=z.maxTime m x := by
  have pos : Drain.cost z.r z.v ⟨m+z.lag,x⟩ ≠ 0 := by
    simp only [Drain.cost];omega
  exact if_neg pos
theorem physicallyExact (m x D : Nat) (h : 0<m) :
    (∀ f : Nat → Drain.State, f 0=(⟨m+z.lag,x⟩,z.pause) →
     (∀ n, Drain.move z.r z.v (f n) (f (n+1))) →
     ∀ n, D≤n → (f n).1.ttl=0 ∧ (f n).1.work=0) ↔ z.maxTime m x≤D := by
  rw [Drain.deadline,z.span m x h]

theorem grows {m j x y : Nat} (l : m≤j) (p : x≤y) :
    z.maxTime m x ≤ z.maxTime j y := by
  have a := Nat.add_le_add_right l z.lag
  exact Nat.add_le_add_left (Nat.add_le_add a
    (Drain.mono _ (Nat.add_le_add p (Nat.mul_le_mul_right _ a)))) _

def model (m : Nat) (h : 0<m) : Panel.Stream where
  cost _ := z.c
  used i := i*z.c
  last i := z.rho*z.maxTime m (queue z.q z.a z.u i)
  delay i := z.maxTime m (queue z.q z.a z.u i)
  init := Nat.zero_mul _
  acc _ := Nat.succ_mul _ _
  pos i := by unfold maxTime;omega
def fits (m D H : Nat) :=
    z.a ≤ z.u ∧ z.c=0 ∧ z.maxTime m z.q≤D ∧ z.rho*z.maxTime m z.q≤H

theorem uniform (m D H : Nat) (h : 0<m) :
    (z.model m h).ok D H ↔ z.fits m D H := by
  constructor
  · intro all
    have time := (all 0).1
    have risk := (all 0).2
    simp only [model,queue,Nat.zero_mul,Nat.zero_add] at time risk
    have cost : z.c=0 := by
      by_cases e : z.c=0
      · exact e
      have v := (all (H+1)).2
      simp only [model] at v
      have := Nat.le_mul_of_pos_right (H+1) (Nat.pos_of_ne_zero e)
      omega
    refine ⟨?_,cost,time,risk⟩
    apply Nat.le_of_not_lt
    intro overload
    let n := D*(z.v+1)+1
    have u := (all n).1
    simp only [model,maxTime,accumulation _ _ _ n (Nat.le_of_lt overload)] at u
    have p := (Drain.roundsIff z.v
        (z.q+n*(z.a-z.u)+(m+z.lag)*z.r) D).mp (by omega)
    have l := Nat.le_mul_of_pos_right n (show 0<z.a-z.u by omega)
    unfold n at *
    omega
  · rintro ⟨a,c,t,b⟩ i
    have w := z.grows (Nat.le_refl m) (drains z.q z.a z.u i a)
    simp only [model,c,Nat.mul_zero,Nat.zero_add]
    exact ⟨Nat.le_trans w t,Nat.le_trans (Nat.mul_le_mul_left _ w) b⟩

theorem monotone {m j D H} (l : m ≤ j) (e : z.fits j D H) : z.fits m D H :=
  let v := z.grows l (Nat.le_refl z.q)
  ⟨e.1,e.2.1,Nat.le_trans v e.2.2.1,Nat.le_trans (Nat.mul_le_mul_left _ v) e.2.2.2⟩

def feasible (w f0 f1 D H n k b : Nat) :=
   ∃ m, ∃ h : 0<m, implementable alone m w f0 f1 (z.model m h) D H n k b
def earliest (f b : Nat) := f/b + 1

theorem frontier (w f0 f1 D H n k b : Nat) (pw : 0<w) (pb : 0<b) :
    z.feasible w f0 f1 D H n k b ↔
    f0+f1<n ∧ f0+f1<k*b ∧ f0+f1<w*b ∧ z.fits (earliest (f0+f1) b) D H := by
  constructor
  · rintro ⟨m,h,i⟩
    obtain ⟨a,v⟩ := (Panel.threshold _ _ _ _ _ _ _ _ _ _ pw).mp i
    simp only [cap,Nat.lt_min] at a
    have e : earliest (f0+f1) b≤m := (Nat.div_lt_iff_lt_mul pb).mpr a.2.2.1
    exact ⟨a.1,a.2.1,a.2.2.2,z.monotone e ((z.uniform _ _ _ h).mp v)⟩
  · rintro ⟨i,j,o,x⟩
    let m := earliest (f0+f1) b
    have h : 0<m := Nat.zero_lt_succ _
    refine ⟨m,h,(Panel.threshold _ _ _ _ _ _ _ _ _ _ pw).mpr ⟨?_,(z.uniform _ _ _ h).mpr x⟩⟩
    simp only [cap,Nat.lt_min]
    exact ⟨i,j,(Nat.div_lt_iff_lt_mul pb).mp (Nat.lt_succ_self _),o⟩

-- If normal operation consumes A slots out of a shared bank, B is what remains.
-- This prices interference under a stated static partition, not arbitrary scheduling.
theorem bandwidth {b b' w f0 f1 D H n k : Nat}
    (pw : 0<w) (l : b≤b') (h : z.feasible w f0 f1 D H n k b) :
    z.feasible w f0 f1 D H n k b' := by
  obtain ⟨m,u,e⟩ := h
  obtain ⟨v,o⟩ := (Panel.threshold _ _ _ _ _ _ _ _ _ _ pw).mp e
  refine ⟨m,u,(Panel.threshold _ _ _ _ _ _ _ _ _ _ pw).mpr ⟨?_,o⟩⟩
  simp only [cap,Nat.lt_min] at v ⊢
  exact ⟨v.1,Nat.lt_of_lt_of_le v.2.1 (Nat.mul_le_mul_left k l),
    Nat.lt_of_lt_of_le v.2.2.1 (Nat.mul_le_mul_left m l),
    Nat.lt_of_lt_of_le v.2.2.2 (Nat.mul_le_mul_left w l)⟩

theorem shared (w f0 f1 D H n k total use : Nat) (pw : 0<w) (space : use<total) :
    (∃ b, 0<b ∧ use+b≤total ∧ z.feasible w f0 f1 D H n k b) ↔
    f0+f1<n ∧ f0+f1<k*(total-use) ∧ f0+f1<w*(total-use) ∧
       z.fits (earliest (f0+f1) (total-use)) D H := by
  have space' : 0<total-use := by omega
  rw [←z.frontier w f0 f1 D H n k _ pw space']
  exact ⟨fun ⟨_,_,a,h⟩ => z.bandwidth pw (by omega) h,
    fun h => ⟨_,space',by omega,h⟩⟩
end Plan
end Trust.Front
