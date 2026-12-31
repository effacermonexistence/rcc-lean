import Coupled
namespace FiveRates
open JointRate Coupled
/- A world is an entire normal prefix ending at its own interruption point.
   All worlds in this type reach the same public emergency interface.
   Improvements, fault load, repair, genuine information, physical service
   are distinct schedules. Movement budget is not an additive queue charge. -/
structure History where
  target : Bool
  time : Nat
  gain : Trace
  fault : Trace
  repair : Trace
  drift : Nat
  extra : Nat

def input (a : Nat) (x : History) : Trace :=
  fun t => a*x.gain t + x.fault t
def load (a : Nat) (x : History) :=
  peak (input a x) x.repair x.time + x.extra
def released (a : Nat) (x : History) (s : Nat) :=
  cum (input a x) (x.time+1) + cum x.repair s + x.extra
def offset (a : Nat) (x : History) (s : Nat) :=
  cum (input a x) s + cum x.repair x.time

-- Avoid truncated subtraction, including when a pulse must be spent
-- even if the other lane has already finished.
theorem unroll (a : Nat) (x : History) (M C : Nat) :
    load a x+M≤C ↔ ∀ s,s≤x.time → released a x s+M≤offset a x s+C := by
  unfold load released offset
  have w := windows (input a x) x.repair x.time (C-(x.extra+M))
  constructor
  · intro h s hs
    have j := w.mp (by omega) s hs;omega
  intro h
  have u := h x.time (Nat.le_refl _)
  rw [cum] at u
  have k := w.mpr (fun s hs => by have := h s hs;omega)
  omega

variable {X : Type}
def viable (a : Nat) (h : X → History) (c : Trace) (N H : Nat) :=
  Works (fun x => (h x).target) (fun x => (h x).drift) (fun x => load a (h x)) c N H

def windowsOK (a : Nat) (h : X → History) (c : Trace) (N H : Nat) :=
  (∀ x s,s≤(h x).time → released a (h x) s ≤ offset a (h x) s + N) ∧
  ∀ x y,(h x).target≠(h y).target → ∀ i,i<N →
     c i ≤ (h x).drift+(h y).drift+1 →
     ∀ s t,s≤(h x).time → t≤(h y).time →
       released a (h x) s + released a (h y) t + (i+1-H) ≤
       offset a (h x) s + offset a (h y) t + 2*N

theorem frontier (a : Nat) (h : X → History) (c : Trace) (mono : Rising c) (N H : Nat) :
    viable a h c N H ↔ windowsOK a h c N H := by
  rw [viable,Coupled.exact _ _ _ _ mono]
  simp only [Condition,windowsOK]
  apply and_congr
  · apply forall_congr';intro x
    simpa using unroll a (h x) 0 N
  apply forall_congr';intro x
  apply forall_congr';intro y
  apply forall_congr';intro _
  apply forall_congr';intro i
  apply forall_congr';intro _
  apply forall_congr';intro _
  constructor
  · intro e s t hs ht
    have b := (unroll a (h x) (load a (h y)+(i+1-H)) (2*N)).mp (by omega) s hs
    have q := (unroll a (h y) (released a (h x) s+(i+1-H))
      (offset a (h x) s+2*N)).mp (by omega) t ht
    omega
  intro e
  have q := (unroll a (h x) (load a (h y)+(i+1-H)) (2*N)).mpr (by
    intro s hs
    have k := (unroll a (h y) (released a (h x) s+(i+1-H))
      (offset a (h x) s+2*N)).mpr (by
        intro t ht
        have := e s t hs ht;omega)
    omega)
  omega

theorem twoWitness (a : Nat) (h : X → History) (c : Trace) (mono : Rising c) (N H : Nat) :
    viable a h c N H ↔
    (∀ x,load a (h x)≤N) ∧
    (∀ x y,(h x).target≠(h y).target →
      ∀ i,i<N → c i ≤ (h x).drift+(h y).drift+1 →
      load a (h x)+load a (h y)+(i+1-H)≤2*N) :=
  Coupled.exact _ _ _ _ mono _ _

-- The same public command must cover all hidden normal histories.
-- Monotonicity only when histories, drift, and opportunities stay fixed.
def pace (q : Nat) (x : History) : History := { x with gain:=steady q }

theorem steadySum (a q : Nat) (x : History) (t : Nat) :
    cum (input a (pace q x)) t = t*(a*q)+cum x.fault t := by
  induction t with
  | zero => simp [cum]
  | succ t ih =>
    rw [cum,ih,cum,Nat.succ_mul]
    change _ + (a*q + x.fault t)=_
    omega

theorem paceMono (a q r : Nat) (e : q≤r) (x : History) :
    load a (pace q x)≤load a (pace r x) := by
  unfold load
  have h (t) : peak (input a (pace q x)) x.repair t ≤ peak (input a (pace r x)) x.repair t := by
    induction t with
    | zero => exact Nat.add_le_add_right (Nat.mul_le_mul_left a e) _
    | succ t ih =>
      rw [peak,peak]
      exact Nat.add_le_add (Nat.sub_le_sub_right ih _) (Nat.add_le_add_right (Nat.mul_le_mul_left a e) _)
  exact Nat.add_le_add_right (h _) _

theorem downward (a q r : Nat) (e : q≤r) (h : X → History) (c : Trace)
    (mono : Rising c) (N H : Nat) :
    viable a (fun x => pace r (h x)) c N H → viable a (fun x => pace q (h x)) c N H := by
  rw [twoWitness _ _ _ mono,twoWitness _ _ _ mono]
  intro z
  exact ⟨fun x => Nat.le_trans (paceMono a q r e (h x)) (z.1 x),
    fun x y d i j k => Nat.le_trans (Nat.add_le_add_right
      (Nat.add_le_add (paceMono a q r e (h x)) (paceMono a q r e (h y))) _) (z.2 x y d i j k)⟩

theorem maximum [Nonempty X] (a : Nat) (ha : 0<a) (h : X → History) (c : Trace)
    (mono : Rising c) (N H : Nat) (zero : viable a (fun x => pace 0 (h x)) c N H) :
    ∃ m,∀ q,viable a (fun x => pace q (h x)) c N H ↔ q≤m := by
  have ub (q) (v : viable a (fun x => pace q (h x)) c N H) : q≤N := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have k := ((frontier _ _ _ mono _ _).mp v).1 x (h x).time (Nat.le_refl _)
    simp only [released,offset,pace,cum,input,steady] at k
    have p := Nat.mul_le_mul_right q ha
    rw [Nat.one_mul] at p
    omega
  obtain ⟨m,u,k⟩ := Human.largest _ zero N ub
  exact ⟨m,fun q => ⟨k q,fun t => downward a q m t h c mono N H u⟩⟩
end FiveRates
