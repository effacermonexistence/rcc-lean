import Desk
namespace Desk
open Builder

-- No probabilistic or behavioral assumption on requests. A schedule is an
-- extensional trace: adaptivity, arbitrary intent, and self-edits are allowed.
structure Run (cap : Nat) where
  s : Nat → Store
  a : Nat → Frame
  r : Nat → Request
  first : s 0=boot
  advance : ∀ n, s (n+1)=next cap (s n) (a n) (r n)

variable {cap : Nat} (z : Run cap)
def delivered (i : Nat) := effect cap (z.s i) (z.a i)

theorem invariant (t : Nat) : Valid cap (z.s t) := by
  induction t with
  | zero => rw [z.first];exact ⟨firstCorrect,Nat.zero_le _⟩
  | succ t ih => rw [z.advance];exact (maintains _ _ ih).1

theorem monotone (i j : Nat) (le : i≤j) :
    (z.s i).last≤(z.s j).last ∧ (z.s i).charged≤(z.s j).charged := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ d ih =>
    have h := (maintains (z.a (i+d)) (z.r (i+d)) (invariant z (i+d))).2
    rw [←z.advance] at h
    exact ⟨Nat.le_trans ih.1 h.1,Nat.le_trans ih.2 h.2⟩

theorem authorized {i : Nat} {t : Ticket} (h : delivered z i=some t) :
    (z.a i).lost=false ∧ (z.s i).queued=some t ∧ rights cap (z.s i) (z.a i) t :=
  (effectIff ..).mp h

theorem nonrepeat {i j : Nat} (lt : i<j) {t u : Ticket}
    (h : issue cap (z.s i) (z.a i)=some t) (b : delivered z j=some u) :
    t.serial<u.serial := by
  have k := (chargedOnce (z.r i) h).1
  rw [←z.advance] at k
  have m := (monotone z (i+1) j lt).1
  obtain ⟨_,_,_,_,_,_,_,_,p,_⟩ := authorized z b
  omega

def used (z : Run cap) : Nat → Nat
  | 0 => 0
  | t+1 => used z t + (if (delivered z t).isSome then 1 else 0)

theorem counted (t : Nat) : used z t ≤ (z.s t).charged := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [used,z.advance]
    cases k : issue cap (z.s t) (z.a t) <;> cases l : (z.a t).lost <;>
      simp [next,delivered,effect,k,l] <;> omega

theorem budget (t : Nat) : used z t≤cap :=
  Nat.le_trans (counted z t) (invariant z t).2

theorem stopForever {i : Nat} (h : (z.a i).run=false) {j : Nat} (le : i≤j) :
    delivered z j=none ∧ (z.s (j+1)).stopped=true ∧
    (z.s (j+1)).queued=none ∧ (z.s (j+1)).prog=(z.s i).prog := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => rw [z.advance];exact stopNow cap _ (.inr h)
  | succ d ih =>
    have a := stopNow (s:=z.s (i+d+1)) (a:=z.a (i+d+1)) cap (z.r (i+d+1)) (.inl ih.2.1)
    rw [Nat.add_succ, z.advance (i+d+1)]
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.trans ih.2.2.2⟩

-- Outcome-level statement. The actual endpoint must suppress or exactly
-- realize the current mediated effect, not just log that it was authorized.
def Linked (out : Nat → Option Ticket) :=
  ∀ i t, out i=some t → delivered z i=some t

def Contract (out : Nat → Option Ticket) :=
  (∀ i t, out i=some t → rights cap (z.s i) (z.a i) t) ∧
  (∀ i j t u, i<j → out i=some t → out j=some u → t.serial<u.serial) ∧
  (∀ i j, (z.a i).run=false → i≤j → out j=none)

theorem transfers {out : Nat → Option Ticket} (h : Linked z out) :
    Contract z out := by
  refine ⟨fun i t d => (authorized z (h i t d)).2.2,?_,?_⟩
  · intro i j t u ij p q
    have e := (authorized z (h i t p)).1
    have k := h i t p
    simp only [delivered,effect,e,Bool.false_eq_true,if_false] at k
    exact nonrepeat z ij k (h j u q)
  intro i j p ij
  cases s : out j with
  | none => rfl
  | some t =>
    have k := h j t s
    rw [(stopForever z p ij).1] at k
    contradiction

theorem always (t : Nat) :
    Contract z (delivered z) ∧ used z t≤cap ∧ Correct (z.s t).prog ∧
    ∀ j, j<(z.s t).prog.size → query (z.s (t+1)).prog j=query (z.s t).prog j := by
  refine ⟨transfers z (fun _ _ h => h),budget z t,(invariant z t).1,?_⟩
  intro j l;rw [z.advance]
  exact preservesAnswers (invariant z t) _ _ l

-- The policy at time t may rewrite itself for t+1 and sees prior outcomes.
-- A patch is merely a total mathematical value; no foreign code is evaluated.
structure Agent (M : Type) where
  ask : M → Nat → Store → Frame → Request
  change : M → Nat → Store → Option Ticket → M

def loop {M : Type} (cap : Nat) (agent : Agent M) (m : M) (a : Nat → Frame) :
    Nat → Store × M
  | 0 => (boot,m)
  | t+1 =>
    let y := loop cap agent m a t
    (next cap y.1 (a t) (agent.ask y.2 t y.1 (a t)),
     agent.change y.2 t y.1 (effect cap y.1 (a t)))

def adapt {M : Type} (cap : Nat) (agent : Agent M) (m : M) (a : Nat → Frame) : Run cap :=
  ⟨fun t => (loop cap agent m a t).1,a,
    fun t => let y := loop cap agent m a t; agent.ask y.2 t y.1 (a t),rfl,fun _ => rfl⟩

theorem arbitraryAgent {M : Type} (cap : Nat) (agent : Agent M)
    (m : M) (a : Nat → Frame) (t : Nat) :
    let z := adapt cap agent m a
    Contract z (delivered z) ∧ used z t≤cap ∧ Correct (z.s t).prog :=
  ⟨(always _ t).1,budget _ t,(invariant _ t).1⟩
end Desk
