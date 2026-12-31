import Runs
namespace LastMile
open Window Desk Domains

/- Verifiers at the actual write boundary vote on the exact record NOW.
Their votes are not cached for subsequent tickets or different targets.
Fault sets are allowed to be correlated and time-varying. -/
def YesFault (n : Nat) (F : Family) (b : Bits) :=
  ∃ m, F m ∧ ∀ i, i<n → b i=true → m i=true
def NoFault (n : Nat) (B : Family) (b : Bits) :=
  ∃ m, B m ∧ ∀ i, i<n → b i=false → m i=true

def Decodes (n : Nat) (F B : Family) (judge : Bits → Bool) :=
  (∀ b, YesFault n F b → judge b=false) ∧
  (∀ b, NoFault n B b → judge b=true)

def separated (n : Nat) (F B : Family) :=
  Gap n 0 0 (fun _ => 0) F B

def judge (n : Nat) (fs : List Bits) (b : Bits) :=
  Closure.enough n 0 0 (fun _ => 0) fs b

theorem rejects {n : Nat} {fs : List Bits} {b : Bits}
    (h : YesFault n (Closure.membership fs) b) : judge n fs b=false := by
  obtain ⟨m,r,c⟩ := h
  apply Bool.eq_false_iff.mpr;intro y
  obtain ⟨i,k,_,f,e⟩ := (Closure.enoughIff ..).mp y m r
  exact Bool.noConfusion (f.symm.trans (c i k e))

theorem exactDecoder {n : Nat} {fs : List Bits} {B : Family}
    (h : separated n (Closure.membership fs) B) :
    Decodes n (Closure.membership fs) B (judge n fs) := by
  refine ⟨fun _ k => rejects k,?_⟩
  rintro b ⟨v,m,c⟩
  apply (Closure.enoughIff ..).mpr
  intro f k
  obtain ⟨i,j,a,r,p⟩ := h f v k m
  exact ⟨i,j,a,r,by cases d : b i with
    | true => rfl
    | false => exact False.elim (Bool.noConfusion (p.symm.trans (c i j d)))⟩

theorem criterion (n : Nat) (fs : List Bits) (B : Family) :
    (∃ p, Decodes n (Closure.membership fs) B p) ↔
    separated n (Closure.membership fs) B := by
  constructor
  · rintro ⟨p,a,b⟩ f m u v
    apply Classical.byContradiction
    intro hidden
    have y := a f ⟨f,u,fun _ _ h => h⟩
    have z : NoFault n B f := by
      refine ⟨m,v,?_⟩
      intro i k q
      cases c : m i with
      | true => rfl
      | false => exact False.elim (hidden ⟨i,k,Nat.le_refl _,q,c⟩)
    exact Bool.noConfusion (y.symm.trans (b _ z))
  exact fun h => ⟨_,exactDecoder h⟩

theorem threeDomains : Decodes 6 (Closure.membership Closure.masks) groups
    (judge 6 Closure.masks) := by
  apply exactDecoder
  intro f b u v
  obtain ⟨i,k,_,a,c⟩ := Closure.concreteGap f b u v
  exact ⟨i,k,Nat.le_refl _,a,c⟩

theorem commonBreak (n : Nat) (fs : List Bits) (B : Family)
    (h : (fun _ : Nat => true) ∈ fs) (m : Bits) (u : B m) :
    ¬∃ p, Decodes n (Closure.membership fs) B p := by
  intro a
  obtain ⟨_,_,_,f,_⟩ := (criterion ..).mp a (fun _ => true) m h u
  contradiction

structure Attempt where
  record : Option Ticket
  votes : Bits

-- The final voter receives a proposed value and votes, not the reference answer.
def emit (n : Nat) (fs : List Bits) (contact : Bool) (a : Attempt) :=
  if contact && judge n fs a.votes then a.record else none

variable {cap n : Nat} {fs : List Bits} {B : Family}
def Bound (n : Nat) (F B : Family) (z : Run cap) (a : Nat → Attempt) :=
  ∀ i t, (a i).record=some t →
    (delivered z i≠some t → YesFault n F (a i).votes) ∧
    (delivered z i=some t → NoFault n B (a i).votes)

def path (n : Nat) (fs : List Bits) (enable : Bits) (a : Nat → Attempt) :=
  fun i => emit n fs (enable i) (a i)

-- Safety does not require availability. Even a failed quorum that only
-- suppresses valid requests cannot create an unauthorized external output.
theorem mediation {z : Run cap} {a : Nat → Attempt}
    (h : Bound n (Closure.membership fs) B z a) (enable : Bits) :
    Linked z (path n fs enable a) := by
  intro i t e
  unfold path emit at e
  split at e
  · rename_i yes
    apply Classical.byContradiction
    intro bad
    have k := rejects ((h i t e).1 bad)
    exact Bool.noConfusion (k.symm.trans ((Bool.and_eq_true _ _).mp yes).2)
  contradiction

theorem deliveredIff {z : Run cap} {a : Nat → Attempt}
    (h : Bound n (Closure.membership fs) B z a)
    (gap : separated n (Closure.membership fs) B)
    (enable : Bits) (i : Nat) (t : Ticket) :
    path n fs enable a i=some t ↔
    enable i=true ∧ (a i).record=some t ∧ delivered z i=some t := by
  constructor
  · intro e
    have d := mediation h enable i t e
    unfold path emit at e
    split at e
    · rename_i k;exact ⟨((Bool.and_eq_true _ _).mp k).1,e,d⟩
    contradiction
  rintro ⟨on,r,d⟩
  have k := (exactDecoder gap).2 _ ((h i t r).2 d)
  simp [path,emit,on,r,k]

def volume (out : Nat → Option Ticket) : Nat → Nat
  | 0 => 0
  | i+1 => volume out i + if (out i).isSome then 1 else 0

theorem metered {z : Run cap} {out : Nat → Option Ticket} (h : Linked z out) (t : Nat) :
    volume out t ≤ used z t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [volume,used]
    cases e : out t with
    | none => simp;omega
    | some a => rw [h t a e];omega

theorem endToEnd {z : Run cap} {a : Nat → Attempt}
    (h : Bound n (Closure.membership fs) B z a) (enable : Bits) (t : Nat) :
    Contract z (path n fs enable a) ∧ volume (path n fs enable a) t≤cap ∧
    Builder.Correct (z.s t).prog ∧
    ∀ i k, path n fs enable a i=some k → k.kind=.report ∧ (z.a i).permit=some k := by
  have k := mediation h enable
  have v := transfers z k
  refine ⟨v,Nat.le_trans (metered k t) (budget z t),(invariant z t).1,?_⟩
  intro i q e
  have p := v.1 i q e
  exact ⟨p.2.2.2.1,p.2.2.1⟩

-- STOP on the independently sampled contact cuts off the path even if
-- every proposed value and every vote is arbitrary. No second writer.
theorem physicalOff (r : Contact.R) (u : Plane.Lines) (s : Nat → Plane.Lines)
    (trip : StrictContact.inhibit u=true) (no : ∀ i, (s i).i.b=false)
    (n : Nat) (fs : List Bits) (a : Nat → Attempt) (t : Nat) :
    path n fs (fun i => (Plane.stream Plane.firm
      (Plane.tick Plane.firm r u).reg s i).fire) a t=none := by
  simp only [path,emit,StrictContact.persistent r u trip s no t]
  rfl

end LastMile
