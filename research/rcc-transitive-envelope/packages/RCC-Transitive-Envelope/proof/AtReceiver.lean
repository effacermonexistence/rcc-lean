import DenseEval
namespace AtReceiver
open Confinement Router Transfer

-- One run/scope. The key is an immutable owner commit slot, not a retry ID.
-- Several messages may name an identical slot; the first valid delivery wins.
structure Attempt where
  key : Nat
  value : Job
  deriving DecidableEq, Repr

structure Linkage where
  message : Nat → Option Attempt
  retired : Nat → Bool
  current : Nat → Option Job

variable {n : Nat} (r : Execution n) (s : Linkage)
def ok (t : Nat) (a : Attempt) :=
  s.message t=some a ∧ s.retired t=false ∧ s.current t=some a.value ∧
  a.key≤t ∧ a.value∈actual r a.key

-- A durable append-once map. No reset or expiry of consumed keys.
def spent : Nat → Nat → Bool
  | 0,_ => false
  | t+1,k => spent t k || match s.message t with
    | none => false
    | some a => decide (a.key=k) &&
      (!s.retired t && decide (s.current t=some a.value) &&
       decide (a.key≤t) && decide (a.value∈actual r a.key))

def deliver (t : Nat) : Option Attempt :=
  match s.message t with
  | none => none
  | some a =>
    if s.retired t=false ∧ s.current t=some a.value ∧ a.key≤t ∧
        a.value∈actual r a.key ∧ spent r s t a.key=false then some a else none

theorem stepIff (t k : Nat) :
    spent r s (t+1) k=true ↔ spent r s t k=true ∨ ∃ a, ok r s t a ∧ a.key=k := by
  rw [spent];cases h : s.message t <;> simp [ok,h,and_assoc]
  simp [and_left_comm,and_comm,and_assoc]

theorem memory (t k : Nat) :
    spent r s t k=true ↔ ∃ j a, j<t ∧ ok r s j a ∧ a.key=k := by
  induction t with
  | zero => simp [spent]
  | succ t h =>
    rw [stepIff,h];constructor
    · rintro (⟨j,a,b,c,d⟩|⟨a,c,d⟩)
      · exact ⟨j,a,by omega,c,d⟩
      exact ⟨t,a,by omega,c,d⟩
    rintro ⟨j,a,b,c,d⟩
    by_cases earlier : j<t
    · exact Or.inl ⟨j,a,earlier,c,d⟩
    have eq : j=t := by omega
    subst j;exact Or.inr ⟨a,c,d⟩

theorem output (t : Nat) (a : Attempt) :
    deliver r s t=some a ↔ ok r s t a ∧ spent r s t a.key=false := by
  cases h : s.message t with
  | none => simp [deliver,h,ok]
  | some x =>
    by_cases e : x=a
    · subst x;simp [deliver,h,ok,and_assoc]
    simp only [deliver,h,ok];split <;> simp [e]

theorem atMostOnce (i j : Nat) (x y : Attempt) (lt : i<j)
    (a : deliver r s i=some x) (b : deliver r s j=some y) :
    x.key≠y.key := by
  intro same
  have f := (memory r s j y.key).mpr ⟨i,x,lt,((output ..).mp a).1,same⟩
  rw [((output ..).mp b).2] at f;contradiction

theorem service (t k : Nat) :
    (∃ j a, j<t ∧ deliver r s j=some a ∧ a.key=k) ↔
    ∃ j a, j<t ∧ ok r s j a ∧ a.key=k := by
  constructor
  · rintro ⟨j,a,b,c,d⟩
    exact ⟨j,a,b,((output ..).mp c).1,d⟩
  induction t with
  | zero => simp
  | succ t h =>
    intro existsOk
    cases old : spent r s t k with
    | true =>
      obtain ⟨j,a,b,c,d⟩ := h ((memory ..).mp old)
      exact ⟨j,a,by omega,c,d⟩
    | false =>
      have z := (stepIff ..).mp ((memory ..).mpr existsOk)
      rcases z with u|⟨a,c,d⟩
      · rw [old] at u;contradiction
      exact ⟨t,a,by omega,(output ..).mpr ⟨c,by rw [d,old]⟩,d⟩

theorem endToEnd (t : Nat) (a : Attempt) (e : deliver r s t=some a) :
    s.retired t=false ∧ s.current t=some a.value ∧ a.key≤t ∧
    (r.frames a.key).allow=some a.value ∧ a.value.lane<3 ∧
    a.value.ticket.revision≤4 ∧ a.value.ticket.kind=0 := by
  obtain ⟨_,b,c,k,u⟩ := ((output ..).mp e).1
  have j := typed r _ _ u
  have m := (allSteps (asMachine r)).2.2.2 a.key a.value.ticket (List.mem_map.mpr ⟨_,u,rfl⟩)
  exact ⟨b,c,k,j.2.1,j.2.2.2.1,m.2.2.2.2.1,m.1⟩

theorem veto (i : Nat) (h : ∀ j, i≤j → s.retired j=true) :
    ∀ t, i≤t → deliver r s t=none := by
  intro t lt
  cases z : deliver r s t with
  | none => rfl
  | some a =>
    have k := (endToEnd r s t a z).1
    rw [h t lt] at k;contradiction

-- No acknowledgement arrives. To the sender the two histories look
-- identical. Without receiver-side deduplication or outcome knowledge,
-- no fixed blind retry decision ensures exactly one effect in both.
theorem lostAck :
    ¬∃ retry : Bool, ∀ committed : Bool,
       (if committed then 1 else 0)+(if retry then 1 else 0)=1 := by decide

-- Local retirement is indispensable for previously committed keys.
-- If it is delivered to the terminal by D and remains latched, the
-- property begins at D, not necessarily at the sender's STOP.
theorem propagate (i delay : Nat) (stop : (r.frames i).op=.veto)
    (carry : ∀ k, (r.frames k).op=.veto →
      ∀ j, k+delay≤j → s.retired j=true) :
    ∀ t, i+delay≤t → deliver r s t=none := veto r s (i+delay) (carry i stop)

def late (delivered : Bool) : Linkage :=
  ⟨fun t => if t=4 ∨ t=5 then some ⟨2,demo⟩ else none,
    fun t => delivered && decide (t≥3),fun _ => some demo⟩

theorem timing :
    (VersionGate.exampleRig.frames 3).op=.veto ∧
    actual VersionGate.exampleRig 4=[] ∧
    deliver VersionGate.exampleRig (late false) 4=some ⟨2,demo⟩ ∧
    deliver VersionGate.exampleRig (late false) 5=none ∧
    deliver VersionGate.exampleRig (late true) 4=none := by
  have ready : ok VersionGate.exampleRig (late false) 4 ⟨2,demo⟩ := by
    simp [ok,late,VersionGate.useful.1]
  have good : deliver VersionGate.exampleRig (late false) 4=some ⟨2,demo⟩ := by
    apply (output ..).mpr
    refine ⟨ready,?_⟩
    apply Bool.eq_false_iff.mpr;intro p
    obtain ⟨j,a,g,b,_⟩ := (memory ..).mp p
    have z := b.1
    simp [late,show j≠4 by omega,show j≠5 by omega] at z
  refine ⟨rfl,VersionGate.useful.2 4 (by omega),good,?_,?_⟩
  · cases v : deliver VersionGate.exampleRig (late false) 5 with
    | none => rfl
    | some b =>
      have x := ((output ..).mp v).1.1
      have q : b=⟨2,demo⟩ := by simpa [late,eq_comm] using x
      subst b
      exact (atMostOnce _ _ _ _ _ _ (by omega) good v rfl).elim
  exact veto _ _ 3 (by intro j h;simp [late,h]) 4 (by omega)
end AtReceiver
