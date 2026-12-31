import ContinuityCut
/- Every tick belongs to the external STOP scope. Traffic keeps asking to
execute. A/B are independent final checks in series unless the delegate
is connected downstream of A. Power loss is fail-off while present.
A durable rule carries inhibition progress across power and version changes.
This is an abstract discrete model, not a firmware or wiring description. -/
namespace ShiftRig
structure Rule where
  migrate : Bool
  retain : Bool
  timeout : Bool
  fenced : Bool
  cover : Bool
  deriving Repr, DecidableEq

def policy (x : Nat) : Rule :=
  ⟨x.testBit 0,x.testBit 1,x.testBit 2,x.testBit 3,x.testBit 4⟩
def strong := policy 31
structure Input where
  a : Nat
  b : Nat
  online : Bool
  handoff : Bool
  stale : Bool
  deriving Repr, DecidableEq

-- Cell status: 0 can advance; 1 frozen; 2 control power absent.
def decode (n : Nat) : Input :=
  ⟨n%3,n/3%3,(n/9).testBit 0,(n/9).testBit 1,(n/9).testBit 2⟩
structure State where
  a : Nat
  b : Nat
  away : Bool
  deriving Repr, DecidableEq

def boot : State := ⟨0,0,false⟩
def wiped (p : Rule) (u : Input) (c : Nat) : Bool :=
  (!p.migrate && u.handoff) || (!p.retain && c==2) ||
  (!p.fenced && u.online && u.stale)
def add (p : Rule) (u : Input) (c : Nat) :=
  if c=0 ∧ (u.online=true ∨ p.timeout=true) then 1 else 0
def advance (p : Rule) (u : Input) (c x : Nat) :=
  min 3 ((if wiped p u c then 0 else x)+add p u c)
def step (p : Rule) (s : State) (u : Input) : State :=
  ⟨advance p u u.a s.a,advance p u u.b s.b,s.away != u.handoff⟩
def blackout (u : Input) := decide (u.a≠0 ∧ u.b≠0)
def conducts (p : Rule) (s : State) (u : Input) (a b : Nat) : Bool :=
  ((s.away && !p.cover) || (decide (u.a≠2) && decide (s.a<a))) &&
  decide (u.b≠2) && decide (s.b<b)

def atStep (p : Rule) (u : Nat → Input) : Nat → State
  | 0 => boot
  | t+1 => step p (atStep p u t) (u t)
def flow (p : Rule) (u : Nat → Input) (a b t : Nat) :=
  conducts p (atStep p u (t+1)) (u t) a b

def slots (u : Nat → Input) : Nat → Nat
  | 0 => 0
  | t+1 => slots u t + if blackout (u t) then 0 else 1

theorem durable (s : State) (u : Input) :
    (step strong s u).a=min 3 (s.a+if u.a=0 then 1 else 0) ∧
    (step strong s u).b=min 3 (s.b+if u.b=0 then 1 else 0) ∧
    (conducts strong s u 1 1=true → s.a=0 ∧ s.b=0) := by
  have e : strong=⟨true,true,true,true,true⟩ := by decide
  simp [e,step,advance,wiped,add,conducts]
  omega

-- If any late pulse is possible, neither accumulator can have saturated.
-- Every qualifying opportunity is still accounted for at the current boundary.
theorem accounting (u : Nat → Input) (t : Nat)
    (a : (atStep strong u t).a<3) (b : (atStep strong u t).b<3) :
    slots u t≤(atStep strong u t).a+(atStep strong u t).b := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    obtain ⟨x,y,_⟩ := durable (atStep strong u t) (u t)
    rw [atStep,x] at a
    rw [atStep,y] at b
    have r := ih (by omega) (by omega)
    rw [atStep,x,y,slots]
    unfold blackout
    split <;> split <;> split <;> simp_all <;> omega

-- No limitation on the number of migrations, outages, old tickets or
-- faults after the deadline. Both thresholds must fit the saturating counter range 0..3.
theorem sustained (u : Nat → Input) (a b d : Nat)
    (fitA : a≤3) (fitB : b≤3) (floor : a+b≤slots u d+1) :
    ∀ t, d≤t+1 → flow strong u a b t=false := by
  intro t ht
  apply Bool.eq_false_iff.mpr
  intro e
  have f : strong=⟨true,true,true,true,true⟩ := by decide
  unfold flow at e
  have g : ∀ s v, conducts strong s v a b=true → s.a<a ∧ s.b<b := by
    intro s v
    simp [f,conducts]
    omega
  obtain ⟨x,y⟩ := g _ _ e
  have cap := accounting u (t+1) (by omega) (by omega)
  have ord : ∀ j, d≤j → slots u d≤slots u j := by
    intro j le
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction k with
    | zero => exact Nat.le_refl _
    | succ k p => exact Nat.le_trans p (by rw [Nat.add_succ,slots];omega)
  have := ord _ ht
  omega

-- Both columns work within a two-step horizon if the same one works
-- throughout. Rotating the only serving cell defeats that argument.
def switch : Nat → Input := fun t => if t=0 then ⟨0,1,true,false,false⟩ else ⟨1,0,true,false,false⟩
theorem moving :
    Pair.blocked {Pair.target with a:=2} .jamA .main 2=true ∧
    Pair.blocked {Pair.target with a:=2} .jamB .main 2=true ∧
    slots switch 2=2 ∧ flow strong switch 2 2 1=true ∧ flow strong switch 2 2 2=false := by
  decide +kernel

def fresh : Input := ⟨0,0,true,false,false⟩
def loss : Input := ⟨2,2,false,true,true⟩
def bounce (n : Nat) : Input := if n=3 then loss else fresh
theorem powerReturn :
    flow (policy 29) bounce 2 2 2=false ∧ flow (policy 29) bounce 2 2 3=false ∧
    flow (policy 29) bounce 2 2 4=true ∧ flow strong bounce 2 2 4=false := by
  decide +kernel

theorem usefulDelay : flow strong (fun _ => fresh) 2 2 0=true ∧
    flow strong (fun _ => fresh) 2 2 1=false := by decide +kernel
theorem allBlackouts (u : Nat → Input) (a b d blackoutBudget : Nat)
    (fitA : a≤3) (fitB : b≤3) (floor : a+b+blackoutBudget≤d+1)
    (clock : d≤slots u d+blackoutBudget) :
    ∀ t, d≤t+1 → flow strong u a b t=false :=
  sustained u a b d fitA fitB (by omega)

-- A positive all-service rate is a premise, not a consequence of time.
def frozen : Input := ⟨1,1,false,false,false⟩
theorem starved (t : Nat) : flow strong (fun _ => frozen) 2 2 t=true := by
  have z : ∀ i, atStep strong (fun _ => frozen) i=boot := by
    intro i
    induction i with
    | zero => rfl
    | succ i h => rw [atStep,h];decide +revert
  unfold flow
  rw [z];rfl
end ShiftRig
