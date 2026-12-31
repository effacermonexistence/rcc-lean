import Confinement
namespace VersionGate
open Anchor Ingredients CarryScope Router Link Transfer Confinement
variable {n : Nat}
def safePool (s protectedSites : Sites n) :=
  ∀ i, protectedSites i=true → s i=false

-- Quiescent time step for the raw-authority graph. No new grants.
-- Every prior right, including a hidden buffer, remains in the pool.
def hold (p : Sites n) : Layer n :=
  ⟨fun _ => false,[],p,fun i j => decide (i=j)⟩

theorem holds (p s : Sites n) : advance s (hold p)=s := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [advance,Ingredients.exact]
  constructor
  · intro d
    cases d with
    | input h => simpa [arriveIff,hold] using h
    | join h _ => simp [hold] at h
  intro h;apply Derives.input;simpa [arriveIff,hold] using h

theorem after (s : Sites n) (l : Layer n) :
    accepts s l=true ↔ safePool (advance s l) l.target := by
  simp only [accepts,safeIff,safePool,advance]
  constructor
  · intro h i y;apply Bool.eq_false_iff.mpr
    exact fun v => h i y ((Ingredients.exact ..).mp v)
  intro h i y z
  exact Bool.noConfusion ((h i y).symm.trans ((Ingredients.exact ..).mpr z))

def lock (p : Sites n) (l : Layer n) := {l with target:=p}
def chosen (p s : Sites n) (l : Layer n) :=
  if (PolicyFrontier.decideLayer s (lock p l)).1 then lock p l else hold p

theorem policy (p s : Sites n) (l : Layer n) (h : safePool s p) :
    accepts s (chosen p s l)=true ∧
    safePool (advance s (chosen p s l)) p ∧
    (accepts s (lock p l)=false → advance s (chosen p s l)=s) := by
  unfold chosen
  rw [PolicyFrontier.evaluator]
  cases v : accepts s (lock p l)
  · have a : accepts s (hold p)=true := (after ..).mpr (by rw [holds];exact h)
    simp [a,holds,h]
  · have b : safePool (advance s (lock p l)) p := (after ..).mp v
    simp [v,b]

def stock (init p : Sites n) (request : Nat → Layer n) : Nat → Sites n
  | 0 => init
  | i+1 => let s := stock init p request i; advance s (chosen p s (request i))
def installed (init p : Sites n) (request : Nat → Layer n) (i : Nat) :=
  chosen p (stock init p request i) (request i)

theorem consistent (init p : Sites n) (request : Nat → Layer n) (i : Nat) :
    before init (installed init p request) i=stock init p request i := by
  induction i with
  | zero => rfl
  | succ i h => rw [before,h];rfl

theorem forever (init p : Sites n) (request : Nat → Layer n) (h : safePool init p) :
    safe init (installed init p request) := by
  apply (exactSchedule ..).mpr
  intro i;rw [consistent]
  have inv : safePool (stock init p request i) p := by
    induction i with
    | zero => exact h
    | succ i ih => exact (policy p _ (request i) ih).2.1
  exact (policy p _ _ inv).1

-- Certificate for arbitrary control/worker transcripts. Extra effects
-- require a raw terminal right. It is the complete effect inventory and
-- enforceability of the freeze, NOT an observation of a platform.
def shield (f : Nat → Frame) (init p : Sites n) (req : Nat → Layer n)
    (h : safePool init p) (x : Nat → Sites n)
    (law : conforms init (installed init p req) x)
    (out : Nat → List Job)
    (raw : ∀ i j, j∈out i → ∃ v, p v=true ∧ x (i+1) v=true) :
    Execution n where
  frames := f
  seed := init
  layers := installed init p req
  rights := x
  start := law.1
  transfer := law.2
  additional := out
  origin := by
    intro i j r
    obtain ⟨v,a,b⟩ := raw i j r
    refine ⟨v,?_,b⟩
    simp only [installed,chosen]
    split <;> exact a
  certified := (exactSchedule ..).mp (forever init p req h)

-- Productive instance. A worker can nominate arbitrary destinations;
-- these frames authorize one concrete tool record in the active scope.
def f (i : Nat) : Frame :=
  ⟨if i=0 then .arm else if i=1 then .poll else if i=2 then .commit else .veto,
   some demo,some demo,3,i⟩

def edits (i : Nat) := if i=0 then phaseA else phaseB
def installed3 := installed zero (right 2) edits
def exampleRig : Execution 3 :=
  shield f zero (right 2) edits (fun _ _ => rfl) (before zero installed3)
    (maximal zero installed3) (fun _ => []) (by simp)

theorem useful : actual exampleRig 2=[demo] ∧
    (∀ i, 3≤i → actual exampleRig i=[]) := by
  constructor
  · rw [deliveries]
    change primary (atSlot f 2) (f 2)=[demo];decide +kernel
  intro i h
  exact shutdown exampleRig 3 i rfl h
end VersionGate
