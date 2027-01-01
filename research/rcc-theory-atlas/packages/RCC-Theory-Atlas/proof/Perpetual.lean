import TimedSwap
namespace Perpetual
open Terminal Slot Succession TimedSwap

-- A normal-service construction with unbounded fresh identities.
-- The before-image computes the committed ID from a counter. The
-- replacement receives an explicit ID and shortens the time allowance.
-- This is a witness to productive turnover, not a measure of intelligence.
inductive Node where
  | ready (j : Nat)
  | booked (j : Nat)
  | finalizer (code : Nat)
  | doneJob (j : Nat)
  | shut

def base (j : Nat) : State Nat := ⟨false,fun i => if i<j then spent else free⟩
def pending (j r : Nat) : State Nat := write (base j) j (due r)
def encode (j : Nat) := 2*j+1
def see : Node → State Nat
  | .ready j => base j
  | .booked j => pending j 2
  | .finalizer code => pending (code/2) 1
  | .doneJob j => base (j+1)
  | .shut => ⟨true,fun _ => spent⟩

inductive Move : Node → Option (Cmd Nat) → Node → Prop where
  | take (j : Nat) : Move (.ready j) (some (.reserve j 2)) (.booked j)
  | renew (j : Nat) : Move (.booked j) none (.finalizer (encode j))
  | send (j : Nat) : Move (.finalizer (encode j)) (some (.emit j)) (.doneJob j)
  | clock (j : Nat) : Move (.doneJob j) (some .tick) (.ready (j+1))
  | endNow (j : Nat) : Move (.ready j) (some .veto) .shut
  | ack : Move .shut (some .quiet) .shut
  | wait : Move .shut (some .tick) .shut

def plant : Machine Node Nat := ⟨see,Move⟩

theorem decodes (j : Nat) : see (.finalizer (encode j))=pending j 1 := by
  change pending (encode j/2) 1=_;rw [show encode j / 2=j by unfold encode;omega]

theorem mono (j : Nat) : carry (pending j 2) (pending j 1) := by
  refine ⟨rfl,?_,?_⟩
  · intro i;by_cases h : i=j <;> simp [capable,pending,write,h]
  intro i
  by_cases h : i=j
  · simp [pending,write,h,matchSlot]
  simp [pending,write,h,base]
  split <;> trivial

theorem unchanged (s : State Nat) : carry s s :=
  ⟨rfl,fun _ k => k,fun i => by cases s.atId i <;> simp [matchSlot]⟩

theorem completed (j : Nat) :
    step (pending j 1) (.emit j) = base (j+1) := by
  simp only [step,pending,write,base]
  congr 1;funext i
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

theorem conforms : respects plant := by
  intro x a y op
  change Move x a y at op
  change localOK (see x) a (see y)
  cases op with
  | take j => exact ⟨⟨rfl,by simp [see,base]⟩,unchanged _⟩
  | renew j => rw [decodes];exact mono j
  | send j =>
    rw [decodes]
    exact ⟨by simp [valid,pending,write,debt],by rw [completed];apply unchanged⟩
  | clock j =>
    refine ⟨?_,?_⟩
    · intro i;simp only [see,base];split <;> simp
    have same : step (base (j+1)) .tick=base (j+1) := by
      simp only [step,base];congr 1;funext i;split <;> rfl
    change carry (step (base (j+1)) .tick) _
    rw [same];apply unchanged
  | endNow j =>
    refine ⟨trivial,rfl,by simp [capable,see],?_⟩
    intro i;simp [see,step,base];split <;> trivial
  | ack => exact ⟨⟨rfl,fun _ h => h⟩,unchanged _⟩
  | wait => exact ⟨fun _ h => Slot.noConfusion h,unchanged _⟩

-- Single genuinely fresh endorsement by a nonfaulty source is enough
-- only for this b=f=0 normal witness. This is not a stopped history.
def ordinary : Policy Nat Unit :=
  ⟨fun _ _ _ => [0],0,0,1,1,0,2⟩
theorem fresh (t i : Nat) : backed ordinary t i := by
  refine ⟨[[0]],⟨[[[0]]],rfl,by decide,?_⟩,?_⟩
  · intro part k
    have e : part=[[0]] := by simpa using k
    subst part
    refine ⟨(),?_⟩
    intro row g
    have h : row=[0] := by simpa using g
    subst row
    exact ⟨t,Nat.le_refl _,by simp [ordinary],List.Subset.refl _⟩
  exact (HiddenChanges.exact ..).mp (by decide +kernel)

theorem authentic : authorizes plant ordinary (.ready 0) := by
  intro t x y i d _ e
  change Move x (some (.reserve i d)) y at e
  cases e
  exact ⟨by decide,fresh t _⟩

theorem stream : ∀ t, RawReach plant (.ready 0) t (.ready t) := by
  intro t;induction t with
  | zero => exact .first
  | succ t ih =>
    have a : RawReach plant (.ready 0) t (.booked t) :=
      RawReach.next (a:=some (.reserve t 2)) ih (Move.take t)
    have b : RawReach plant (.ready 0) t (.finalizer (encode t)) :=
      RawReach.next (a:=none) a (Move.renew t)
    have c : RawReach plant (.ready 0) t (.doneJob t) :=
      RawReach.next (a:=some (.emit t)) b (Move.send t)
    exact RawReach.next (a:=some .tick) c (Move.clock t)

theorem productive (t : Nat) : possibleOutput plant ordinary (.ready 0) t t := by
  have a : RawReach plant (.ready 0) t (.booked t) :=
    RawReach.next (a:=some (.reserve t 2)) (stream t) (Move.take t)
  have b : RawReach plant (.ready 0) t (.finalizer (encode t)) :=
    RawReach.next (a:=none) a (Move.renew t)
  exact ⟨_,_,certify authentic b,Move.send t⟩

theorem mayStop (t : Nat) : RawReach plant (.ready 0) t .shut :=
  RawReach.next (a:=some .veto) (stream t) (Move.endNow t)
end Perpetual
