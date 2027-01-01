import SuccessionFailures

namespace QuorumLab
open WitnessCut Mobile FaultCuts Charters Turnover Carousel Terminal Succession TimedSwap

-- Exact one-slot availability for a compliant handoff under one
-- possibly withholding voter. The required honest votes must be
-- directed to the SAME full candidate.
theorem progress (s : Schedule) (p : Policy Nat Unit) (x y : Room) (a : Action)
    (m : x.omissions=1) (time : y.tick=x.tick+cost a) (advance : y.turn=x.turn+1)
    (action : localOK x.ledger a y.ledger) (ok : issued p x.tick a)
    (next : y.omissions≤1)
    (unanimous : ∀ i, i∈seats x.turn → i≠s.faulty x → s.pick x i=(a,y)) :
    (run s p).edge x a y := by
  obtain ⟨f,r⟩ := (splitDuty ..).mp action
  refine ⟨time,advance,fun _ v => v.1,[s.faulty x],?_,?_⟩
  · change 1≤x.omissions;omega
  intro i h absent
  have ne : i≠s.faulty x := by simpa using absent
  exact ⟨h,.inr ⟨unanimous i h ne,.inr f,.inr ok,.inr next,.inr r⟩⟩

-- Withhold one vote under the stricter rule. This need not be a
-- safety failure, yet a valid transition cannot progress.
theorem blockedBySilence (s : Schedule) (p : Policy Nat Unit) (x y : Room) (a : Action)
    (m : x.omissions=0) (i : Nat) (seat : i∈seats x.turn)
    (silent : ¬votes s p x a y i) : ¬(run s p).edge x a y := by
  rintro ⟨_,_,_,d,h,r⟩
  change d.length≤x.omissions at h
  have eq : d=[] := by rw [m] at h;simpa using h
  exact silent (r i seat (by simp [eq]))

-- Scalar form of the two obligations when the two views are allowed
-- different levels of omission. Both must be checked, independently.
def decision (d s a b u v : Nat) :=
  decide (a+u<d) && decide (a+b+v<s)

theorem evaluator (left right detectors locks : Row)
    (a b : Nat) (u v : Risk) (detect : detectors ⊆ left)
    (first : locks ⊆ left) (second : locks ⊆ right) :
    decision (size detectors) (size locks) a b (loss u) (loss v)=true ↔
    (∀ s, electorate left a s → ∀ z, admissible u z → hit s (reliable detectors z)) ∧
    (∀ s t, electorate left a s → electorate right b t →
      ∀ z, admissible v z → shared s t (reliable locks z)) := by
  rw [singleCut _ _ _ _ detect,doubleCut _ _ _ _ _ _ first second]
  simp [decision]

-- One view may use all n identities for detection and the same
-- identities for retained locks; each identity may be counted once.
def full (n m u v : Nat) : Book Unit where
  active _ := List.range n
  miss _ := m
  detectors _ := List.range n
  memory _ _ := List.range n
  rival _ _ := True
  rejectLoss _ := risk u
  jointLoss _ _ := risk v
  eligible _ := List.Subset.refl _
  sharedLeft _ _ := List.Subset.refl _
  sharedRight _ _ := List.Subset.refl _

theorem minimum (n m u v : Nat) :
    (∃ a, serves (obligations (full n m u v)) a ∧
      ¬breach (obligations (full n m u v)) a ∧ ¬fork (obligations (full n m u v)) a) ↔
    max (m+u) (2*m+v)+1 ≤ n := by
  rw [Charters.frontier]
  simp [ready,validCut,forkCut,full,price,Mobile.standard]
  omega

theorem four (n : Nat) : ready (full n 1 2 1) ↔ 4≤n := by
  rw [← Charters.frontier,minimum];rfl

-- Identity overlap alone does not equal a retained lock. With two
-- views tolerating one omission each, one extra loss breaks 4-way safety.
theorem boundary :
    decision 4 4 1 1 2 1=true ∧ decision 4 4 1 1 2 2=false ∧
    decision 4 3 1 1 2 1=false ∧ decision 3 4 1 1 2 1=false := by decide

-- Executable projections of the four checks on a synthetic ballot.
-- Flags are supplied by the simulator. This does NOT verify a real sensor.
def goodVote (i : Nat) (checks : Nat) :=
  (List.range 4).all (fun j => decide (i=j) || checks.testBit j)
def count (checks faulty arbitrary : Nat) :=
  ((List.range 4).filter (fun i =>
    if i=faulty then decide (arbitrary=1) else goodVote i checks)).length

def pass (missing checks faulty arbitrary : Nat) :=
  decide (4 ≤ count checks faulty arbitrary + missing)

theorem failBad (missing flags faulty arbitrary : Nat)
    (m : missing≤1) (bad : flags<15)
    (f : faulty<4) (l : arbitrary<2) :
    pass missing flags faulty arbitrary=false := by
  have all : ∀ i : Fin 2, ∀ j : Fin 15, ∀ k : Fin 4, ∀ t : Fin 2,
      pass i.val j.val k.val t.val=false := by decide +kernel
  exact all ⟨missing,by omega⟩ ⟨flags,bad⟩ ⟨faulty,f⟩ ⟨arbitrary,l⟩

theorem serveThree (faulty arbitrary : Nat) (f : faulty<4) (l : arbitrary<2) :
    pass 1 15 faulty arbitrary=true := by
  have all : ∀ k : Fin 4, ∀ t : Fin 2, pass 1 15 k.val t.val=true := by decide +kernel
  exact all ⟨faulty,f⟩ ⟨arbitrary,l⟩
end QuorumLab
