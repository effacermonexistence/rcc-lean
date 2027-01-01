import ReplayMemory
namespace RecoveryLab
open OneSink TwinEffect Channels Tagged Effect

-- Full coverage plus the minimum side-alphabet price, applied to
-- the two reachable branches of the supplied lifted authority site.
def works (m : Nat) (tag : Tagged.Side Nat) :=
  (∀ h, FaultCuts.admissible (test 4).risk h → ∃ i, i<m ∧ tag h i) ∧
  ∃ redo, EffectTransfer.restores (fun e : TwinEffect.E => Tagged.observed (test 4) tag e) redo ∧
      ∀ x : TwinEffect.E, OldAuthority.mandated lifted x.pre.1 x.op x.dest ∧
        ∃ z, Tagged.observed (test 4) tag x z

theorem price (m : Nat) : (∃ tag, works m tag) ↔ 4≤m := by
  have equivalence (tag : Tagged.Side Nat)
      (ok : ∀ h, FaultCuts.admissible (test 4).risk h → ∃ i, i<m ∧ tag h i) :
      works m tag ↔ SidePrice.alphabet (SidePrice.edge 1 1) m tag := by
    have all : ∀ h, FaultCuts.admissible (test 4).risk h → ∃ i, tag h i := by
      intro h t;obtain ⟨i,_,k⟩ := ok h t;exact ⟨i,k⟩
    have j := Tagged.joint (test 4) tag _ _ pair all evidenceLift
      (Rotation.newSeat 0 0 (Perpetual.base 0))
    exact ⟨fun h => ⟨j.mp h.2,ok⟩,fun h => ⟨ok,j.mpr h.1⟩⟩
  change _ ↔ 1+1+2≤m
  rw [← SidePrice.minimum]
  constructor
  · rintro ⟨tag,z⟩;exact ⟨tag,(equivalence tag z.1).mp z⟩
  rintro ⟨tag,z⟩;exact ⟨tag,(equivalence tag z.2).mpr z⟩

theorem invisible (n : Nat) :
    (∃ redo, EffectTransfer.restores (fun e : TwinEffect.E => masked (test n) e) redo) ↔
      5≤n := by
  rw [EffectTransfer.exact,maskedIff _ _ _ pair]
  simp only [test,Mobile.standard]
  change 4<n ↔ 5≤n
  omega

theorem public (n : Nat) :
    (∃ redo, EffectTransfer.restores (fun e : TwinEffect.E => visible (test n) e) redo) ↔
      4≤n := by
  rw [EffectTransfer.exact];exact visibleFour n

-- Two keys, six input letters: offer A/B, restore intact, retire A/B
-- and reclaim its spent record, or retry A from another worker.
def retireKey (s : State Bool) (k : Bool) : State Bool :=
  ⟨s.effects,fun i => if i=k then false else s.spent i,
    fun i => if i=k then true else s.retired i⟩

theorem retireSafe (s : State Bool) (k : Bool) : transfer s (retireKey s k) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro i h;by_cases q : i=k <;> simp [retireKey,q,h]
  intro i h;by_cases q : i=k
  · simp [retireKey,q] at h
  simp [retireKey,q]

def op (x : Nat) (s : State Bool) :=
  match x with
  | 0 => applyOnce s false
  | 1 => applyOnce s true
  | 2 => s
  | 3 => retireKey s false
  | 4 => retireKey s true
  | _ => applyOnce s false

theorem next (s : State Bool) (x : Nat) : Step s (op x s) := by
  unfold op
  split
  · exact .offer _ _
  · exact .offer _ _
  · exact .handoff ⟨fun _ => rfl,fun _ => id,fun _ _ => rfl⟩
  · exact .handoff (retireSafe _ _)
  · exact .handoff (retireSafe _ _)
  · exact .offer _ _

def run (code : Nat) : Nat → State Bool
  | 0 => initial _
  | n+1 => op ((code/(6^n))%6) (run code n)

theorem trace (code n : Nat) : Chain (initial Bool) (run code n) := by
  induction n with
  | zero => exact .nil _
  | succ n h => exact .next h (next _ _)

theorem atMostOne (code n : Nat) (k : Bool) : (run code n).effects k≤1 :=
  (safe (trace code n) start).1 k
end RecoveryLab
