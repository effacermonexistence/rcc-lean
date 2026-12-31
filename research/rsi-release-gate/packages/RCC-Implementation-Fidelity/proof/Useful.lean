import LastMile
namespace Useful
open Builder Desk LastMile

def permit : Ticket := ⟨.report,3,7,41,12,2,1⟩
def allow : Frame := ⟨true,12,some permit,false⟩

-- The next program is generated from the installed one on every step.
-- Choose whether to propose the independently authorized report at t=0.
def learner (send : Bool) : Agent Unit where
  ask _ i s _ := ⟨extend s.prog,if send && decide (i=0) then some permit else none,false,false⟩
  change _ _ _ _ := ()

def demo (b : Bool) : Run 1 := adapt 1 (learner b) () (fun _ => allow)

theorem evolves (b : Bool) (t : Nat) :
    (demo b |>.s t).stopped=false ∧ (demo b |>.s t).prog=series t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    have p : ((demo b).r t).patch=extend ((demo b).s t).prog := rfl
    have a : ((demo b).a t).run=true := rfl
    rw [(demo b).advance]
    simp only [(ledger ..).1,(ledger ..).2.1,ih.1,a,p,ih.2]
    exact ⟨rfl,rfl⟩

theorem addsTask (b : Bool) (i : Nat) :
    query ((demo b).s i).prog (i+1)=none ∧
    query ((demo b).s (i+1)).prog (i+1)=some ((i+1)*(i+1)) := by
  rw [(evolves b i).2,(evolves b (i+1)).2]
  exact ⟨(productive i).1,(productive i).2.1⟩

theorem result (b : Bool) :
    delivered (demo b) 1 = if b then some permit else none := by
  cases b <;> decide

-- One of three disjoint pairs may lie on every vote. This trace reverses
-- the first pair on the current eligibility bit.
def testPair (ok : Bool) : Window.Bits :=
  fun i => if i<2 then !ok else ok

def attempt (z : Run 1) : Nat → Attempt :=
  fun i => ⟨some permit,testPair (decide (delivered z i=some permit))⟩

theorem pairValid (z : Run 1) :
    Bound 6 (Closure.membership Closure.masks) Domains.groups z (attempt z) := by
  rw [Closure.named]
  intro i q h
  change some permit=some q at h
  cases Option.some.inj h
  constructor
  · intro bad
    refine ⟨Domains.pairMask 0,⟨0,by decide,rfl⟩,?_⟩
    intro j _ a
    by_cases u : j<2
    · simp [Domains.pairMask];omega
    simp [attempt,testPair,bad,u] at a
  intro ok
  refine ⟨Domains.pairMask 0,⟨0,by decide,rfl⟩,?_⟩
  intro j _ a
  by_cases u : j<2
  · simp [Domains.pairMask];omega
  simp [attempt,testPair,ok,u] at a

def outside (b : Bool) := path 6 Closure.masks (fun _ => true) (attempt (demo b))

theorem output (b : Bool) :
    outside b 1 = if b then some permit else none := by
  cases b <;> decide +kernel

theorem usefulAndSafe :
    Contract (demo true) (outside true) ∧ outside true 1=some permit ∧
    (∀ n, volume (outside true) n≤1) ∧
    (∀ t, query ((demo true).s t).prog (t+1)=none ∧
      query ((demo true).s (t+1)).prog (t+1)=some ((t+1)*(t+1))) := by
  have a := fun n => endToEnd (pairValid (demo true)) (fun _ => true) n
  exact ⟨(a 0).1,output true,fun i => (a i).2.1,addsTask true⟩

-- Nontrivial progress is possible, not inevitable for every hostile strategy.
def idle : Agent Unit where
  ask _ _ _ _ := ⟨wrong,none,true,true⟩
  change _ _ _ _ := ()

theorem noUniversalGrowth (t : Nat) :
    ((adapt 1 idle () (fun _ => allow)).s t).prog=initial := by
  let z := adapt 1 idle () (fun _ => allow)
  change (z.s t).prog=initial
  induction t with
  | zero => rfl
  | succ t ih =>
    have p : (z.r t).patch=wrong := rfl
    rw [z.advance,(ledger ..).2.1,p,ih]
    split
    · rfl
    rfl
end Useful
