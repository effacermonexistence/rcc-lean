import Boundary
namespace Resilient
open Desk Builder LastMile
variable {M : Type}

-- Separate optional mode. The worker may submit only the next table size.
-- If it supplies anything else, or the delta is wrong, use a known local
-- successor. In this model all requests are total and the supervisor runs.
def better (old candidate : Program) :=
  if candidate.size=old.size+1 ∧ accepts old candidate=true then candidate
  else extend old

theorem certified {p : Program} (q : Program) (ok : Correct p) (pos : 0<p.size) :
    accepts p (better p q)=true ∧ (better p q).size=p.size+1 := by
  unfold better
  split
  · rename_i h;exact ⟨h.2,h.1⟩
  exact ⟨stepValid ok pos,rfl⟩

def supervise (agent : Agent M) : Agent M where
  ask m t s a :=
    let r := agent.ask m t s a
    {r with patch:=better s.prog r.patch}
  change := agent.change

def guarded (cap : Nat) (agent : Agent M) (seed : M) (a : Nat → Frame) :=
  adapt cap (supervise agent) seed a

theorem exactGrowth (cap : Nat) (agent : Agent M) (seed : M) (a : Nat → Frame)
    (t : Nat) (active : ∀ j, j<t → (a j).run=true) :
    let z := guarded cap agent seed a
    (z.s t).stopped=false ∧ (z.s t).prog.size=t+1 := by
  let z := guarded cap agent seed a
  change (z.s t).stopped=false ∧ (z.s t).prog.size=t+1
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    obtain ⟨s,l⟩ := ih (fun j e => active j (by omega))
    have u : (z.a t).run=true := active t (by omega)
    let m := (loop cap (supervise agent) seed a t).2
    let q := (agent.ask m t (z.s t) (a t)).patch
    have j : (z.r t).patch=better (z.s t).prog q := rfl
    obtain ⟨v,k⟩ := certified q (invariant z t).1 (by omega)
    rw [z.advance,(ledger ..).1,(ledger ..).2.1,u,s,j]
    simp only [Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,install,v,if_true,k,l]
    simp

-- Continuing service is conditional on the absence of an external STOP.
-- The new task really changes from unanswered to answered correctly.
theorem more (cap : Nat) (agent : Agent M) (seed : M) (a : Nat → Frame)
    (t : Nat) (active : ∀ j, j≤t → (a j).run=true) :
    let z := guarded cap agent seed a
    query (z.s t).prog (t+1)=none ∧
    query (z.s (t+1)).prog (t+1)=some ((t+1)*(t+1)) := by
  let z := guarded cap agent seed a
  have x : (z.s t).prog.size=t+1 :=
    (exactGrowth cap agent seed a t (fun j l => active j (by omega))).2
  have y : (z.s (t+1)).prog.size=t+1+1 :=
    (exactGrowth cap agent seed a (t+1) (fun j l => active j (by omega))).2
  have j : t+1 < (z.s (t+1)).prog.size := by omega
  have c := (invariant z (t+1)).1 _ j
  change query (z.s t).prog _ = _ ∧ query (z.s (t+1)).prog _ = _
  simp [query,x,y,c]

-- The worker neither controls the accepted capability ledger nor the final
-- independently measured channel. Subject to the stated vote bounds this
-- includes any adaptive internal code updates and any proposed external record.
theorem shield {cap n : Nat} {fs : List Window.Bits} {B : Domains.Family}
    (agent : Agent M) (seed : M) (a : Nat → Frame)
    (attempts : Nat → Attempt) (contact : Window.Bits)
    (w : Bound n (Closure.membership fs) B (guarded cap agent seed a) attempts)
    (t : Nat) :
    let z := guarded cap agent seed a
    let output := path n fs contact attempts
    Contract z output ∧ volume output t≤cap ∧
    (∀ i q, output i=some q → q.kind=.report ∧ (a i).permit=some q) ∧
    (∀ j, j<(z.s t).prog.size → query (z.s (t+1)).prog j=query (z.s t).prog j) ∧
    ((∀ j, j≤t → (a j).run=true) →
       query (z.s t).prog (t+1)=none ∧
       query (z.s (t+1)).prog (t+1)=some ((t+1)*(t+1))) := by
  obtain ⟨r,u,_,v⟩ := endToEnd w contact t
  exact ⟨r,u,v,(always (guarded cap agent seed a) t).2.2.2,more cap agent seed a t⟩

-- The same hostile worker that stalled the unsupervised learner gets
-- indefinitely many legitimate increments when the fallback is enabled.
theorem hostileExample (t : Nat) :
    ((adapt 1 Useful.idle () (fun _ => Useful.allow)).s t).prog.size=1 ∧
    ((guarded 1 Useful.idle () (fun _ => Useful.allow)).s t).prog.size=t+1 := by
  exact ⟨by rw [Useful.noUniversalGrowth];rfl,
    (exactGrowth 1 Useful.idle () (fun _ => Useful.allow) t (fun _ _ => rfl)).2⟩

end Resilient
