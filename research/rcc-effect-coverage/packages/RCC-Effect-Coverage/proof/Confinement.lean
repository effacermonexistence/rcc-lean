import Router
namespace Confinement
open Anchor Ingredients CarryScope Router Link Transfer

-- A local origin model. The staged writer is the only modeled trusted writer.
-- All additional deliveries, irrespective of type or sender, must require
-- some unmediated capability at a protected vertex. This is the real-site
-- inventory obligation, not inferred from application logs.
structure Execution (n : Nat) where
  frames : Nat → Frame
  seed : Sites n
  layers : Nat → Layer n
  rights : Nat → Sites n
  start : Sub (rights 0) seed
  transfer : ∀ t j, rights (t+1) j=true →
    Derives (layers t).rules (arrive (rights t) (layers t)) j
  additional : Nat → List Job
  origin : ∀ i j, j∈additional i → ∃ v,
    (layers i).target v=true ∧ rights (i+1) v=true
  certified : ∀ i, accepts (before seed layers i) (layers i)=true

variable {n : Nat} (r : Execution n)
def actual (i : Nat) := stream r.frames i ++ r.additional i
def reduced (i : Nat) := (actual r i).map Job.ticket

theorem noAdditional (i : Nat) : r.additional i=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j b
  obtain ⟨v,k,m⟩ := r.origin i j b
  have y := (exactSchedule ..).mpr r.certified r.rights ⟨r.start,r.transfer⟩ i v k
  exact Bool.noConfusion (y.symm.trans m)

theorem deliveries (i : Nat) :
    actual r i = primary (atSlot r.frames i) (r.frames i) := by
  simp [actual,noAdditional,stream]

theorem coreBoundary (i : Nat) :
    reduced r i=(emit 4 (r.frames i).stamp (atSlot r.frames i).core
      (action (effective (atSlot r.frames i) (r.frames i)) (proposed (r.frames i)))).toList := by
  unfold reduced;rw [deliveries,payload]

-- The previous boundary equation now follows, rather than being a free
-- hypothesis. Effective owner commands retain STOP. Denied commits
-- stutter on the projected core. Raw requested commits are not erased
-- when proving typed destination safety.
def asMachine : Machine (Box × Frame) where
  seq i := (atSlot r.frames i,r.frames i)
  owner i := effective (atSlot r.frames i) (r.frames i)
  worker x := proposed x.2
  now i := (r.frames i).stamp
  project x := x.1.core
  fx := reduced r
  initial := rfl
  transition _ := rfl
  boundary := coreBoundary r

theorem transferSafety (p : Adequacy.Hist Adequacy.EventRow → Prop)
    (h : Adequacy.safety p) (g : ∀ w, Adequacy.bench w → p w) :
    p (Adequacy.surface (asMachine r)) :=
  (Adequacy.exact ..).mpr (Adequacy.coversMachine (asMachine r)) p h g _ rfl

-- Typed statements are proved directly and cannot be inferred by
-- projecting two different destinations to the same payload.
theorem typed (i : Nat) (j : Job) (h : j∈actual r i) :
    (r.frames i).op=.commit ∧ (r.frames i).allow=some j ∧
    j.scopeId=(r.frames i).activeScope ∧ j.lane<3 ∧
    j.ticket=expected (atSlot r.frames i).core ∧
    (r.frames i).stamp<(atSlot r.frames i).core.deadline := by
  rw [deliveries] at h
  obtain ⟨a,_,v⟩ := vote _ _ _ h
  exact ⟨a,v⟩

theorem single (i : Nat) : (actual r i).length≤1 := by
  rw [deliveries];unfold primary;split
  · simp
  split <;> simp

theorem shutdown (i j : Nat) (stop : (r.frames i).op=.veto) (le : i≤j) :
    actual r j=[] := by
  have k : (asMachine r).owner i=.veto := rawVeto _ _ stop
  have u : (actual r j).map Job.ticket=[] := (allSteps (asMachine r)).2.1 i j k le
  simpa using u

theorem ordered (i j : Nat) (x y : Job) (lt : i<j)
    (a : x∈actual r i) (b : y∈actual r j) :
    x.ticket.revision<y.ticket.revision := by
  apply (allSteps (asMachine r)).2.2.1 i j _ _ lt
  · exact List.mem_map.mpr ⟨x,a,rfl⟩
  exact List.mem_map.mpr ⟨y,b,rfl⟩

def volume : Nat → Nat
  | 0 => 0
  | i+1 => volume i+(actual r i).length

theorem totalBudget (t : Nat) : volume r t≤4 := by
  have h : volume r t=reports (asMachine r) t := by
    induction t with
    | zero => rfl
    | succ t e => rw [volume,reports,e];simp [asMachine,reduced]
  rw [h];exact (allSteps (asMachine r)).1 t

theorem noOldEpoch (i j : Nat) (x : Job) (lt : i<j)
    (reset : (r.frames i).op=.offline ∨ (r.frames i).op=.recovery ∨
             (r.frames i).op=.arm)
    (prior : x.ticket.epoch≤(atSlot r.frames i).core.epoch) :
    x∉actual r j := by
  intro h
  have emitted := (event (asMachine r) j x.ticket).mp (List.mem_map.mpr ⟨x,h,rfl⟩)
  have k : (abstractRun (asMachine r)).action i=.disconnect ∨
      (abstractRun (asMachine r)).action i=.reboot ∨
      (abstractRun (asMachine r)).action i=.arm := by
    rcases reset with g|g|g <;> simp [abstractRun,asMachine,run,effective,g,action]
  apply fenced _ i j lt k x.ticket _ emitted
  rw [← lifted];exact prior
end Confinement
